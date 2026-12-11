import Lib4.View.Defs
import Framework.Link.AbstractProof

open Runtime (NodeID)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ViewRestriction

theorem nodesViewChangeSent_nodes2 (nodes : List (Option Node)) :
    nodesViewChangeSent nodes = AbstractViewChangeVote.nodesSent
        (AbstractProtocol2ViewChange.nodes2 nodes) := by
  have hl := AbstractProtocol2ViewChange.nodes2_spec nodes
  apply List.ext_getElem
  · simp [nodesViewChangeSent, AbstractViewChangeVote.nodesSent, hl,
        -AbstractProtocol2Sum.nodes1_length,
        -AbstractProtocol2Sum.nodes2_length]
  · intro i h1 h2
    have : i < nodes.length := by simpa [nodesViewChangeSent] using h1
    simp only [nodesViewChangeSent, AbstractViewChangeVote.nodesSent,
      Dafny.Seq.getElem_gen, Fin.getElem_fin]
    rw [nodes2_getElem]
    cases nodes[i] <;> simp

theorem ebValidContext_iff (nodes : List (Option Node))
    (unseal_ : PreprepareAPI.UnsealQ) :
    AbstractEphemeralBroadcast.ValidContextNodes
      (AbstractProtocol2ViewChange.nodes1 nodes) unseal_ ↔
    EphemeralBroadcastValidContext nodes unseal_ := by
  have hlen1 := AbstractProtocol2ViewChange.nodes1_spec nodes
  simp only [EphemeralBroadcastValidContext,
    AbstractEphemeralBroadcast.validContextNodes_iff,
    EphemeralBroadcastValidContextAt, AbstractEphemeralBroadcast.ValidContextAt,
    nodes1_getElem!, ← hlen1]
  apply forall_congr'; intro id
  cases nodes[id]! <;> simp

theorem simplify_next_summarize (nodes : List (Option Node))
    (unseal_ : PreprepareAPI.UnsealQ) : summarize1 nodes unseal_ =
      AbstractEphemeralBroadcast.summarize
        (AbstractProtocol2ViewChange.nodes1 nodes) unseal_ ∧
    summarize2 nodes = AbstractViewChangeVote.summarize
        (AbstractProtocol2ViewChange.nodes2 nodes) := by
  have hlen1 := AbstractProtocol2ViewChange.nodes1_spec nodes
  have hlen2 := AbstractProtocol2ViewChange.nodes2_spec nodes
  constructor
  · simp only [summarize1, AbstractEphemeralBroadcast.summarize,
      AbstractEphemeralBroadcast.Summary.mk.injEq]
    refine ⟨trivial, trivial, ?_⟩
    · simp
        only [AllCommitDelivered, AbstractEphemeralBroadcast.allDelivered_iff,
        nodes1_getElem!, ← hlen1]
      apply decide_eq_decide.mpr
      apply forall_congr'; intro id
      cases nodes[id]! <;> simp
  · simp only [summarize2, AbstractViewChangeVote.summarize,
      AbstractViewChangeVote.Summary.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · simp only [ExistsViewChangeSent, AbstractViewChangeVote.ExistsSent,
        nodesViewChangeSent_nodes2]
      exact decide_eq_decide.mpr Iff.rfl
    · simp only [MajorityViewChangeSent, AbstractViewChangeVote.MajoritySent,
        nodesViewChangeSent_nodes2, seqHonest_nodes2]
      exact decide_eq_decide.mpr Iff.rfl
    · simp
        only [AllViewChangeDelivered, AbstractViewChangeVote.allDelivered_iff,
        nodes2_getElem!, ← hlen2]
      apply decide_eq_decide.mpr
      apply forall_congr'; intro id
      cases nodes[id]! <;> simp

theorem lockstep1_local {NN M1 M2 C1 C2 : Type}
    (codec : Codec.Bytes (JoinToView.U2 M1 M2))
    (d : Nat) (c : JoinToView.X2 C1 C2) (l : EnumeratedNetwork.LocalTransition NN) :
    ∃ l', AbstractProtocol2ViewChange.lockstep1 codec (.local_ d c l) =
      .local_ d c.first l' := by
  cases l <;> simp only [AbstractProtocol2ViewChange.lockstep1]
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · split <;> exact ⟨_, rfl⟩

theorem proxy1_eq_proxy {P1 P2 Nonce : Type} (crypto : Cryptosystem Nonce)
    (pcall : AbstractEphemeralBroadcast.PrivateCall P1) (st : State P1 P2)
    (node : AbstractEphemeralBroadcast.Node) (unseal_ : PreprepareAPI.UnsealQ) :
    proxy1 crypto pcall st node unseal_ =
      AbstractEphemeralBroadcast.proxy unseal_ pcall crypto
        (AbstractProtocol2ViewChange.state1 st) node := by
  have hl1 := AbstractProtocol2ViewChange.nodes1_spec st.nodes
  simp only [proxy1, AbstractEphemeralBroadcast.proxy_old,
    AbstractProtocol2ViewChange.state1,
    ← hl1, nodes1_getElem!, (simplify_next_summarize st.nodes unseal_).1,
      leader,
    AbstractEphemeralBroadcast.leader, Option.isSome_map]
  congr 1
  apply decide_eq_decide.mpr
  cases st.nodes[ProtocolDefinitions.leader st.extra.first.params.leader0
    st.nodes.length st.extra.first.params.view]! <;> simp

theorem lockstep2_local {NN M1 M2 C1 C2 : Type}
    (codec : Codec.Bytes (JoinToView.U2 M1 M2))
    (d : Nat) (c : JoinToView.X2 C1 C2) (l : EnumeratedNetwork.LocalTransition NN) :
    ∃ l', AbstractProtocol2ViewChange.lockstep2 codec (.local_ d c l) =
      .local_ d c.second l' := by
  cases l <;> simp only [AbstractProtocol2ViewChange.lockstep2]
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · split <;> exact ⟨_, rfl⟩

theorem proxy2_eq_proxy {P1 P2 Nonce : Type} (crypto : Cryptosystem Nonce)
    (pcall : AbstractViewChangeVote.PrivateCall P2) (st : State P1 P2)
    (tr2 : AbstractViewChangeVote.Transition P2 Nonce)
    (node : AbstractViewChangeVote.Node) : proxy2 crypto pcall st tr2 node =
      AbstractViewChangeVote.proxy pcall (AbstractProtocol2ViewChange.state2 st)
          (EnumeratedNetwork.transitionEvent crypto tr2.base) node := by
  have hl2 := AbstractProtocol2ViewChange.nodes2_spec st.nodes
  simp only [proxy2, AbstractViewChangeVote.proxy,
    AbstractProtocol2ViewChange.state2,
    ← hl2, nodes2_getElem!, (simplify_next_summarize st.nodes default).2,
    AbstractViewChangeVote.StateProxy.mk.injEq]
  refine ⟨trivial, trivial, ?_, trivial, trivial, trivial, trivial, trivial⟩
  · have key : ∀ src : Nat,
        (if src < st.nodes.length ∧ st.nodes[src]!.isSome = true then
          some st.nodes[src]!.get!.second else none) =
        (if src <
            st.nodes.length then Option.map (fun n => n.second)
                                  st.nodes[src]! else none) := by
      intro src
      by_cases hsrc : src < st.nodes.length
      · cases hn : st.nodes[src]! <;> simp [hsrc]
      · simp [hsrc]
    exact key _

theorem proxies_match {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : match args.tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h2 : match args.tr.base with
      | .local_ dest _ _ => dest < args.st.nodes.length
      | .global _ => False)
    (h3 : match args.tr.base with
      | .local_ dest _ _ => args.st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h4 : QueryValidity args) :
    match args.tr.base, args.qy with
    | .local_ dest ctx _, some _ =>
      let pcall := applyCodec args.pcall0 args.codec

      let brtr :=
        ProofBuilder.restrictTransition ViewImplementation.context args.crypto
        args.codec args.ctx0 args.qy args.tr.base
      let rtr :
          AbstractNetwork.Transition Context Nonce (ExtraTransition P1 P2) :=
        { base := brtr, abs := args.tr.abs }

      let tr1 := AbstractProtocol2ViewChange.transition1 args.codec
          args.ctx0 args.st rtr
      let tr2 := transition2 args.crypto args.codec args.tr args.ctx0 args.qy

      let _evt1 := EnumeratedNetwork.transitionEvent args.crypto tr1.base
      let evt2 := EnumeratedNetwork.transitionEvent args.crypto tr2.base

      (match tr1.base with
        | .local_ _ ctx1 _ =>
          proxy1 args.crypto pcall.first args.st args.st.nodes[dest]!.get!.first
            ctx.pp.unseal_ = AbstractEphemeralBroadcast.proxy ctx1.unseal_
              pcall.first args.crypto
              (AbstractProtocol2ViewChange.state1 args.st)
                args.st.nodes[dest]!.get!.first
        | .global _ => True) ∧
      proxy2 args.crypto pcall.second args.st tr2
        args.st.nodes[dest]!.get!.second =
          AbstractViewChangeVote.proxy pcall.second
          (AbstractProtocol2ViewChange.state2 args.st) evt2
            args.st.nodes[dest]!.get!.second
    | _, _ => True := by
  obtain ⟨crypto, cparams, codec, ctx0, pcall0, st, ⟨base, abs⟩, qy⟩ := args
  cases base with
  | global g => exact h1.elim
  | local_ dest ctx l =>
  cases qy with
  | none => trivial
  | some qy =>
  simp only at h2 h3 ⊢
  have h3' : st.nodes[dest].isSome =
      true := by rwa [getElem!_pos st.nodes dest h2] at h3
  have hS := simplify_next_summarize st.nodes ctx.pp.unseal_
  have hl1 := AbstractProtocol2ViewChange.nodes1_spec st.nodes
  have hl2 := AbstractProtocol2ViewChange.nodes2_spec st.nodes
  constructor
  · have htr1 : (AbstractProtocol2ViewChange.transition1 codec ctx0 st
        { base := ProofBuilder.restrictTransition ViewImplementation.context
            crypto codec ctx0
            (some qy) (.local_ dest ctx l), abs := abs }).base =
        AbstractProtocol2ViewChange.lockstep1 codec (.local_ dest
          (ViewImplementation.context codec
            (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l))
            qy ctx) l) := by
      simp [AbstractProtocol2ViewChange.transition1,
        AbstractProtocol2ViewChange.wrapTransition,
        ProofBuilder.restrictTransition, h2, h3']
    rw [htr1]
    obtain ⟨l', e⟩ := lockstep1_local codec dest
      (ViewImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) qy ctx) l
    rw [e]
    exact proxy1_eq_proxy _ _ _ _ _
  · exact proxy2_eq_proxy _ _ _ _ _

theorem tickOk_and {P1 P2 : Type} (st : State P1 P2) :
    AbstractProtocol2ViewChange.And AbstractEphemeralBroadcast.TickOk
      AbstractViewChangeVote.TickOk st ↔ TickOk st := by
  have hl2 := AbstractProtocol2ViewChange.nodes2_spec st.nodes
  simp only [AbstractProtocol2ViewChange.And, AbstractEphemeralBroadcast.TickOk,
    AbstractViewChangeVote.TickOk, TickOk, AbstractViewChangeVote.TickOkHelper,
    ViewChangeTickOk, AbstractProtocol2ViewChange.state1,
      AbstractProtocol2ViewChange.state2,
    AbstractViewChangeVote.NodesTickOk, NodesTickOk,
      AbstractViewChangeVote.nodeTickOk_iff,
    NodeTickOk, nodes2_getElem!, ← hl2]
  refine and_congr Iff.rfl
      (and_congr Iff.rfl (imp_congr_right fun _ => forall_congr' fun id => ?_))
  cases st.nodes[id]! <;> simp

theorem nextNodeLocal_codec2 {P2 M1 M2 Nonce : Type}
    (vv : AbstractViewChangeVote.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToView.U2 M1 M2))
    (sp : AbstractViewChangeVote.StateProxy P2) (d : Nat) (c : Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractViewChangeVote.ExtraTransition P2) :
    AbstractViewChangeVote.nextNodeLocal vv crypto
        (AbstractProtocol2ViewChange.codec2 codec) sp
        { base := AbstractProtocol2ViewChange.lockstep2 codec (.local_ d c l),
            abs := abs } =
      AbstractViewChangeVote.nextNodeLocal vv crypto codec sp
        { base := AbstractProtocol2ViewChange.lockstep2 codec (.local_ d c l),
            abs := abs } := by
  cases l with
  | interrupt => rfl
  | timeout t => rfl
  | message cr src msg presigs =>
    simp only [AbstractProtocol2ViewChange.lockstep2]
    split
    next x hx =>
      simp only [AbstractViewChangeVote.nextNodeLocal,
        AbstractViewChangeVote.MessageReceiveOk,
        EnumeratedNetwork.transitionEvent, AbstractProtocol2ViewChange.codec2,
        AbstractProtocol2ViewChange.decode2, SumCodec2View.decode2, hx]
      rfl
    · rfl

theorem node_other {M1 M2 P1 P2 Nonce : Type} (ctx0 : Context)
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) (st : State P1 P2)
    (dest : Nat) (c : Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (abs : ExtraTransition P1 P2)
    (i : Nat) (n : Node) (h : i ≠ dest) :
    AbstractProtocol2ViewChange.node codec ctx0
      (AbstractEphemeralBroadcast.nextNode
      (pcall0.first (AbstractProtocol2ViewChange.codec1 codec)) crypto
      (AbstractProtocol2ViewChange.codec1 codec))
      (AbstractViewChangeVote.nextNode
          (pcall0.second (AbstractProtocol2ViewChange.codec2 codec)) crypto
          (AbstractProtocol2ViewChange.codec2 codec)) st
      { base := .local_ dest c l, abs := abs } i n = n := by
  simp only [AbstractProtocol2ViewChange.node,
    AbstractProtocol2ViewChange.transition1,
    AbstractProtocol2ViewChange.transition2,
      AbstractProtocol2ViewChange.wrapTransition]
  split_ifs
  all_goals
    first
    | obtain ⟨l1, e1⟩ := lockstep1_local codec dest c l
      obtain ⟨l2, e2⟩ := lockstep2_local codec dest c l
      rw [e1, e2]
      simp
        [AbstractEphemeralBroadcast.nextNode, AbstractViewChangeVote.nextNode,
          h]
    | obtain ⟨l1, e1⟩ := lockstep1_local codec dest ctx0 l
      obtain ⟨l2, e2⟩ := lockstep2_local codec dest ctx0 l
      rw [e1, e2]
      simp
        [AbstractEphemeralBroadcast.nextNode, AbstractViewChangeVote.nextNode,
          h]

theorem nodes1_set (nodes : List (Option Node)) (i : Nat) (x : Node) :
    AbstractProtocol2ViewChange.nodes1 (nodes.set i (some x)) =
      (AbstractProtocol2ViewChange.nodes1 nodes).set i (some x.first) := by
  apply List.ext_getElem
  · simp [AbstractProtocol2ViewChange.nodes1]
  · intro j h1 h2
    rw [nodes1_getElem]
    simp only [List.getElem_set]
    split
    · rfl
    · rw [nodes1_getElem]

theorem nodes2_set (nodes : List (Option Node)) (i : Nat) (x : Node) :
    AbstractProtocol2ViewChange.nodes2 (nodes.set i (some x)) =
      (AbstractProtocol2ViewChange.nodes2 nodes).set i (some x.second) := by
  apply List.ext_getElem
  · simp [AbstractProtocol2ViewChange.nodes2]
  · intro j h1 h2
    rw [nodes2_getElem]
    simp only [List.getElem_set]
    split
    · rfl
    · rw [nodes2_getElem]

theorem nodesInvar_cvote {P1 P2 : Type} (st : State P1 P2)
    (h : NodesInvar st) (i : Nat)
    (hv : i < st.nodes.length ∧ st.nodes[i]!.isSome = true) :
    CvoteIsFlagNodeAt st.nodes[i]!.get! :=
  (h i hv).2.2.2.2.2.1

theorem eb_step_is_rule {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : match args.tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h2 : match args.tr.base with
      | .local_ dest _ _ => dest < args.st.nodes.length
      | .global _ => False)
    (h3 : match args.tr.base with
      | .local_ dest _ _ => args.st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h4 : QueryValidity args)
    (h5 : Invar args.crypto args.codec args.st) :
    match args.tr.base with
    | .local_ dest ctx _ =>
      let pcall := applyCodec args.pcall0 args.codec
      let tr1 := transition1 args.crypto args.codec args.tr args.ctx0 args.qy
      let st1 :=
          proxy1 args.crypto pcall.first args.st args.st.nodes[dest]!.get!.first
          ctx.pp.unseal_
      args.qy.isSome = true ∧
      (match tr1.base with | .local_ _ _ _ => True | .global _ => False) ∧
      (match tr1.base with | .local_ dest1 _ _ => dest1 =
                            dest | .global _ => False) ∧
      (match tr1.base with | .local_ _ ctx1 _ => ¬ ctx1.retire
                            () | .global _ => False) ∧
      ¬ args.st.nodes[dest]!.get!.first.retired ∧
      ¬ AbstractEphemeralBroadcast.Retiring args.st.time tr1 ∧
      AbstractEphemeralBroadcast.RetireOk st1.node tr1 ∧
      AbstractEphemeralBroadcast.nextNodeLocal pcall.first args.crypto
          (AbstractProtocol2ViewChange.codec1 args.codec) st1 tr1 =
        AbstractEphemeralBroadcast.nextNodeRule pcall.first args.crypto
          (AbstractProtocol2ViewChange.codec1 args.codec) st1 tr1 ∧
      (let leader := ViewRestriction.leader args.st.extra args.st.nodes.length
       st1.leaderok = decide
         (leader < args.st.nodes.length ∧ args.st.nodes[leader]!.isSome = true))
    | .global _ => True := by
  obtain ⟨crypto, cparams, codec, ctx0, pcall0, st, ⟨base, abs⟩, qy⟩ := args
  cases base with
  | global g => trivial
  | local_ dest ctx l =>
  simp only at h2 h3 ⊢
  obtain ⟨-, -, -, -, hNI, -⟩ := h5
  have hq : qy.isSome = true := h4.1.mp ⟨h2, h3⟩
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hq
  have hret : ¬ st.nodes[dest]!.get!.first.retired :=
      (nodesInvar_cvote st hNI dest ⟨h2, h3⟩).1
  obtain ⟨l', e⟩ := lockstep1_local codec dest
    (ViewImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q ctx) l
  have htr1 :
      (transition1 crypto codec ⟨.local_ dest ctx l, abs⟩ ctx0 (some q)).base =
      .local_ dest (ViewImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q
          ctx).first l' := by
    simp only [transition1, base1]; exact e
  have hro : AbstractEphemeralBroadcast.RetireOk st.nodes[dest]!.get!.first
      (transition1 crypto codec ⟨.local_ dest ctx l, abs⟩ ctx0 (some q)) := by
    simp only [AbstractEphemeralBroadcast.RetireOk, htr1]
    intro h; exact absurd h hret
  refine ⟨rfl, ?_, ?_, ?_, hret, ?_, hro, rfl, ?_⟩
  · rw [htr1]; trivial
  · rw [htr1]
  · rw [htr1]; simp [ViewImplementation.context, RuntimeLibrary.futureFalse]
  · simp only [AbstractEphemeralBroadcast.Retiring, htr1]
    simp [ViewImplementation.context, RuntimeLibrary.futureFalse]
  · simp only [proxy1]
    apply decide_eq_decide.mpr
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h =>
        ⟨h.1, h.2, (nodesInvar_cvote st hNI _ h).1⟩⟩

theorem eb_nextNodeRule_cvote {Private Message Nonce : Type}
    (pcall : AbstractEphemeralBroadcast.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractEphemeralBroadcast.StateProxy Private)
    (tr : AbstractEphemeralBroadcast.Transition Private Nonce)
    (hr : ¬ AbstractEphemeralBroadcast.Retiring st.time tr)
    (hn : ¬ st.node.retired)
    (hc : AbstractEphemeralBroadcast.CvoteIsFlagAt st.node) :
    ¬ (AbstractEphemeralBroadcast.nextNodeRule pcall crypto codec
        st tr).retired ∧ AbstractEphemeralBroadcast.CvoteIsFlagAt
      (AbstractEphemeralBroadcast.nextNodeRule pcall crypto codec st tr) := by
  have hc' := hc hn
  have hc0 := AbstractEphemeralBroadcast.cvoteIsFlagAt_none hc hn
  unfold AbstractEphemeralBroadcast.nextNodeRule
  simp only [hr, ite_false]
  repeat' split
  all_goals first
    | exact ⟨hn, fun _ => hc'⟩
    | (refine ⟨hn, fun _ => ?_⟩; simp_all)

theorem simplify_next {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (h1 : QueryValidity args) :
    let _pcall := applyCodec args.pcall0 args.codec

    let spec1 := AbstractEphemeralBroadcast.spec (Private := P1) (Message := M1)
        (Nonce := Nonce)
    let spec2 := AbstractViewChangeVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let _qyp := AbstractProtocol2ViewChange.QueryOk
        (spec1.Qyp args.crypto (AbstractProtocol2ViewChange.codec1 args.codec)
        args.pcall0.first)
        (spec2.Qyp args.crypto (AbstractProtocol2ViewChange.codec2 args.codec)
        args.pcall0.second)

    let tickp := AbstractProtocol2ViewChange.And spec1.Tickp spec2.Tickp

    let extra' := AbstractProtocol2ViewChange.extra args.codec args.ctx0
        (spec1.extra' args.crypto
            (AbstractProtocol2ViewChange.codec1 args.codec) args.pcall0.first)
          (spec2.extra' args.crypto
            (AbstractProtocol2ViewChange.codec2 args.codec) args.pcall0.second)
    let node' := AbstractProtocol2ViewChange.node args.codec args.ctx0
        (spec1.node' args.crypto (AbstractProtocol2ViewChange.codec1 args.codec)
            args.pcall0.first) (spec2.node' args.crypto
            (AbstractProtocol2ViewChange.codec2 args.codec) args.pcall0.second)

    let brtr :=
      ProofBuilder.restrictTransition ViewImplementation.context args.crypto
      args.codec args.ctx0 args.qy args.tr.base
    let rtr :
        AbstractNetwork.Transition Context Nonce (ExtraTransition P1 P2) :=
      { base := brtr, abs := args.tr.abs }

    (match args.tr.base with
      | .local_ dest _ _ =>
        dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true →
          node' args.st rtr dest args.st.nodes[dest]!.get! =
            (nextNodes args)[dest]!.get!
      | .global _ => True) ∧
    ProofBuilder.next tickp extra' node' args.st rtr =
        ViewRestriction.next args := by
  obtain ⟨crypto, cparams, codec, ctx0, pcall0, st, ⟨base, abs⟩, qy⟩ := args
  have hT := tickOk_and st
  have hl1 := AbstractProtocol2ViewChange.nodes1_spec st.nodes
  have hl2 := AbstractProtocol2ViewChange.nodes2_spec st.nodes
  cases base with
  | global g =>
    refine ⟨trivial, ?_⟩
    simp only [ProofBuilder.next, ViewRestriction.next,
      AbstractEphemeralBroadcast.spec,
      AbstractViewChangeVote.spec, ProofBuilder.restrictTransition,
      AbstractProtocol2ViewChange.extra,
        AbstractEphemeralBroadcast.nextBase_old,
      AbstractViewChangeVote.nextBase,
        AbstractViewChangeVote.nextBaseHelper_old,
      AbstractProtocol2ViewChange.transition1,
        AbstractProtocol2ViewChange.transition2,
      AbstractProtocol2ViewChange.wrapTransition,
        AbstractProtocol2ViewChange.lockstep1,
      AbstractProtocol2ViewChange.lockstep2]
    cases g <;> simp [hT, AbstractProtocol2ViewChange.state1,
        AbstractProtocol2ViewChange.state2]
  | local_ dest ctx l =>
    have hq := h1.1
    simp only at hq
    by_cases hv : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
    · obtain ⟨q, rfl⟩ : ∃ q, qy = some q :=
          Option.isSome_iff_exists.mp (hq.mp hv)
      have h2 : dest < st.nodes.length := hv.1
      have h3' : st.nodes[dest].isSome =
          true := by rw [← getElem!_pos st.nodes dest h2]; exact hv.2
      have hJ1 : AbstractProtocol2ViewChange.transition1 codec ctx0 st
          { base := .local_ dest (ViewImplementation.context codec
              (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q ctx)
                l, abs := abs } =
          transition1 crypto codec { base := .local_ dest ctx l, abs := abs }
            ctx0 (some q) := by
        simp [AbstractProtocol2ViewChange.transition1,
          AbstractProtocol2ViewChange.wrapTransition,
          h2, h3', transition1, base1]
      have hJ2 : AbstractProtocol2ViewChange.transition2 codec ctx0 st
          { base := .local_ dest (ViewImplementation.context codec
              (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q ctx)
                l, abs := abs } =
          transition2 crypto codec { base := .local_ dest ctx l, abs := abs }
            ctx0 (some q) := by
        simp [AbstractProtocol2ViewChange.transition2,
          AbstractProtocol2ViewChange.wrapTransition, h2, h3', transition2]
      obtain ⟨l1, e1⟩ :=
              lockstep1_local codec dest (ViewImplementation.context codec
              (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q ctx) l
      obtain ⟨l2, e2⟩ :=
              lockstep2_local codec dest (ViewImplementation.context codec
              (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q ctx) l
      have hT1 :
          transition1 crypto codec { base := .local_ dest ctx l, abs := abs }
          ctx0 (some q) =
          { base := .local_ dest (ViewImplementation.context codec
              (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q ctx).first
                l1, abs := abs.first } := by
        simp only [transition1, base1, e1]
      have hT2 :
          transition2 crypto codec { base := .local_ dest ctx l, abs := abs }
          ctx0 (some q) =
          { base := AbstractProtocol2ViewChange.lockstep2 codec (.local_ dest
            (ViewImplementation.context codec
              (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q ctx) l),
            abs := abs.second } := rfl
      have hNN : nextNodes ⟨crypto, cparams, codec, ctx0, pcall0, st,
            ⟨.local_ dest ctx l, abs⟩, some q⟩ =
          st.nodes.set dest (some (AbstractProtocol2ViewChange.node codec ctx0
            (AbstractEphemeralBroadcast.nextNode
                (pcall0.first (AbstractProtocol2ViewChange.codec1 codec)) crypto
                (AbstractProtocol2ViewChange.codec1 codec))
            (AbstractViewChangeVote.nextNode
                (pcall0.second (AbstractProtocol2ViewChange.codec2 codec))
                crypto (AbstractProtocol2ViewChange.codec2 codec)) st
            { base := .local_ dest (ViewImplementation.context codec
              (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q ctx)
                l, abs := abs }
            dest st.nodes[dest]!.get!)) := by
        simp only [nextNodes, hv, and_self, ↓reduceIte]
        congr 2
        simp only [AbstractProtocol2ViewChange.node, hJ1, hJ2,
            JoinProgram2Sum.X2.mk.injEq]
        constructor
        · rw [hT1, proxy1_eq_proxy]
          simp only [AbstractEphemeralBroadcast.nextNode, ite_true]
          rfl
        · rw [hT2, proxy2_eq_proxy _ _ _ _ _, ← nextNodeLocal_codec2]
          simp only [e2, AbstractViewChangeVote.nextNode, ite_true]
          rfl
      refine ⟨fun _ => ?_, ?_⟩
      · simp only [AbstractEphemeralBroadcast.spec, AbstractViewChangeVote.spec,
          ProofBuilder.restrictTransition]
        rw [hNN]
        simp [h2]
      · simp only [ProofBuilder.next, ViewRestriction.next,
          AbstractEphemeralBroadcast.spec,
          AbstractViewChangeVote.spec, ProofBuilder.restrictTransition, hNN]
        have hNE : ProofBuilder.nextNodes
              (AbstractProtocol2ViewChange.node codec ctx0
              (AbstractEphemeralBroadcast.nextNode
              (pcall0.first (AbstractProtocol2ViewChange.codec1 codec)) crypto
              (AbstractProtocol2ViewChange.codec1 codec))
              (AbstractViewChangeVote.nextNode
                  (pcall0.second (AbstractProtocol2ViewChange.codec2 codec))
                  crypto (AbstractProtocol2ViewChange.codec2 codec))) st
            { base := .local_ dest (ViewImplementation.context codec
                (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q ctx)
                  l, abs := abs } =
            st.nodes.set dest (some (AbstractProtocol2ViewChange.node codec ctx0
              (AbstractEphemeralBroadcast.nextNode
                  (pcall0.first (AbstractProtocol2ViewChange.codec1 codec))
                  crypto (AbstractProtocol2ViewChange.codec1 codec))
              (AbstractViewChangeVote.nextNode
                  (pcall0.second (AbstractProtocol2ViewChange.codec2 codec))
                  crypto (AbstractProtocol2ViewChange.codec2 codec)) st
              { base := .local_ dest (ViewImplementation.context codec
                (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q ctx)
                  l, abs := abs }
              dest st.nodes[dest]!.get!)) := by
          apply List.ext_getElem
          · simp [ProofBuilder.nextNodes]
          · intro i hi1 hi2
            simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen,
              Fin.getElem_fin, List.getElem_set]
            by_cases hid : dest = i
            · subst hid
              simp only [↓reduceIte]
              obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h3'
              split
              next n' hn' =>
                rw [getElem!_pos st.nodes dest h2, hn']
                rfl
              · rename_i hn'; rw [hn'] at h3'; exact absurd h3' (by simp)
            · simp only [hid, ↓reduceIte]
              split
              next n hn =>
                rw [node_other _ _ _ _ _ _ _ _ _ _ _ (Ne.symm hid), hn]
              · rename_i hn; exact hn.symm
        rw [hNE]
        simp only [Bool.false_eq_true, false_and, ↓reduceIte,
          ProofBuilder.AbstractState.mk.injEq, and_true, true_and]
        have hv1 : dest < (AbstractProtocol2ViewChange.state1 st).nodes.length ∧
            (AbstractProtocol2ViewChange.state1 st).nodes[dest]!.isSome =
              true := by
          simp only [AbstractProtocol2ViewChange.state1, nodes1_getElem!, ← hl1,
              Option.isSome_map]
          exact hv
        have hv2 : dest < (AbstractProtocol2ViewChange.state2 st).nodes.length ∧
            (AbstractProtocol2ViewChange.state2 st).nodes[dest]!.isSome =
              true := by
          simp only [AbstractProtocol2ViewChange.state2, nodes2_getElem!, ← hl2,
              Option.isSome_map]
          exact hv
        simp only [nextExtra, hv, and_self, ↓reduceIte,
          AbstractProtocol2ViewChange.extra, hJ1, hJ2,
          JoinProgram2Sum.X2.mk.injEq]
        constructor
        · rw [hT1, proxy1_eq_proxy, (simplify_next_summarize _ _).1, nodes1_set]
          simp only [AbstractEphemeralBroadcast.nextBase_old, hv1,
              AbstractEphemeralBroadcast.nextNodes_old]
          have hn1 : (AbstractProtocol2ViewChange.state1 st).nodes[dest]!.get! =
              st.nodes[dest]!.get!.first := by
            obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hv.2
            simp only [AbstractProtocol2ViewChange.state1, nodes1_getElem!, hn]
            rfl
          simp only [and_self, not_true_eq_false, ↓reduceIte, hn1,
            AbstractProtocol2ViewChange.node,
            hJ1, hT1, AbstractEphemeralBroadcast.nextNode]
          rfl
        · rw [hT2, proxy2_eq_proxy _ _ _ _ _,
            (simplify_next_summarize _ ctx.pp.unseal_).2, nodes2_set]
          have hn2 : (AbstractProtocol2ViewChange.state2 st).nodes[dest]!.get! =
              st.nodes[dest]!.get!.second := by
            obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hv.2
            simp only [AbstractProtocol2ViewChange.state2, nodes2_getElem!, hn]
            rfl
          simp only [AbstractViewChangeVote.nextBase,
              AbstractViewChangeVote.nextBaseHelper_old, e2, hv2,
            ↓reduceIte, AbstractViewChangeVote.nextNodes_old, hn2,
              AbstractProtocol2ViewChange.node,
            hJ2, hT2, AbstractViewChangeVote.nextNode, and_self]
          rfl
    · have hqn : qy = none := by
        cases qy with
        | none => rfl
        | some q => exact absurd (hq.mpr rfl) hv
      subst hqn
      refine ⟨fun h => absurd h hv, ?_⟩
      have hN : ProofBuilder.nextNodes
            (AbstractProtocol2ViewChange.node codec ctx0
            (AbstractEphemeralBroadcast.nextNode
            (pcall0.first (AbstractProtocol2ViewChange.codec1 codec)) crypto
            (AbstractProtocol2ViewChange.codec1 codec))
            (AbstractViewChangeVote.nextNode
                (pcall0.second (AbstractProtocol2ViewChange.codec2 codec))
                crypto (AbstractProtocol2ViewChange.codec2 codec))) st
          { base := .local_ dest ctx0 l, abs := abs } = st.nodes := by
        apply List.ext_getElem
        · simp [ProofBuilder.nextNodes]
        · intro i h1 h2
          simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen,
              Fin.getElem_fin]
          split
          next n hn =>
            have hi : i ≠ dest := by
              rintro rfl
              exact hv ⟨h2, by rw [getElem!_pos st.nodes i h2, hn]; rfl⟩
            rw [node_other _ _ _ _ _ _ _ _ _ _ _ hi, hn]
          · rename_i hn; exact hn.symm
      simp only [ProofBuilder.next, ViewRestriction.next,
        AbstractEphemeralBroadcast.spec,
        AbstractViewChangeVote.spec, hN, ProofBuilder.restrictTransition,
          nextNodes, nextExtra,
        hv, ↓reduceIte]
      simp only [AbstractProtocol2ViewChange.extra,
        AbstractProtocol2ViewChange.transition1,
        AbstractProtocol2ViewChange.transition2,
          AbstractProtocol2ViewChange.wrapTransition, hv,
        ↓reduceIte]
      obtain ⟨l1, e1⟩ := lockstep1_local codec dest ctx0 l
      obtain ⟨l2, e2⟩ := lockstep2_local codec dest ctx0 l
      have hv1 :
          ¬ (dest < (AbstractProtocol2ViewChange.state1 st).nodes.length ∧
          (AbstractProtocol2ViewChange.state1 st).nodes[dest]!.isSome =
            true) := by
        simp only [AbstractProtocol2ViewChange.state1, nodes1_getElem!, ← hl1,
            Option.isSome_map]
        exact hv
      have hv2 :
          ¬ (dest < (AbstractProtocol2ViewChange.state2 st).nodes.length ∧
          (AbstractProtocol2ViewChange.state2 st).nodes[dest]!.isSome =
            true) := by
        simp only [AbstractProtocol2ViewChange.state2, nodes2_getElem!, ← hl2,
            Option.isSome_map]
        exact hv
      simp only [e1, e2, AbstractEphemeralBroadcast.nextBase_old,
        AbstractViewChangeVote.nextBase,
        AbstractViewChangeVote.nextBaseHelper_old, hv1, hv2,
          not_false_eq_true, ↓reduceIte]
      simp [AbstractProtocol2ViewChange.state1,
          AbstractProtocol2ViewChange.state2]

theorem semiInterpretNodes_getElem! {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) (st : State P1 P2) (i : Nat) :
    (ProofBuilder.semiInterpretNodes interpretNode codec st)[i]! =
      Option.map interpretNodeHelper st.nodes[i]! := by
  have hl := ProofBuilder.semiInterpretNodes_spec interpretNode codec st
  by_cases h : i < st.nodes.length
  · rw [getElem!_pos st.nodes i h, getElem!_pos _ i (by omega)]
    simp only [ProofBuilder.semiInterpretNodes, Dafny.Seq.getElem_gen,
        Fin.getElem_fin]
    split <;> simp_all [interpretNode]
  · rw [getElem!_neg st.nodes i h, getElem!_neg _ i (by omega)]; rfl

theorem seqHonest_semiInterpretNodes {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) (st : State P1 P2) :
    AbstractView.seqHonest
      (ProofBuilder.semiInterpretNodes interpretNode codec st) =
      AbstractView.seqHonest st.nodes := by
  apply List.ext_getElem
  · simp [AbstractView.seqHonest, EnumeratedNetwork.honestNodes,
        ProofBuilder.semiInterpretNodes]
  · intro i h1 h2
    have : i < st.nodes.length := by
      simpa [AbstractView.seqHonest, EnumeratedNetwork.honestNodes] using h2
    simp only [AbstractView.seqHonest, EnumeratedNetwork.honestNodes,
      ProofBuilder.semiInterpretNodes,
      Dafny.Seq.getElem_gen, Fin.getElem_fin, List.getElem_map]
    split <;> simp_all

theorem cp0_getElem (aparams : List (Option ViewAPI.Parameters)) (i : Nat)
    (h : i < (JoinNetwork2.computeParams0
      (ProofBuilder.mapParams ViewImplementation.pp aparams)).length) :
    (JoinNetwork2.computeParams0
      (ProofBuilder.mapParams ViewImplementation.pp aparams))[i] =
      Option.map (fun p => (ViewImplementation.pp p).1)
        (aparams[i]'(by simpa
                         [JoinNetwork2.computeParams0, ProofBuilder.mapParams]
                         using h)) := by
  simp only [JoinNetwork2.computeParams0, ProofBuilder.mapParams,
    Dafny.Seq.getElem_gen, Fin.getElem_fin]
  split <;> rename_i x hx <;> split at hx <;> simp_all

theorem cp1_getElem (aparams : List (Option ViewAPI.Parameters)) (i : Nat)
    (h : i < (JoinNetwork2.computeParams1
      (ProofBuilder.mapParams ViewImplementation.pp aparams)).length) :
    (JoinNetwork2.computeParams1
      (ProofBuilder.mapParams ViewImplementation.pp aparams))[i] =
      Option.map (fun p => (ViewImplementation.pp p).2)
        (aparams[i]'(by simpa
                         [JoinNetwork2.computeParams1, ProofBuilder.mapParams]
                         using h)) := by
  simp only [JoinNetwork2.computeParams1, ProofBuilder.mapParams,
    Dafny.Seq.getElem_gen, Fin.getElem_fin]
  split <;> rename_i x hx <;> split at hx <;> simp_all

theorem cp0_eq (aparams : List (Option ViewAPI.Parameters)) :
    JoinNetwork2.computeParams0
      (ProofBuilder.mapParams ViewImplementation.pp aparams) =
      aparams.map (Option.map fun p => (ViewImplementation.pp p).1) := by
  apply List.ext_getElem
  · simp [JoinNetwork2.computeParams0, ProofBuilder.mapParams]
  · intro i h1 h2
    rw [cp0_getElem aparams i h1]
    simp only [List.getElem_map]

theorem cp1_eq (aparams : List (Option ViewAPI.Parameters)) :
    JoinNetwork2.computeParams1
      (ProofBuilder.mapParams ViewImplementation.pp aparams) =
      aparams.map (Option.map fun p => (ViewImplementation.pp p).2) := by
  apply List.ext_getElem
  · simp [JoinNetwork2.computeParams1, ProofBuilder.mapParams]
  · intro i h1 h2
    rw [cp1_getElem aparams i h1]
    simp only [List.getElem_map]

theorem eb_pin_at (aparams : List (Option ViewAPI.Parameters))
    (pub : EphemeralBroadcastAPI.PublicParameters)
    (hpin : ProofBuilder.Params.PublicAt
      (fun p : EphemeralBroadcastAPI.Parameters => p.toPublicParameters) pub
      (JoinNetwork2.computeParams0
          (ProofBuilder.mapParams ViewImplementation.pp aparams)))
    (i : Nat) (p : ViewAPI.Parameters) (hp : aparams[i]! = some p) :
    p.leader0 = pub.leader0 ∧ p.view = pub.view := by
  rw [cp0_eq] at hpin
  have h := hpin i _ (honestNode_map.2 ⟨p, honestNode_iff_getElem!.2 hp, rfl⟩)
  exact ⟨congrArg EphemeralBroadcastAPI.PublicParameters.leader0 h,
    congrArg EphemeralBroadcastAPI.PublicParameters.view h⟩

theorem vc_pin_at (aparams : List (Option ViewAPI.Parameters))
    (pub : ViewChangeVoteAPI.PublicParameters)
    (hpin : ProofBuilder.Params.PublicAt
      (fun p : ViewChangeVoteAPI.Parameters => p.toPublicParameters) pub
      (JoinNetwork2.computeParams1
          (ProofBuilder.mapParams ViewImplementation.pp aparams)))
    (i : Nat) (p : ViewAPI.Parameters) (hp : aparams[i]! = some p) :
    p.duration0 = pub.duration0 ∧ p.view = pub.view := by
  rw [cp1_eq] at hpin
  have h := hpin i _ (honestNode_map.2 ⟨p, honestNode_iff_getElem!.2 hp, rfl⟩)
  exact ⟨congrArg ViewChangeVoteAPI.PublicParameters.duration0 h,
    congrArg ViewChangeVoteAPI.PublicParameters.view h⟩

theorem seqHonest_getElem! {T : Type} (nodes : List (Option T)) (i : Nat) :
    (AbstractView.seqHonest nodes)[i]! = nodes[i]!.isSome := by
  by_cases h : i < nodes.length
  · rw [getElem!_pos nodes i h, getElem!_pos _ i
        (by simpa [AbstractView.seqHonest, EnumeratedNetwork.honestNodes] using h)]
    simp [AbstractView.seqHonest, EnumeratedNetwork.honestNodes]
  · rw [getElem!_neg nodes i h, getElem!_neg _ i
        (by simpa [AbstractView.seqHonest, EnumeratedNetwork.honestNodes] using h)]
    rfl

theorem reachable_state {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToView.U2 M1 M2))
    (aparams : List (Option ViewAPI.Parameters)) (st : State P1 P2) :
    let cparams := ProofBuilder.mapParams ViewImplementation.pp aparams

    let apcall := interpretPrivateCall pcall0

    let spec1 := AbstractEphemeralBroadcast.spec (Private := P1) (Message := M1)
        (Nonce := Nonce)
    let spec2 := AbstractViewChangeVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let _ctx0 : Context := { first := spec1.ctx0, second := spec2.ctx0 }

    let init := AbstractProtocol2ViewChange.And
      (ProofBuilder.PublicInit (JoinNetwork2.computeParams0 cparams)
          (spec1.Init pcall0.first (JoinNetwork2.computeParams0 cparams)))
      (ProofBuilder.PublicInit (JoinNetwork2.computeParams1 cparams)
          (spec2.Init pcall0.second (JoinNetwork2.computeParams1 cparams)))
    let tickp := AbstractProtocol2ViewChange.And spec1.Tickp spec2.Tickp

    ProofBuilder.TransparentSemiReducedConditionsStateAt crypto
      codec interpretExtra
      interpretNode Invar (ProofBuilder.InitAt
        (S := sig (PrePrivateCall M1 M2 P1 P2) P1 P2 (JoinToView.U2 M1 M2))
        cparams init)
      (ProofBuilder.PublicInit (S := AbstractView.sig
          (Codec.Bytes (JoinToView.U2 M1 M2) → AbstractView.PrivateCall
            (Private P1 P2)) (Private P1 P2) (JoinToView.U2 M1 M2)) aparams
        (AbstractView.Init apcall)) tickp AbstractView.TickOk st := by
  intro cparams apcall spec1 spec2 ctx0 init tickp
  have hl1 := AbstractProtocol2ViewChange.nodes1_spec st.nodes
  have hl2 := AbstractProtocol2ViewChange.nodes2_spec st.nodes
  constructor
  · intro hi
    obtain ⟨hpat0, -, hinit⟩ := hi
    have hpat : EnumeratedNetwork.honestNodes st.nodes = EnumeratedNetwork.honestNodes aparams :=
      hpat0.trans (ProofBuilder.honestNodes_mapParams _ _)
    simp only [init, spec1, spec2, AbstractProtocol2ViewChange.And,
      ProofBuilder.PublicInit, AbstractEphemeralBroadcast.spec,
      AbstractViewChangeVote.spec, AbstractEphemeralBroadcast.Init,
        AbstractViewChangeVote.Init,
      AbstractProtocol2ViewChange.state1,
        AbstractProtocol2ViewChange.state2] at hinit
    obtain ⟨⟨hEpin, hEN, hESup, hEsend, hEps, hEdl⟩,
      ⟨hVpin, hVN, hVex, hVpc, hVps, hVdl, hVpriv, hVmono⟩⟩ := hinit
    rw [← seqHonest_nodes1] at hESup
    change ProofBuilder.Params.PublicAt
      (fun p : EphemeralBroadcastAPI.Parameters => p.toPublicParameters)
        st.extra.first.params
      (JoinNetwork2.computeParams0
          (ProofBuilder.mapParams ViewImplementation.pp aparams))
      at hEpin
    change ProofBuilder.Params.PublicAt
      (fun p : ViewChangeVoteAPI.Parameters => p.toPublicParameters)
        st.extra.second.params
      (JoinNetwork2.computeParams1
          (ProofBuilder.mapParams ViewImplementation.pp aparams))
      at hVpin
    have hnode : ∀ (id : Nat) (n : Node), st.nodes[id]! = some n →
        n.first.vproof = none ∧ n.first.pcert = none ∧ n.first.ccert = none ∧
          n.second.recv = false ∧
        n.second.send = none ∧ n.second.vproof = none ∧ n.second.start = 0 ∧
          n.second.time = 0 ∧
        n.first.cvote = none ∧ n.first.retired = false := by
      intro id n hn
      have hlt : id < st.nodes.length := by
        by_contra h; rw [getElem!_neg st.nodes id h] at hn; cases hn
      have e1 := ((AbstractEphemeralBroadcast.initNodes_iff _).1 hEN) id
          ⟨by omega, by rw [nodes1_getElem!, hn]; rfl⟩
      have e2 := (AbstractViewChangeVote.initNodes_iff _).1 hVN id
          ⟨by omega, by rw [nodes2_getElem!, hn]; rfl⟩
      rw [nodes1_getElem!, hn] at e1
      rw [nodes2_getElem!, hn] at e2
      simp only [Option.map_some, Option.get!_some, Option.isNone_iff_eq_none]
          at e1 e2
      simp only [Bool.not_eq_true] at e2
      simp only [Bool.not_eq_true] at e1
      exact ⟨e1.1, e1.2.1, e1.2.2.1, e2.1, e2.2.1, e2.2.2.1,
        e2.2.2.2.1, e2.2.2.2.2, e1.2.2.2.2.1, e1.2.2.2.2.2⟩
    obtain ⟨id0, hid0, hs0⟩ :=
        (AbstractViewChangeVote.existsHonest_iff _).1 hVex
    rw [← hl2] at hid0
    rw [nodes2_getElem!, Option.isSome_map] at hs0
    have haplen : aparams.length = st.nodes.length := by
      simpa [EnumeratedNetwork.honestNodes] using (congrArg List.length hpat).symm
    have hE0 : ∀ i : Nat, st.nodes[i]!.isSome = aparams[i]!.isSome :=
        fun i => by
      rw [← seqHonest_getElem! st.nodes i, ← seqHonest_getElem! aparams i]
      exact congrArg (·[i]!) hpat
    have hview : st.extra.first.params.view = st.extra.second.params.view := by
      have hs0' : aparams[id0]!.isSome = true := by rw [← hE0]; exact hs0
      obtain ⟨p, hp'⟩ := Option.isSome_iff_exists.mp hs0'
      rw [← (eb_pin_at aparams _ hEpin id0 p hp').2,
          (vc_pin_at aparams _ hVpin id0 p hp').2]
    have hsend : st.extra.first.send = none :=
        Option.isNone_iff_eq_none.mp hEsend
    have hvdl : st.extra.second.deadline = none :=
        Option.isNone_iff_eq_none.mp hVdl
    have hedl : st.extra.first.deadline = none :=
        Option.isNone_iff_eq_none.mp hEdl
    have hico : InterpretContextOk st := by
      refine ⟨fun id ⟨_, hs⟩ => ?_, fun _ => hEdl, fun h => by simp [hedl] at h⟩
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
      simp [InterpretContextOkNodeAt, hn, (hnode id n hn).2.1]
    refine ⟨⟨fun h => by simp [hsend] at h, hview, fun h => by simp [hvdl] at h,
      fun _ => hVdl, ?_, hESup, hico⟩, ?_⟩
    · intro id ⟨hlt, hs⟩
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hnode id n hn
      simp [hn, a1, a2, a5, a6, a7, a8, a9, a10, ViewProofMatch,
        CvoteIsFlagNodeAt, AbstractEphemeralBroadcast.CvoteIsFlagAt]
    · refine ⟨?_, ?_⟩
      ·
        intro i p hp
        have hp' := (honestNode_iff_getElem!.1 hp)
        have hv1 := eb_pin_at aparams _ hEpin i p hp'
        have hv2 := vc_pin_at aparams _ hVpin i p hp'
        exact ViewAPI.PublicParameters.ext hv1.1 hv2.1 hv1.2
      simp only [AbstractView.Init, ProofBuilder.semiInterpretStateExtra,
        interpretExtra,
        seqHonest_semiInterpretNodes]
      have hnot : ¬ AllCommitDelivered st.nodes := by
        intro h
        have := h id0 ⟨hid0, hs0⟩
        obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs0
        rw [hn] at this
        simp [(hnode id0 n hn).2.2.1] at this
      refine ⟨?_, hESup, hEsend, hVpc, hEps, hVps, ?_, hVdl, ?_⟩
      · rw [AbstractView.initNodes_iff]
        intro id ⟨hlt, hs⟩
        rw [semiInterpretNodes_getElem!] at hs ⊢
        rw [Option.isSome_map] at hs
        obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, -, -⟩ := hnode id n hn
        simp [hn, interpretNodeHelper, AbstractView.initNode, a1, a2, a3,
            a4, a5, a7, a8]
      · intro h
        rcases of_decide_eq_true h with h | h
        · exact hnot h
        · simp [AboutToCommit, hsend] at h
      · intro acodec epcertx vproof
        exact hVpriv (AbstractProtocol2ViewChange.codec2 acodec) epcertx vproof
  · rintro ⟨hinv, htick⟩
    obtain ⟨-, hview, -, -, hNI, -, -⟩ := hinv
    simp only [tickp, spec1, spec2, AbstractEphemeralBroadcast.spec,
      AbstractViewChangeVote.spec, tickOk_and st, TickOk, ViewChangeTickOk,
        AbstractEphemeralBroadcast.TickOkHelper] at htick
    obtain ⟨hEt, hVd, hVn⟩ := htick
    simp only [AbstractView.TickOk, ProofBuilder.semiInterpretStateExtra,
        interpretExtra]
    refine ⟨hVd, fun hst id => (AbstractView.nodeTickOk_iff _ _).2
        fun ⟨hlt, hs⟩ => ?_⟩
    dsimp only at hlt hs ⊢
    rw [ProofBuilder.semiInterpretNodes_spec] at hlt ⊢
    rw [semiInterpretNodes_getElem!, Option.isSome_map] at hs
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
    have hVn' := hVn hst id ⟨hlt, hs⟩
    rw [hn] at hVn'
    have hNI' := hNI id ⟨hlt, hs⟩
    simp only [hn, Option.get!_some] at hNI'
    obtain ⟨-, -, -, -, hmatch, -⟩ := hNI'
    rw [semiInterpretNodes_getElem!, hn]
    simp only [Option.map_some, Option.get!_some, interpretNodeHelper]
    refine ⟨hVn', ?_⟩
    rintro ⟨hcom, hvp, htime⟩
    rcases of_decide_eq_true hcom with hall | habout
    · intro id'
      rw [AbstractView.nodeCommitted_iff]
      intro ⟨hlt', hs'⟩
      rw [ProofBuilder.semiInterpretNodes_spec] at hlt'
      rw [semiInterpretNodes_getElem!] at hs' ⊢
      rw [Option.isSome_map] at hs'
      have := hall id' ⟨hlt', hs'⟩
      obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.mp hs'
      rw [hn'] at this ⊢
      simpa [interpretNodeHelper] using this
    · exfalso
      obtain ⟨-, -, -, hdl, hbefore⟩ := habout
      have hb := hbefore id ⟨hlt, hs, hdl⟩
      simp only [hn, Option.get!_some] at hb
      have hvc : n.second.vproof.isSome = true := by
        unfold ViewProofMatch at hmatch; rw [← hmatch]; exact hvp
      simp only [hvc, ↓reduceIte] at hb
      have ht := hEt hdl
      rw [hview] at htime
      rw [htime] at hb
      exact absurd (lt_of_le_of_lt ht hb) (lt_irrefl _)

end ViewRestriction
