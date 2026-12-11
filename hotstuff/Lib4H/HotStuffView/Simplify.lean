import Lib4H.HotStuffView.Defs
import Framework.Link.AbstractProof

open Runtime (NodeID)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffViewRestriction

theorem nodesViewChangeSent_nodes2 (nodes : List (Option Node)) :
    nodesViewChangeSent nodes = AbstractHSViewChangeVote.nodesSent
        (AbstractProtocol2Sum.nodes2 nodes) := by
  have hl := AbstractProtocol2Sum.nodes2_spec nodes
  apply List.ext_getElem
  · simp [nodesViewChangeSent, AbstractHSViewChangeVote.nodesSent, hl,
        -AbstractProtocol2Sum.nodes1_length,
        -AbstractProtocol2Sum.nodes2_length]
  · intro i h1 h2
    have : i < nodes.length := by simpa [nodesViewChangeSent] using h1
    simp only [nodesViewChangeSent, AbstractHSViewChangeVote.nodesSent,
      Dafny.Seq.getElem_gen, Fin.getElem_fin]
    rw [nodes2_getElem]
    cases nodes[i] <;> simp

theorem ebValidContext_iff (nodes : List (Option Node))
    (unseal_ : PreprepareAPI.UnsealQ) :
    AbstractHotStuffRound.ValidContextNodes
      (AbstractProtocol2Sum.nodes1 nodes) unseal_ ↔
    EphemeralBroadcastValidContext nodes unseal_ := by
  have hlen1 := AbstractProtocol2Sum.nodes1_spec nodes
  simp only [EphemeralBroadcastValidContext,
    AbstractHotStuffRound.validContextNodes_iff,
    EphemeralBroadcastValidContextAt, AbstractHotStuffRound.ValidContextAt,
    nodes1_getElem!, ← hlen1]
  apply forall_congr'; intro id
  cases nodes[id]! <;> simp

theorem simplify_next_summarize (nodes : List (Option Node))
    (unseal_ : PreprepareAPI.UnsealQ) : summarize1 nodes unseal_ =
      AbstractHotStuffRound.summarize
        (AbstractProtocol2Sum.nodes1 nodes) unseal_ ∧
    summarize2 nodes = AbstractHSViewChangeVote.summarize
        (AbstractProtocol2Sum.nodes2 nodes) := by
  have hlen1 := AbstractProtocol2Sum.nodes1_spec nodes
  have hlen2 := AbstractProtocol2Sum.nodes2_spec nodes
  constructor
  · simp only [summarize1, AbstractHotStuffRound.summarize,
      AbstractHotStuffRound.Summary.mk.injEq]
    refine ⟨?_, trivial, trivial, trivial, trivial, ?_⟩
    · exact decide_eq_decide.mpr (ebValidContext_iff nodes unseal_).symm
    · simp
        only [AllCommitDelivered, AbstractHotStuffRound.allDelivered_iff,
        nodes1_getElem!, ← hlen1]
      apply decide_eq_decide.mpr
      apply forall_congr'; intro id
      cases nodes[id]! <;> simp
  · simp only [summarize2, AbstractHSViewChangeVote.summarize,
      AbstractHSViewChangeVote.Summary.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · simp only [ExistsViewChangeSent, AbstractHSViewChangeVote.ExistsSent,
        nodesViewChangeSent_nodes2]
      exact decide_eq_decide.mpr Iff.rfl
    · simp only [MajorityViewChangeSent, AbstractHSViewChangeVote.MajoritySent,
        nodesViewChangeSent_nodes2, seqHonest_nodes2]
      exact decide_eq_decide.mpr Iff.rfl
    · simp
        only [AllViewChangeDelivered, AbstractHSViewChangeVote.allDelivered_iff,
        nodes2_getElem!, ← hlen2]
      apply decide_eq_decide.mpr
      apply forall_congr'; intro id
      cases nodes[id]! <;> simp

theorem lockstep1_local {NN M1 M2 C1 C2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (d : Nat) (c : JoinProgram2Sum.X2 C1 C2)
    (l : EnumeratedNetwork.LocalTransition NN) :
    ∃ l', AbstractProtocol2Sum.lockstep1 codec (.local_ d c l) =
      .local_ d c.first l' := by
  cases l <;> simp only [AbstractProtocol2Sum.lockstep1]
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · split <;> exact ⟨_, rfl⟩

theorem proxy1_eq_proxy {P1 P2 Nonce : Type} (crypto : Cryptosystem Nonce)
    (pcall : AbstractHotStuffRound.PrivateCall P1) (st : State P1 P2)
    (node : AbstractHotStuffRound.Node) (unseal_ : PreprepareAPI.UnsealQ) :
    proxy1 crypto pcall st node unseal_ =
      AbstractHotStuffRound.proxy unseal_ pcall crypto
        (AbstractProtocol2Sum.state1 st) node := by
  have hl1 := AbstractProtocol2Sum.nodes1_spec st.nodes
  simp only [proxy1, AbstractHotStuffRound.proxy_old,
    AbstractProtocol2Sum.state1,
    ← hl1, nodes1_getElem!, (simplify_next_summarize st.nodes unseal_).1,
      leader,
    AbstractHotStuffRound.leader, Option.isSome_map]
  congr 1
  apply decide_eq_decide.mpr
  cases st.nodes[ProtocolDefinitions.leader st.extra.first.params.leader0
    st.nodes.length st.extra.first.params.view]! <;> simp

theorem lockstep2_local {NN M1 M2 C1 C2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (d : Nat) (c : JoinProgram2Sum.X2 C1 C2)
    (l : EnumeratedNetwork.LocalTransition NN) :
    ∃ l', AbstractProtocol2Sum.lockstep2 codec (.local_ d c l) =
      .local_ d c.second l' := by
  cases l <;> simp only [AbstractProtocol2Sum.lockstep2]
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · split <;> exact ⟨_, rfl⟩

theorem proxy2_eq_proxy {P1 P2 Nonce : Type} (crypto : Cryptosystem Nonce)
    (pcall : AbstractHSViewChangeVote.PrivateCall P2) (st : State P1 P2)
    (tr2 : AbstractHSViewChangeVote.Transition P2 Nonce)
    (node : AbstractHSViewChangeVote.Node) : proxy2 crypto pcall st tr2 node =
      AbstractHSViewChangeVote.proxy pcall (AbstractProtocol2Sum.state2 st)
          (EnumeratedNetwork.transitionEvent crypto tr2.base) node := by
  have hl2 := AbstractProtocol2Sum.nodes2_spec st.nodes
  simp only [proxy2, AbstractHSViewChangeVote.proxy,
    AbstractProtocol2Sum.state2,
    ← hl2, nodes2_getElem!, (simplify_next_summarize st.nodes default).2,
    AbstractHSViewChangeVote.StateProxy.mk.injEq]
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
    (_h4 : QueryValidity args) :
    match args.tr.base, args.qy with
    | .local_ dest ctx _, some _ =>
      let pcall := applyCodec args.pcall0 args.codec

      let brtr :=
        ProofBuilder.restrictTransition HotStuffViewImplementation.context
        args.crypto args.codec args.ctx0 args.qy args.tr.base
      let rtr :
          AbstractNetwork.Transition Context Nonce (ExtraTransition P1 P2) :=
        { base := brtr, abs := args.tr.abs }

      let tr1 := AbstractProtocol2Sum.transition1 args.codec
          args.ctx0 args.st rtr
      let tr2 := transition2 args.crypto args.codec args.tr args.ctx0 args.qy

      let _evt1 := EnumeratedNetwork.transitionEvent args.crypto tr1.base
      let evt2 := EnumeratedNetwork.transitionEvent args.crypto tr2.base

      (match tr1.base with
        | .local_ _ ctx1 _ =>
          proxy1 args.crypto pcall.first args.st args.st.nodes[dest]!.get!.first
            ctx.unseal_ = AbstractHotStuffRound.proxy ctx1.unseal_
              pcall.first args.crypto
              (AbstractProtocol2Sum.state1 args.st)
                args.st.nodes[dest]!.get!.first
        | .global _ => True) ∧
      proxy2 args.crypto pcall.second args.st tr2
        args.st.nodes[dest]!.get!.second =
          AbstractHSViewChangeVote.proxy pcall.second
          (AbstractProtocol2Sum.state2 args.st) evt2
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
  constructor
  · have htr1 : (AbstractProtocol2Sum.transition1 codec ctx0 st
        { base := ProofBuilder.restrictTransition
            HotStuffViewImplementation.context crypto codec ctx0
            (some qy) (.local_ dest ctx l), abs := abs }).base =
        AbstractProtocol2Sum.lockstep1 codec (.local_ dest
          (HotStuffViewImplementation.context codec
            (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l))
            qy ctx) l) := by
      simp [AbstractProtocol2Sum.transition1,
        AbstractProtocol2Sum.wrapTransition,
        ProofBuilder.restrictTransition, h2, h3']
    rw [htr1]
    obtain ⟨l', e⟩ := lockstep1_local codec dest
      (HotStuffViewImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) qy ctx)
      l
    rw [e]
    exact proxy1_eq_proxy _ _ _ _ _
  · exact proxy2_eq_proxy _ _ _ _ _

theorem tickOk_and {P1 P2 : Type} (st : State P1 P2) :
    AbstractProtocol2Sum.And AbstractHotStuffRound.TickOk
      AbstractHSViewChangeVote.TickOk st ↔ TickOk st := by
  have hl2 := AbstractProtocol2Sum.nodes2_spec st.nodes
  simp only [AbstractProtocol2Sum.And, AbstractHotStuffRound.TickOk,
    AbstractHSViewChangeVote.TickOk, TickOk,
    AbstractHSViewChangeVote.TickOkHelper,
    ViewChangeTickOk, AbstractProtocol2Sum.state1,
      AbstractProtocol2Sum.state2,
    AbstractHSViewChangeVote.NodesTickOk, NodesTickOk,
      AbstractHSViewChangeVote.nodeTickOk_iff,
    NodeTickOk, nodes2_getElem!, ← hl2]
  refine and_congr Iff.rfl (and_congr
      (and_congr Iff.rfl (imp_congr_right fun _ => forall_congr' fun id => ?_)) Iff.rfl)
  cases st.nodes[id]! <;> simp

theorem node_other {M1 M2 P1 P2 Nonce : Type} (ctx0 : Context)
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2)) (st : State P1 P2)
    (dest : Nat) (c : Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (abs : ExtraTransition P1 P2)
    (i : Nat) (n : Node) (h : i ≠ dest) :
    AbstractProtocol2Sum.node codec ctx0
      (AbstractHotStuffRound.nextNode
      (pcall0.first (AbstractProtocol2Sum.codec1 codec)) crypto
      (AbstractProtocol2Sum.codec1 codec))
      (AbstractHSViewChangeVote.nextNode
          (pcall0.second (AbstractProtocol2Sum.codec2 codec)) crypto
          (AbstractProtocol2Sum.codec2 codec)) st
      { base := .local_ dest c l, abs := abs } i n = n := by
  simp only [AbstractProtocol2Sum.node,
    AbstractProtocol2Sum.transition1,
    AbstractProtocol2Sum.transition2,
      AbstractProtocol2Sum.wrapTransition]
  split_ifs
  all_goals
    first
    | obtain ⟨l1, e1⟩ := lockstep1_local codec dest c l
      obtain ⟨l2, e2⟩ := lockstep2_local codec dest c l
      rw [e1, e2]
      simp
        [AbstractHotStuffRound.nextNode, AbstractHSViewChangeVote.nextNode,
          h]
    | obtain ⟨l1, e1⟩ := lockstep1_local codec dest ctx0 l
      obtain ⟨l2, e2⟩ := lockstep2_local codec dest ctx0 l
      rw [e1, e2]
      simp
        [AbstractHotStuffRound.nextNode, AbstractHSViewChangeVote.nextNode,
          h]

theorem nodes1_set (nodes : List (Option Node)) (i : Nat) (x : Node) :
    AbstractProtocol2Sum.nodes1 (nodes.set i (some x)) =
      (AbstractProtocol2Sum.nodes1 nodes).set i (some x.first) := by
  apply List.ext_getElem
  · simp [AbstractProtocol2Sum.nodes1]
  · intro j h1 h2
    rw [nodes1_getElem]
    simp only [List.getElem_set]
    split
    · rfl
    · rw [nodes1_getElem]

theorem nodes2_set (nodes : List (Option Node)) (i : Nat) (x : Node) :
    AbstractProtocol2Sum.nodes2 (nodes.set i (some x)) =
      (AbstractProtocol2Sum.nodes2 nodes).set i (some x.second) := by
  apply List.ext_getElem
  · simp [AbstractProtocol2Sum.nodes2]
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
          ctx.unseal_
      args.qy.isSome = true ∧
      (match tr1.base with | .local_ _ _ _ => True | .global _ => False) ∧
      (match tr1.base with | .local_ dest1 _ _ => dest1 =
                            dest | .global _ => False) ∧
      (match tr1.base with | .local_ _ ctx1 _ => ¬ ctx1.retire
                            () | .global _ => False) ∧
      ¬ args.st.nodes[dest]!.get!.first.retired ∧
      ¬ AbstractHotStuffRound.Retiring args.st.time tr1 ∧
      AbstractHotStuffRound.RetireOk st1.node tr1 ∧
      ¬ AbstractHotStuffRound.Broken st1.extra st1.node tr1 ∧
      AbstractHotStuffRound.nextNodeLocal pcall.first args.crypto
          (AbstractProtocol2Sum.codec1 args.codec) st1 tr1 =
        AbstractHotStuffRound.nextNodeRule pcall.first args.crypto
          (AbstractProtocol2Sum.codec1 args.codec) st1 tr1 ∧
      (let leader := HotStuffViewRestriction.leader args.st.extra
          args.st.nodes.length
       st1.leaderok = decide
         (leader < args.st.nodes.length ∧ args.st.nodes[leader]!.isSome = true))
    | .global _ => True := by
  obtain ⟨crypto, cparams, codec, ctx0, pcall0, st, ⟨base, abs⟩, qy⟩ := args
  cases base with
  | global g => trivial
  | local_ dest ctx l =>
  simp only at h2 h3 ⊢
  obtain ⟨-, -, -, -, hNI, -, -, ⟨-, hbroken⟩, -⟩ := h5
  have hq : qy.isSome = true := h4.1.mp ⟨h2, h3⟩
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hq
  have hret : ¬ st.nodes[dest]!.get!.first.retired :=
      (nodesInvar_cvote st hNI dest ⟨h2, h3⟩).1
  obtain ⟨l', e⟩ := lockstep1_local codec dest
    (HotStuffViewImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q ctx) l
  have htr1 :
      (transition1 crypto codec ⟨.local_ dest ctx l, abs⟩ ctx0 (some q)).base =
      .local_ dest (HotStuffViewImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q
          ctx).first l' := by
    simp only [transition1, base1]; exact e
  have hro : AbstractHotStuffRound.RetireOk st.nodes[dest]!.get!.first
      (transition1 crypto codec ⟨.local_ dest ctx l, abs⟩ ctx0 (some q)) := by
    simp only [AbstractHotStuffRound.RetireOk, htr1]
    intro h; exact absurd h hret
  have hnb : ¬ AbstractHotStuffRound.Broken
      (proxy1 crypto (applyCodec pcall0 codec).first st
        st.nodes[dest]!.get!.first ctx.unseal_).extra
      (proxy1 crypto (applyCodec pcall0 codec).first st
        st.nodes[dest]!.get!.first ctx.unseal_).node
      (transition1 crypto codec ⟨.local_ dest ctx l, abs⟩ ctx0 (some q)) := by
    simp only [AbstractHotStuffRound.Broken, proxy1, htr1, true_and]
    rw [hbroken]
    simp only [Bool.false_eq_true, false_or, not_not]
    exact hro
  refine ⟨rfl, ?_, ?_, ?_, hret, ?_, hro, hnb, ?_, ?_⟩
  · rw [htr1]; trivial
  · rw [htr1]
  · rw [htr1]
    simp [HotStuffViewImplementation.context, RuntimeLibrary.futureFalse]
  · simp only [AbstractHotStuffRound.Retiring, htr1]
    simp [HotStuffViewImplementation.context, RuntimeLibrary.futureFalse]
  · simp only [AbstractHotStuffRound.nextNodeLocal, hnb, not_false_eq_true,
      ↓reduceIte]
  · simp only [proxy1]
    apply decide_eq_decide.mpr
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h =>
        ⟨h.1, h.2, (nodesInvar_cvote st hNI _ h).1⟩⟩

theorem phaseReceiveOk_not_held {Private Message : Type}
    {codec : Codec.Bytes Message}
    {phase : HotStuffRoundAPI.CheckViewProofQ → Private → NodeID →
      Runtime.Message → List Runtime.Signature → AbstractHotStuffRound.Phase}
    {unseal_ : PreprepareAPI.UnsealQ} {vsend : Option ProtocolDefinitions.ViewValue}
    {priv : Private} {held : Bool} {id : NodeID} {evt : Runtime.Event}
    (h : AbstractHotStuffRound.PhaseReceiveOk codec phase unseal_ vsend priv
      held id evt) : held = false := by
  unfold AbstractHotStuffRound.PhaseReceiveOk at h
  split at h
  · simpa using h.2.2.1
  · exact h.elim

theorem eb_nextNodeRule_cvote {Private Message Nonce : Type}
    (pcall : AbstractHotStuffRound.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractHotStuffRound.StateProxy Private)
    (tr : AbstractHotStuffRound.Transition Private Nonce)
    (hr : ¬ AbstractHotStuffRound.Retiring st.time tr)
    (hn : ¬ st.node.retired)
    (hc : AbstractHotStuffRound.CvoteIsFlagAt st.node)
    (hpc : AbstractHotStuffRound.PcvoteIsFlagAt st.node)
    (hok : st.extra.ctxok = true)
    (hstep : match tr.base with
      | .local_ _ ctx _ =>
        AbstractHotStuffRound.ValidContextExtra st.extra ctx.unseal_ ∧
          st.xz.validContext = true ∧ AbstractHotStuffRound.RetireOk st.node tr
      | .global _ => True) :
    ¬ (AbstractHotStuffRound.nextNodeRule pcall crypto codec
        st tr).retired ∧ AbstractHotStuffRound.CvoteIsFlagAt
      (AbstractHotStuffRound.nextNodeRule pcall crypto codec st tr) ∧
    AbstractHotStuffRound.PcvoteIsFlagAt
      (AbstractHotStuffRound.nextNodeRule pcall crypto codec st tr) := by
  obtain ⟨base, abs⟩ := tr
  have hc' := hc hn
  have hpc' := hpc hn
  generalize hN : AbstractHotStuffRound.nextNodeRule pcall crypto codec st
    ⟨base, abs⟩ = N
  unfold AbstractHotStuffRound.CvoteIsFlagAt AbstractHotStuffRound.PcvoteIsFlagAt
  unfold AbstractHotStuffRound.nextNodeRule at hN
  cases base with
  | global g =>
    simp only [hr, ↓reduceIte, hok, decide_true, Bool.and_self,
      Bool.true_or] at hN
    subst hN
    exact ⟨hn, fun _ => hc', fun _ => hpc'⟩
  | local_ dest ctx l =>
    simp only at hstep
    obtain ⟨hs1, hs2, hs3⟩ := hstep
    simp only [hr, ↓reduceIte, hok, hs1, hs2, hs3, and_self, decide_true,
      Bool.and_self, Bool.true_or] at hN
    repeat' (split at hN)
    all_goals (subst hN)
    all_goals first
      | exact ⟨hn, fun _ => hc', fun _ => hpc'⟩
      | (have hh := phaseReceiveOk_not_held
          (‹AbstractHotStuffRound.PhaseReceiveOk _ _ _ _ _ _ _ _ ∧ _›).1
         refine ⟨hn, fun _ => ?_, fun _ => ?_⟩ <;> simp_all)

theorem simplify_next {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (h1 : QueryValidity args) :
    let _pcall := applyCodec args.pcall0 args.codec

    let spec1 := AbstractHotStuffRound.spec (Private := P1) (Message := M1)
        (Nonce := Nonce)
    let spec2 := AbstractHSViewChangeVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let _qyp := AbstractProtocol2Sum.QueryOk
        (spec1.Qyp args.crypto (AbstractProtocol2Sum.codec1 args.codec)
        args.pcall0.first)
        (spec2.Qyp args.crypto (AbstractProtocol2Sum.codec2 args.codec)
        args.pcall0.second)

    let tickp := AbstractProtocol2Sum.And spec1.Tickp spec2.Tickp

    let extra' := AbstractProtocol2Sum.extra args.codec args.ctx0
        (spec1.extra' args.crypto
            (AbstractProtocol2Sum.codec1 args.codec) args.pcall0.first)
          (spec2.extra' args.crypto
            (AbstractProtocol2Sum.codec2 args.codec) args.pcall0.second)
    let node' := AbstractProtocol2Sum.node args.codec args.ctx0
        (spec1.node' args.crypto (AbstractProtocol2Sum.codec1 args.codec)
            args.pcall0.first) (spec2.node' args.crypto
            (AbstractProtocol2Sum.codec2 args.codec) args.pcall0.second)

    let brtr :=
      ProofBuilder.restrictTransition HotStuffViewImplementation.context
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
    ProofBuilder.next tickp extra' node' args.st rtr =
        HotStuffViewRestriction.next args := by
  obtain ⟨crypto, cparams, codec, ctx0, pcall0, st, ⟨base, abs⟩, qy⟩ := args
  have hT := tickOk_and st
  have hl1 := AbstractProtocol2Sum.nodes1_spec st.nodes
  have hl2 := AbstractProtocol2Sum.nodes2_spec st.nodes
  cases base with
  | global g =>
    refine ⟨trivial, ?_⟩
    simp only [ProofBuilder.next, HotStuffViewRestriction.next,
      AbstractHotStuffRound.spec,
      AbstractHSViewChangeVote.spec, ProofBuilder.restrictTransition,
      AbstractProtocol2Sum.extra,
        AbstractHotStuffRound.nextBase_old,
      AbstractHSViewChangeVote.nextBase,
        AbstractHSViewChangeVote.nextBaseHelper_old,
      AbstractProtocol2Sum.transition1,
        AbstractProtocol2Sum.transition2,
      AbstractProtocol2Sum.wrapTransition,
        AbstractProtocol2Sum.lockstep1,
      AbstractProtocol2Sum.lockstep2]
    cases g <;> simp [hT, AbstractProtocol2Sum.state1,
        AbstractProtocol2Sum.state2]
  | local_ dest ctx l =>
    have hq := h1.1
    simp only at hq
    by_cases hv : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
    · obtain ⟨q, rfl⟩ : ∃ q, qy = some q :=
          Option.isSome_iff_exists.mp (hq.mp hv)
      have h2 : dest < st.nodes.length := hv.1
      have h3' : st.nodes[dest].isSome =
          true := by rw [← getElem!_pos st.nodes dest h2]; exact hv.2
      have hJ1 : AbstractProtocol2Sum.transition1 codec ctx0 st
          { base := .local_ dest (HotStuffViewImplementation.context codec
              (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q ctx)
                l, abs := abs } =
          transition1 crypto codec { base := .local_ dest ctx l, abs := abs }
            ctx0 (some q) := by
        simp [AbstractProtocol2Sum.transition1,
          AbstractProtocol2Sum.wrapTransition,
          h2, h3', transition1, base1]
      have hJ2 : AbstractProtocol2Sum.transition2 codec ctx0 st
          { base := .local_ dest (HotStuffViewImplementation.context codec
              (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q ctx)
                l, abs := abs } =
          transition2 crypto codec { base := .local_ dest ctx l, abs := abs }
            ctx0 (some q) := by
        simp [AbstractProtocol2Sum.transition2,
          AbstractProtocol2Sum.wrapTransition, h2, h3', transition2]
      obtain ⟨l1, e1⟩ :=
              lockstep1_local codec dest (HotStuffViewImplementation.context codec
              (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q ctx) l
      obtain ⟨l2, e2⟩ :=
              lockstep2_local codec dest (HotStuffViewImplementation.context codec
              (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q ctx) l
      have hT1 :
          transition1 crypto codec { base := .local_ dest ctx l, abs := abs }
          ctx0 (some q) =
          { base := .local_ dest (HotStuffViewImplementation.context codec
              (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q ctx).first
                l1, abs := abs.first } := by
        simp only [transition1, base1, e1]
      have hT2 :
          transition2 crypto codec { base := .local_ dest ctx l, abs := abs }
          ctx0 (some q) =
          { base := AbstractProtocol2Sum.lockstep2 codec (.local_ dest
            (HotStuffViewImplementation.context codec
              (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q ctx) l),
            abs := abs.second } := rfl
      have hNN : nextNodes ⟨crypto, cparams, codec, ctx0, pcall0, st,
            ⟨.local_ dest ctx l, abs⟩, some q⟩ =
          st.nodes.set dest (some (AbstractProtocol2Sum.node codec ctx0
            (AbstractHotStuffRound.nextNode
                (pcall0.first (AbstractProtocol2Sum.codec1 codec)) crypto
                (AbstractProtocol2Sum.codec1 codec))
            (AbstractHSViewChangeVote.nextNode
                (pcall0.second (AbstractProtocol2Sum.codec2 codec))
                crypto (AbstractProtocol2Sum.codec2 codec)) st
            { base := .local_ dest (HotStuffViewImplementation.context codec
              (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q ctx)
                l, abs := abs }
            dest st.nodes[dest]!.get!)) := by
        simp only [nextNodes, hv, and_self, ↓reduceIte]
        congr 2
        simp only [AbstractProtocol2Sum.node, hJ1, hJ2,
            JoinProgram2Sum.X2.mk.injEq]
        constructor
        · rw [hT1, proxy1_eq_proxy]
          simp only [AbstractHotStuffRound.nextNode, ite_true]
          rfl
        · rw [hT2, proxy2_eq_proxy _ _ _ _ _]
          simp only [e2, AbstractHSViewChangeVote.nextNode, ite_true]
          rfl
      refine ⟨fun _ => ?_, ?_⟩
      · simp only [AbstractHotStuffRound.spec, AbstractHSViewChangeVote.spec,
          ProofBuilder.restrictTransition]
        rw [hNN]
        simp [h2]
      · simp only [ProofBuilder.next, HotStuffViewRestriction.next,
          AbstractHotStuffRound.spec,
          AbstractHSViewChangeVote.spec, ProofBuilder.restrictTransition, hNN]
        have hNE : ProofBuilder.nextNodes
              (AbstractProtocol2Sum.node codec ctx0
              (AbstractHotStuffRound.nextNode
              (pcall0.first (AbstractProtocol2Sum.codec1 codec)) crypto
              (AbstractProtocol2Sum.codec1 codec))
              (AbstractHSViewChangeVote.nextNode
                  (pcall0.second (AbstractProtocol2Sum.codec2 codec))
                  crypto (AbstractProtocol2Sum.codec2 codec))) st
            { base := .local_ dest (HotStuffViewImplementation.context codec
                (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q ctx)
                  l, abs := abs } =
            st.nodes.set dest (some (AbstractProtocol2Sum.node codec ctx0
              (AbstractHotStuffRound.nextNode
                  (pcall0.first (AbstractProtocol2Sum.codec1 codec))
                  crypto (AbstractProtocol2Sum.codec1 codec))
              (AbstractHSViewChangeVote.nextNode
                  (pcall0.second (AbstractProtocol2Sum.codec2 codec))
                  crypto (AbstractProtocol2Sum.codec2 codec)) st
              { base := .local_ dest (HotStuffViewImplementation.context codec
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
        have hv1 : dest < (AbstractProtocol2Sum.state1 st).nodes.length ∧
            (AbstractProtocol2Sum.state1 st).nodes[dest]!.isSome =
              true := by
          simp only [AbstractProtocol2Sum.state1, nodes1_getElem!, ← hl1,
              Option.isSome_map]
          exact hv
        have hv2 : dest < (AbstractProtocol2Sum.state2 st).nodes.length ∧
            (AbstractProtocol2Sum.state2 st).nodes[dest]!.isSome =
              true := by
          simp only [AbstractProtocol2Sum.state2, nodes2_getElem!, ← hl2,
              Option.isSome_map]
          exact hv
        have hH2 : ∃ n, HonestNode (AbstractProtocol2Sum.state2 st).nodes dest n := by
          obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hv2.2
          rw [getElem!_pos (AbstractProtocol2Sum.state2 st).nodes dest hv2.1] at hn
          refine ⟨n, ?_⟩
          unfold HonestNode
          rw [List.getElem?_eq_getElem hv2.1]
          simp [hn]
        simp only [nextExtra, hv, and_self, ↓reduceIte,
          AbstractProtocol2Sum.extra, hJ1, hJ2,
          JoinProgram2Sum.X2.mk.injEq]
        constructor
        · rw [hT1, proxy1_eq_proxy, (simplify_next_summarize _ _).1, nodes1_set]
          simp only [AbstractHotStuffRound.nextBase_old, hv1,
              AbstractHotStuffRound.nextNodes_old]
          have hn1 : (AbstractProtocol2Sum.state1 st).nodes[dest]!.get! =
              st.nodes[dest]!.get!.first := by
            obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hv.2
            simp only [AbstractProtocol2Sum.state1, nodes1_getElem!, hn]
            rfl
          simp only [and_self, not_true_eq_false, ↓reduceIte, hn1,
            AbstractProtocol2Sum.node,
            hJ1, hT1, AbstractHotStuffRound.nextNode]
          rfl
        · rw [hT2, proxy2_eq_proxy _ _ _ _ _,
            (simplify_next_summarize _ ctx.unseal_).2, nodes2_set]
          have hn2 : (AbstractProtocol2Sum.state2 st).nodes[dest]!.get! =
              st.nodes[dest]!.get!.second := by
            obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hv.2
            simp only [AbstractProtocol2Sum.state2, nodes2_getElem!, hn]
            rfl
          simp only [AbstractHSViewChangeVote.nextBase,
              AbstractHSViewChangeVote.nextBaseHelper_old, e2, hv2,
            ↓reduceIte, AbstractHSViewChangeVote.nextNodes_old, hn2,
              AbstractProtocol2Sum.node,
            hJ2, hT2, AbstractHSViewChangeVote.nextNode, and_self, hH2]
          rfl
    · have hqn : qy = none := by
        cases qy with
        | none => rfl
        | some q => exact absurd (hq.mpr rfl) hv
      subst hqn
      refine ⟨fun h => absurd h hv, ?_⟩
      have hN : ProofBuilder.nextNodes
            (AbstractProtocol2Sum.node codec ctx0
            (AbstractHotStuffRound.nextNode
            (pcall0.first (AbstractProtocol2Sum.codec1 codec)) crypto
            (AbstractProtocol2Sum.codec1 codec))
            (AbstractHSViewChangeVote.nextNode
                (pcall0.second (AbstractProtocol2Sum.codec2 codec))
                crypto (AbstractProtocol2Sum.codec2 codec))) st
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
      simp only [ProofBuilder.next, HotStuffViewRestriction.next,
        AbstractHotStuffRound.spec,
        AbstractHSViewChangeVote.spec, hN, ProofBuilder.restrictTransition,
          nextNodes, nextExtra,
        hv, ↓reduceIte]
      simp only [AbstractProtocol2Sum.extra,
        AbstractProtocol2Sum.transition1,
        AbstractProtocol2Sum.transition2,
          AbstractProtocol2Sum.wrapTransition, hv,
        ↓reduceIte]
      obtain ⟨l1, e1⟩ := lockstep1_local codec dest ctx0 l
      obtain ⟨l2, e2⟩ := lockstep2_local codec dest ctx0 l
      have hv1 :
          ¬ (dest < (AbstractProtocol2Sum.state1 st).nodes.length ∧
          (AbstractProtocol2Sum.state1 st).nodes[dest]!.isSome =
            true) := by
        simp only [AbstractProtocol2Sum.state1, nodes1_getElem!, ← hl1,
            Option.isSome_map]
        exact hv
      have hv2 :
          ¬ (dest < (AbstractProtocol2Sum.state2 st).nodes.length ∧
          (AbstractProtocol2Sum.state2 st).nodes[dest]!.isSome =
            true) := by
        simp only [AbstractProtocol2Sum.state2, nodes2_getElem!, ← hl2,
            Option.isSome_map]
        exact hv
      have hH2n : ¬ ∃ n, HonestNode (AbstractProtocol2Sum.nodes2 st.nodes) dest n := by
        rintro ⟨n, hn⟩
        have hn' : (AbstractProtocol2Sum.state2 st).nodes[dest]? = some n := hn
        obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hn'
        exact hv2 ⟨hlt, by rw [getElem!_pos (AbstractProtocol2Sum.state2 st).nodes dest hlt, heq]; rfl⟩
      have hH2n' : ¬ ∃ n, HonestNode (AbstractProtocol2Sum.state2 st).nodes dest n := hH2n
      simp only [e1, e2, AbstractHotStuffRound.nextBase_old,
        AbstractHSViewChangeVote.nextBase,
        AbstractHSViewChangeVote.nextBaseHelper_old, hv1, hv2, hH2n',
          not_false_eq_true, ↓reduceIte]
      simp [AbstractProtocol2Sum.state1,
          AbstractProtocol2Sum.state2]
      all_goals (try simp only [transition2, e2])
      all_goals rfl

theorem semiInterpretNodes_getElem! {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (Message M1 M2)) (st : State P1 P2) (i : Nat) :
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
    (codec : Codec.Bytes (Message M1 M2)) (st : State P1 P2) :
    AbstractHotStuffView.seqHonest
      (ProofBuilder.semiInterpretNodes interpretNode codec st) =
      AbstractHotStuffView.seqHonest st.nodes := by
  apply List.ext_getElem
  · simp [AbstractHotStuffView.seqHonest, EnumeratedNetwork.honestNodes,
        ProofBuilder.semiInterpretNodes]
  · intro i h1 h2
    have : i < st.nodes.length := by
      simpa [AbstractHotStuffView.seqHonest, EnumeratedNetwork.honestNodes]
        using h2
    simp only [AbstractHotStuffView.seqHonest, EnumeratedNetwork.honestNodes,
      ProofBuilder.semiInterpretNodes,
      Dafny.Seq.getElem_gen, Fin.getElem_fin, List.getElem_map]
    split <;> simp_all

theorem cp0_getElem (aparams : List (Option HotStuffViewAPI.Parameters))
    (i : Nat)
    (h : i < (JoinNetwork2.computeParams0
      (ProofBuilder.mapParams HotStuffViewImplementation.pp aparams)).length) :
    (JoinNetwork2.computeParams0
      (ProofBuilder.mapParams HotStuffViewImplementation.pp aparams))[i] =
      Option.map (fun p => (HotStuffViewImplementation.pp p).1)
        (aparams[i]'(by simpa
                         [JoinNetwork2.computeParams0, ProofBuilder.mapParams]
                         using h)) := by
  simp only [JoinNetwork2.computeParams0, ProofBuilder.mapParams,
    Dafny.Seq.getElem_gen, Fin.getElem_fin]
  split <;> rename_i x hx <;> split at hx <;> simp_all

theorem cp1_getElem (aparams : List (Option HotStuffViewAPI.Parameters))
    (i : Nat)
    (h : i < (JoinNetwork2.computeParams1
      (ProofBuilder.mapParams HotStuffViewImplementation.pp aparams)).length) :
    (JoinNetwork2.computeParams1
      (ProofBuilder.mapParams HotStuffViewImplementation.pp aparams))[i] =
      Option.map (fun p => (HotStuffViewImplementation.pp p).2)
        (aparams[i]'(by simpa
                         [JoinNetwork2.computeParams1, ProofBuilder.mapParams]
                         using h)) := by
  simp only [JoinNetwork2.computeParams1, ProofBuilder.mapParams,
    Dafny.Seq.getElem_gen, Fin.getElem_fin]
  split <;> rename_i x hx <;> split at hx <;> simp_all

theorem cp0_eq (aparams : List (Option HotStuffViewAPI.Parameters)) :
    JoinNetwork2.computeParams0
      (ProofBuilder.mapParams HotStuffViewImplementation.pp aparams) =
      aparams.map (Option.map fun p => (HotStuffViewImplementation.pp p).1) := by
  apply List.ext_getElem
  · simp [JoinNetwork2.computeParams0, ProofBuilder.mapParams]
  · intro i h1 h2
    rw [cp0_getElem aparams i h1]
    simp only [List.getElem_map]

theorem cp1_eq (aparams : List (Option HotStuffViewAPI.Parameters)) :
    JoinNetwork2.computeParams1
      (ProofBuilder.mapParams HotStuffViewImplementation.pp aparams) =
      aparams.map (Option.map fun p => (HotStuffViewImplementation.pp p).2) := by
  apply List.ext_getElem
  · simp [JoinNetwork2.computeParams1, ProofBuilder.mapParams]
  · intro i h1 h2
    rw [cp1_getElem aparams i h1]
    simp only [List.getElem_map]

theorem eb_pin_at (aparams : List (Option HotStuffViewAPI.Parameters))
    (pub : HotStuffRoundAPI.PublicParameters)
    (hpin : ProofBuilder.Params.PublicAt
      (fun p : HotStuffRoundAPI.Parameters => p.toPublicParameters) pub
      (JoinNetwork2.computeParams0
          (ProofBuilder.mapParams HotStuffViewImplementation.pp aparams)))
    (i : Nat) (p : HotStuffViewAPI.Parameters) (hp : aparams[i]! = some p) :
    p.leader0 = pub.leader0 ∧ p.view = pub.view := by
  rw [cp0_eq] at hpin
  have h := hpin i _ (honestNode_map.2 ⟨p, honestNode_iff_getElem!.2 hp, rfl⟩)
  exact ⟨congrArg HotStuffRoundAPI.PublicParameters.leader0 h,
    congrArg HotStuffRoundAPI.PublicParameters.view h⟩

theorem vc_pin_at (aparams : List (Option HotStuffViewAPI.Parameters))
    (pub : HSViewChangeVoteAPI.PublicParameters)
    (hpin : ProofBuilder.Params.PublicAt
      (fun p : HSViewChangeVoteAPI.Parameters => p.toPublicParameters) pub
      (JoinNetwork2.computeParams1
          (ProofBuilder.mapParams HotStuffViewImplementation.pp aparams)))
    (i : Nat) (p : HotStuffViewAPI.Parameters) (hp : aparams[i]! = some p) :
    p.duration0 = pub.duration0 ∧ p.view = pub.view := by
  rw [cp1_eq] at hpin
  have h := hpin i _ (honestNode_map.2 ⟨p, honestNode_iff_getElem!.2 hp, rfl⟩)
  exact ⟨congrArg HSViewChangeVoteAPI.PublicParameters.duration0 h,
    congrArg HSViewChangeVoteAPI.PublicParameters.view h⟩

theorem seqHonest_getElem! {T : Type} (nodes : List (Option T)) (i : Nat) :
    (AbstractHotStuffView.seqHonest nodes)[i]! = nodes[i]!.isSome := by
  by_cases h : i < nodes.length
  · rw [getElem!_pos nodes i h, getElem!_pos _ i
        (by simpa [AbstractHotStuffView.seqHonest,
          EnumeratedNetwork.honestNodes] using h)]
    simp [AbstractHotStuffView.seqHonest, EnumeratedNetwork.honestNodes]
  · rw [getElem!_neg nodes i h, getElem!_neg _ i
        (by simpa [AbstractHotStuffView.seqHonest,
          EnumeratedNetwork.honestNodes] using h)]
    rfl

theorem reachable_state {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2))
    (aparams : List (Option HotStuffViewAPI.Parameters)) (st : State P1 P2) :
    let cparams := ProofBuilder.mapParams HotStuffViewImplementation.pp aparams

    let apcall := interpretPrivateCall pcall0

    let spec1 := AbstractHotStuffRound.spec (Private := P1) (Message := M1)
        (Nonce := Nonce)
    let spec2 := AbstractHSViewChangeVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
    let _ctx0 : Context := { first := spec1.ctx0, second := spec2.ctx0 }

    let init := AbstractProtocol2Sum.And
      (ProofBuilder.PublicInit (JoinNetwork2.computeParams0 cparams)
          (spec1.Init pcall0.first (JoinNetwork2.computeParams0 cparams)))
      (ProofBuilder.PublicInit (JoinNetwork2.computeParams1 cparams)
          (spec2.Init pcall0.second (JoinNetwork2.computeParams1 cparams)))
    let tickp := AbstractProtocol2Sum.And spec1.Tickp spec2.Tickp

    ProofBuilder.TransparentSemiReducedConditionsStateAt crypto
      codec interpretExtra
      interpretNode Invar (ProofBuilder.InitAt
        (S := sig (PrePrivateCall M1 M2 P1 P2) P1 P2 (Message M1 M2))
        cparams init)
      (ProofBuilder.PublicInit (S := AbstractHotStuffView.sig
          (Codec.Bytes (Message M1 M2) → AbstractHotStuffView.PrivateCall
            (Private P1 P2)) (Private P1 P2) (Message M1 M2)) aparams
        (AbstractHotStuffView.Init apcall)) tickp AbstractHotStuffView.TickOk
        st := by
  intro cparams apcall spec1 spec2 ctx0 init tickp
  have hl1 := AbstractProtocol2Sum.nodes1_spec st.nodes
  have hl2 := AbstractProtocol2Sum.nodes2_spec st.nodes
  constructor
  · intro hi
    obtain ⟨hpat0, -, hinit⟩ := hi
    have hpat : EnumeratedNetwork.honestNodes st.nodes =
        EnumeratedNetwork.honestNodes aparams :=
      hpat0.trans (ProofBuilder.honestNodes_mapParams _ _)
    simp only [init, spec1, spec2, AbstractProtocol2Sum.And,
      ProofBuilder.PublicInit, AbstractHotStuffRound.spec,
      AbstractHSViewChangeVote.spec, AbstractHotStuffRound.Init,
        AbstractHSViewChangeVote.Init,
      AbstractProtocol2Sum.state1,
        AbstractProtocol2Sum.state2] at hinit
    obtain ⟨⟨hEpin, hEN, hESup, hEsend, hEps, hEctx, hEdl, hEbr, hEexcl⟩,
      ⟨hVpin, hVN, hVex, hVpc, hVps, hVdl, hVpriv, hVmono, hVans⟩⟩ := hinit
    rw [← seqHonest_nodes1] at hESup
    change ProofBuilder.Params.PublicAt
      (fun p : HotStuffRoundAPI.Parameters => p.toPublicParameters)
        st.extra.first.params
      (JoinNetwork2.computeParams0
          (ProofBuilder.mapParams HotStuffViewImplementation.pp aparams))
      at hEpin
    change ProofBuilder.Params.PublicAt
      (fun p : HSViewChangeVoteAPI.Parameters => p.toPublicParameters)
        st.extra.second.params
      (JoinNetwork2.computeParams1
          (ProofBuilder.mapParams HotStuffViewImplementation.pp aparams))
      at hVpin
    have hnode : ∀ (id : Nat) (n : Node), st.nodes[id]! = some n →
        n.first.vproof = none ∧ n.first.pcert = none ∧
          n.first.pccert = none ∧ n.first.ccert = none ∧
          n.first.precv = none ∧ n.first.pvote = none ∧
          n.first.pcvote = none ∧ n.first.cvote = none ∧
          n.first.retired = false ∧
          n.second.recv = false ∧
        n.second.send = none ∧ n.second.vproof = none ∧ n.second.start = 0 ∧
          n.second.time = 0 := by
      intro id n hn
      have hlt : id < st.nodes.length := by
        by_contra h; rw [getElem!_neg st.nodes id h] at hn; cases hn
      have e1 := ((AbstractHotStuffRound.initNodes_iff _).1 hEN) id
          ⟨by omega, by rw [nodes1_getElem!, hn]; rfl⟩
      have e2 := (AbstractHSViewChangeVote.initNodes_iff _).1 hVN id
          ⟨by omega, by rw [nodes2_getElem!, hn]; rfl⟩
      rw [nodes1_getElem!, hn] at e1
      rw [nodes2_getElem!, hn] at e2
      simp only [Option.map_some, Option.get!_some, Option.isNone_iff_eq_none]
          at e1 e2
      simp only [Bool.not_eq_true] at e2
      simp only [Bool.not_eq_true] at e1
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := e1
      obtain ⟨b1, b2, b3, b4, b5⟩ := e2
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5⟩
    obtain ⟨id0, hid0, hs0⟩ :=
        (AbstractHSViewChangeVote.existsHonest_iff _).1 hVex
    rw [← hl2] at hid0
    rw [nodes2_getElem!, Option.isSome_map] at hs0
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
      obtain ⟨-, a2, a3, a4, -⟩ := hnode id n hn
      simp [InterpretContextOkNodeAt, hn, a2, a3, a4]
    refine ⟨⟨fun h => by simp [hsend] at h, hview, fun h => by simp [hvdl] at h,
      fun _ => hVdl, ?_, hESup, hico, ⟨hEctx, by simpa using hEbr⟩,
      fun id _ hs => by
        obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
        obtain ⟨a1, a2, a3, a4, a5, -⟩ := hnode id n hn
        simp [hn, a1, a2, a3, a4, a5]⟩, ?_⟩
    · intro id ⟨hlt, hs⟩
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5⟩ :=
        hnode id n hn
      simp [hn, a2, a3, a6, a7, a8, a9, b2, b3, b4, b5, EntryProofBare,
        CvoteIsFlagNodeAt, AbstractHotStuffRound.CvoteIsFlagAt,
        AbstractHotStuffRound.PcvoteIsFlagAt, PvoteMatch]
    · refine ⟨?_, ?_⟩
      ·
        intro i p hp
        have hp' := (honestNode_iff_getElem!.1 hp)
        have hv1 := eb_pin_at aparams _ hEpin i p hp'
        have hv2 := vc_pin_at aparams _ hVpin i p hp'
        exact HotStuffViewAPI.PublicParameters.ext hv1.1 hv2.1 hv1.2
      simp only [AbstractHotStuffView.Init,
        ProofBuilder.semiInterpretStateExtra,
        interpretExtra,
        seqHonest_semiInterpretNodes]
      have hnot : ¬ AllCommitDelivered st.nodes := by
        intro h
        have := h id0 ⟨hid0, hs0⟩
        obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs0
        rw [hn] at this
        simp [(hnode id0 n hn).2.2.2.1] at this
      refine ⟨?_, hESup, hEsend, hVpc, hEps, hVps, ?_, hVdl, ?_, ?_, ?_, ?_⟩
      · rw [AbstractHotStuffView.initNodes_iff]
        intro id ⟨hlt, hs⟩
        rw [semiInterpretNodes_getElem!] at hs ⊢
        rw [Option.isSome_map] at hs
        obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5⟩ :=
          hnode id n hn
        simp [hn, interpretNodeHelper, AbstractHotStuffView.initNode, a1, a2,
            a3, a4, a5, a6, a7, a8, b1, b2, b3, b4, b5]
      · intro h
        rcases of_decide_eq_true h with h | h
        · exact hnot h
        · simp [AboutToCommit, hsend] at h
      · intro acodec epcertx vproof
        exact hVpriv (AbstractProtocol2Sum.codec2 acodec) epcertx vproof
      ·
        intro acodec priv e e' vproof ⟨he, _⟩
        exact (hVmono (AbstractProtocol2Sum.codec2 acodec) e e'
          priv.extra.second.priv vproof he ‹_›).symm
      ·
        intro acodec priv c v v' h
        obtain ⟨x1, x2, x3⟩ :=
          hEexcl (AbstractProtocol2Sum.codec1 acodec) priv.extra.first.priv c
        exfalso
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact x1 ⟨Option.isSome_iff_exists.mpr ⟨_, h1⟩,
            Option.isSome_iff_exists.mpr ⟨_, h2⟩⟩
        · exact x2 ⟨Option.isSome_iff_exists.mpr ⟨_, h1⟩,
            Option.isSome_iff_exists.mpr ⟨_, h2⟩⟩
        · exact x3 ⟨Option.isSome_iff_exists.mpr ⟨_, h1⟩,
            Option.isSome_iff_exists.mpr ⟨_, h2⟩⟩
      ·
        intro acodec priv e vproof c h
        exact hVans.1 (AbstractProtocol2Sum.codec2 acodec) _ e vproof c h
  · rintro ⟨hinv, htick⟩
    obtain ⟨-, -, -, -, hNI, -, -⟩ := hinv
    simp only [tickp, spec1, spec2, AbstractHotStuffRound.spec,
      AbstractHSViewChangeVote.spec, tickOk_and st, TickOk, ViewChangeTickOk,
        AbstractHotStuffRound.TickOkHelper] at htick
    obtain ⟨hEt, ⟨hVd, hVn⟩, hER⟩ := htick
    simp only [AbstractHotStuffView.TickOk,
        ProofBuilder.semiInterpretStateExtra, interpretExtra]
    refine ⟨hVd, fun hst id => (AbstractHotStuffView.nodeTickOk_iff _ _).2
        fun ⟨hlt, hs⟩ => ?_, hER⟩
    dsimp only at hlt hs ⊢
    rw [ProofBuilder.semiInterpretNodes_spec] at hlt
    rw [semiInterpretNodes_getElem!, Option.isSome_map] at hs
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
    have hVn' := hVn hst id ⟨hlt, hs⟩
    rw [hn] at hVn'
    rw [semiInterpretNodes_getElem!, hn]
    simp only [Option.map_some, Option.get!_some, interpretNodeHelper]
    refine ⟨hVn', ?_⟩
    rintro ⟨hcom, hvp, htime⟩
    rcases of_decide_eq_true hcom with hall | habout
    · intro id'
      rw [AbstractHotStuffView.nodeCommitted_iff]
      intro ⟨hlt', hs'⟩
      rw [ProofBuilder.semiInterpretNodes_spec] at hlt'
      rw [semiInterpretNodes_getElem!] at hs' ⊢
      rw [Option.isSome_map] at hs'
      have := hall id' ⟨hlt', hs'⟩
      obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.mp hs'
      rw [hn'] at this ⊢
      simpa [interpretNodeHelper] using this
    · exfalso
      obtain ⟨-, -, -, hdl, hbefore, -⟩ := habout
      have hb := hbefore id ⟨hlt, hs, hdl⟩
      simp only [hn, Option.get!_some] at hb
      have hvc : n.second.vproof.isSome = true := by
        simpa using hvp
      simp only [hvc, ↓reduceIte] at hb
      have ht := hEt hdl
      rw [htime] at hb
      exact absurd (lt_of_le_of_lt ht hb) (lt_irrefl _)

end HotStuffViewRestriction
