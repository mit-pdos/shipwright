import Lib4.OptionalBroadcast.Task
import Framework.HonestNodeProof
import Framework.Link.ParamsProof
import Framework.Link.AbstractProof
import Framework.Linkaux.OkFrom

open EnumeratedNetwork (Cryptosystem)
open Classical
open AbstractProtocol2OptionalBroadcast
  (nodes1_getElem! nodes1_length nodes2_getElem! nodes2_length
      nodes1_set nodes2_set)

namespace OptionalBroadcastRestriction

noncomputable def Traverses {M1 M2 P1 P2 Nonce : Type}
    (pcall : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2))
    (aparams : List (Option OptionalBroadcastImplementation.ImplParameters)) :
      Prop :=
  let spec1 := AbstractMultiview.spec (Private := P1) (Message := M1)
    (Nonce := Nonce)
  let spec2 := AbstractClient.spec (Private := P2) (Message := M2)
    (Nonce := Nonce)
  let cparams :=
    ProofBuilder.mapParams OptionalBroadcastImplementation.pp aparams

  ProofBuilder.TransparentSemiReducedConditions crypto codec
    (refinement pcall aparams crypto) OptionalBroadcastImplementation.context
      OptionalBroadcastImplementation.interface cparams aparams
    (AbstractProtocol2OptionalBroadcast.spec spec1 spec2) pcall
    AbstractOptionalBroadcast.spec (interpretPrivateCall pcall)
    (AbstractProtocol2Sum.contextStep spec1 spec2 AbstractMultiview.contextStep
      none)
    none

theorem global_facts {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (g : EnumeratedNetwork.GlobalTransition) (hb : args.tr.base = .global g) :
    (next args).nodes = args.st.nodes ∧ (next args).delay = args.st.delay ∧
    (next args).extra.second = args.st.extra.second ∧
    (next args).extra.first.params = args.st.extra.first.params ∧
    (next args).extra.first.send = args.st.extra.first.send ∧
    (next args).extra.first.committable = args.st.extra.first.committable ∧
    (next args).extra.first.pstable = args.st.extra.first.pstable ∧
    (args.st.stable = true → args.st.extra.first.committing = true →
      (next args).extra.first.committing = true) ∧
    (args.st.stable = true → (next args).stable = true) ∧
    ((next args).time = args.st.time ∨
      ((next args).time = args.st.time + 1 ∧ TickOk args.st)) := by
  unfold next
  simp only [hb]
  cases g with
  | noop => simp
  | stabilize =>
    simp only [false_and, ↓reduceIte]
    simp (config := { contextual := true })
  | tick =>
    by_cases hT : TickOk args.st
    · simp only [hT, not_true_eq_false, and_false, ↓reduceIte]
      simp (config := { contextual := true })
    · simp only [hT, not_false_eq_true, and_self, ↓reduceIte]
      simp (config := { contextual := true })

theorem sync_step {M1 M2 P1 P2 Nonce : Type} (args : NextArgs M1 M2 P1 P2 Nonce)
    (g : EnumeratedNetwork.GlobalTransition) (hb : args.tr.base = .global g)
    (hs : args.st.stable = true) (h : InterpretSync args.st) :
    InterpretSync (next args) := by
  obtain ⟨hn, hd, hc, -, -, -, -, -, -, ht⟩ := global_facts args g hb
  unfold InterpretSync at h ⊢
  rw [hn, hd, hc]
  rcases ht with ht | ⟨ht, hT⟩
  · rw [ht]; exact h
  · rw [ht]
    obtain ⟨-, hct, hnt⟩ := hT
    have hts : InterpretTickSync args.st :=
      ⟨hnt hs, h.2.1, fun ⟨hc1, hc2⟩ => hct ⟨hs, hc1, hc2⟩⟩
    have := (tick_sync_strength args.st hts).2
    exact this

theorem committing_step {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (g : EnumeratedNetwork.GlobalTransition) (hb : args.tr.base = .global g)
    (hs : args.st.stable = true) (h : InterpretCommitting args.st) :
    InterpretCommitting (next args) := by
  obtain ⟨hn, hd, hc, hp, hsd, hcm, hps, hcg, -, -⟩ := global_facts args g hb
  have hsy := sync_step args g hb hs
  obtain ⟨h0, h1⟩ := h
  have hrrp : remainingResponsePartition (next args).extra (next args).nodes =
      remainingResponsePartition args.st.extra args.st.nodes := by
    simp only [remainingResponsePartition, hn]
  have hsdl : SufficientlyDelayed (next args).extra (next args).nodes
      (next args).delay ↔
      SufficientlyDelayed args.st.extra args.st.nodes args.st.delay := by
    simp only [SufficientlyDelayed, SufficientlyDelayedNode, hn, hd, hc]
  unfold InterpretCommitting0 at h0
  unfold InterpretCommitting InterpretCommitting0
  rw [hrrp, hsdl]
  simp only [hn, hd, hc, hp, hsd, hcm, hps]
  dsimp only at h0 ⊢
  split_ifs at h0 ⊢ <;>
    first
    | (refine ⟨hcg hs h0, fun ⟨_, hk⟩ => h1 ⟨h0, hk⟩⟩)
    | (obtain ⟨a, b, c⟩ := h0
       exact ⟨⟨a, b, hcg hs c⟩, fun ⟨_, hk⟩ => h1 ⟨c, hk⟩⟩)
    | (obtain ⟨a, b, c, d, e⟩ := h0
       exact ⟨⟨a, b, hcg hs c, d, hsy e⟩, fun ⟨_, hk⟩ => h1 ⟨c, hk⟩⟩)
    | (obtain ⟨a, b, c, d, e, f, g', k⟩ := h0
       refine ⟨⟨a, b, c, d, e, f, g', hsy k⟩, fun ⟨_, hk⟩ => ?_⟩
       rw [Option.isNone_iff_eq_none] at e
       rw [e] at hk; simp at hk)
    | (obtain ⟨a, b, c, d, e, f, g', k, l⟩ := h0
       refine ⟨⟨a, b, c, d, e, f, g', k, hsy l⟩, fun ⟨_, hk⟩ => ?_⟩
       rw [Option.isNone_iff_eq_none] at f
       rw [f] at hk; simp at hk)

theorem global_extra_step {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (hI : Invar args.pcall0 args.crypto args.codec args.st)
    (g : EnumeratedNetwork.GlobalTransition) (hb : args.tr.base = .global g) :
    interpretExtra args.codec (next args) = AbstractOptionalBroadcast.nextBase
        ((interpretPrivateCall args.pcall0) args.codec) args.crypto args.codec
        (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
            interpretNode args.st)
        { base := args.tr.base,
          abs := interpretTransition args.pcall0 args.cparams args.crypto
            args.codec args.st args.tr args.qy } := by
  have hN : ∀ c', next { args with ctx0 := c' } = next args := by
    intro c'; simp only [next, hb]
  simp only [AbstractOptionalBroadcast.nextBase, hb, interpretTransition, hN]
  have hext : (ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode
      args.st).extra = interpretExtra args.codec args.st := rfl
  have hst : (ProofBuilder.semiInterpretStateExtra args.codec
      interpretExtra interpretNode args.st).stable = args.st.stable := rfl
  rw [hext, hst]
  have _ := hI
  have key : ∀ g', g = g' → g' ≠ .noop → interpretExtra args.codec (next args) =
        { params := (interpretExtra args.codec args.st).params,
          priv := interpretPrivate (next args),
          send := (interpretExtra args.codec args.st).send,
          recv := (interpretExtra args.codec args.st).recv,
          tsync := decide (InterpretTickSync (next args)),
          sync := args.st.stable && (interpretExtra args.codec args.st).sync ||
            decide (InterpretSync (next args)),
          committing :=
            args.st.stable && (interpretExtra args.codec args.st).committing ||
            decide (InterpretCommitting (next args)) } := by
    intro g' _ _
    obtain ⟨hn, hd, hc, hp, -, -, -, -, -, -⟩ := global_facts args g hb
    simp only [interpretExtra, hc, hp,
        AbstractOptionalBroadcast.ExtraState.mk.injEq, true_and]
    constructor
    · by_cases hs : args.st.stable = true
      · by_cases hy : InterpretSync args.st
        · simp [hs, hy, sync_step args g hb hs hy]
        · simp [hs, hy]
      · simp [hs]
    · by_cases hs : args.st.stable = true
      · by_cases hy : InterpretCommitting args.st
        · simp [hs, hy, committing_step args g hb hs hy]
        · simp [hs, hy]
      · simp [hs]
  cases g with
  | noop =>
    have : next args = args.st := by simp [next, hb]
    rw [this]
  | stabilize => exact key _ rfl (by simp)
  | tick => exact key _ rfl (by simp)
theorem seqHonest_nodes1 {N1 N2 : Type}
    (nodes : List (Option (JoinToExample.X2 N1 N2))) :
    AbstractMultiview.seqHonest
      (AbstractProtocol2OptionalBroadcast.nodes1 nodes) =
      AbstractClient.seqHonest nodes := by
  apply List.ext_getElem
  · simp [AbstractMultiview.seqHonest, EnumeratedNetwork.honestNodes,
        AbstractClient.seqHonest]
  · intro i h1 h2
    have hi : i < nodes.length := by
      simpa [AbstractClient.seqHonest, EnumeratedNetwork.honestNodes] using h2
    have := nodes1_getElem! nodes i
    rw [getElem!_pos _ i (by simpa using hi), getElem!_pos nodes i hi] at this
    simp only [AbstractMultiview.seqHonest, EnumeratedNetwork.honestNodes,
      AbstractClient.seqHonest, List.getElem_map]
    rw [this]; simp

theorem tickp_facts {P1 P2 : Type} (st : State P1 P2)
    (h : AbstractMultiview.TickOk
      (AbstractProtocol2OptionalBroadcast.state1 st) ∧
      AbstractClient.TickOk (AbstractProtocol2OptionalBroadcast.state2 st)) :
    (st.stable = true → NodesTickOk st.nodes st.time st.delay) ∧
    (st.stable = true ∧ st.extra.second.ctimer.isSome = true ∧
      st.extra.second.send.isSome = true →
      st.time ≤ st.extra.second.ctimer.get!.time + st.delay) ∧
    (st.extra.second.sdeadline.isSome = true →
        st.time < st.extra.second.sdeadline.get!) := by
  obtain ⟨h1, h2a, h2b⟩ := h
  refine ⟨fun hs id ⟨hi, his⟩ => ?_, h2b, h2a⟩
  have := (AbstractMultiview.nodeTickOk_iff _ _).1 (h1 hs id)
    ⟨by simpa [AbstractProtocol2OptionalBroadcast.state1] using hi, by
    simp only [AbstractProtocol2OptionalBroadcast.state1, nodes1_getElem!,
         Option.isSome_map]
    exact his⟩
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp his
  simp only [AbstractProtocol2OptionalBroadcast.state1, nodes1_getElem!, hn,
    Option.map_some, Option.get!_some] at this
  rw [hn, Option.get!_some]
  exact this

theorem qv_of_abs {M1 M2 P1 P2 Nonce : Type} (args : NextArgs M1 M2 P1 P2 Nonce)
    (h : ProofBuilder.QueryValidity args.crypto args.codec
      (AbstractProtocol2OptionalBroadcast.QueryOk
        ((AbstractMultiview.spec (Private := P1) (Message := M1)
            (Nonce := Nonce)).Qyp args.crypto
            (AbstractProtocol2OptionalBroadcast.codec1 args.codec)
            args.pcall0.first)
        ((AbstractClient.spec
            (PrivParams := ClientImplementation.PrivateParameters)
            (Private := P2) (Message := M2) (Nonce := Nonce)).Qyp args.crypto
            (AbstractProtocol2OptionalBroadcast.codec2 args.codec)
            args.pcall0.second))
      args.st args.tr.base args.qy) :
    QueryValidity args := by
  obtain ⟨ha, hb⟩ := h
  refine ⟨?_, ?_⟩
  · revert ha
    cases args.tr.base <;> exact id
  unfold QueryValidityHelper
  dsimp only
  split
  · next q dest c l hq hb' =>
    have := hb q hq
    rw [hb'] at this ⊢
    exact this
  · trivial

theorem param_refinement_maps
    (aparams : List (Option OptionalBroadcastImplementation.ImplParameters)) :
    let cparams :=
      ProofBuilder.mapParams OptionalBroadcastImplementation.pp aparams
    JoinNetwork2.computeParams0 cparams = aparams.map
        (Option.map fun p => (OptionalBroadcastImplementation.pp p).1) ∧
    JoinNetwork2.computeParams1 cparams = aparams.map
        (Option.map fun p => (OptionalBroadcastImplementation.pp p).2) := by
  refine ⟨?_, ?_⟩ <;>
  · apply List.ext_getElem
    · simp [JoinNetwork2.computeParams0, JoinNetwork2.computeParams1,
          ProofBuilder.mapParams]
    · intro i h1 h2
      simp only [JoinNetwork2.computeParams0, JoinNetwork2.computeParams1,
        ProofBuilder.mapParams, Dafny.Seq.gen, List.getElem_ofFn,
          List.getElem_map]
      have hi : i < aparams.length := by simpa using h2
      cases hx : aparams[i]'hi <;> simp [hx]

theorem traversal {M1 M2 P1 P2 Nonce : Type}
    (pcall0 : PrePrivateCall M1 M2 P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2))
    (aparams : List (Option OptionalBroadcastImplementation.ImplParameters)) :
    Traverses pcall0 crypto codec aparams := by
  refine ⟨?wf, ?rel, ?qcc, ?qep, ?cep, ?qvc, ?st, ?qy, ?tr, ?nd, ?tk, ?ctx⟩
  case wf => exact Orders.nat_spec
  case ctx =>
    intro st tr qy ⟨hI, hq, _⟩
    refine ⟨?_, trivial⟩
    let args : NextArgs M1 M2 P1 P2 Nonce := ⟨crypto,
      ProofBuilder.mapParams OptionalBroadcastImplementation.pp aparams, codec,
      (AbstractProtocol2OptionalBroadcast.spec
          (AbstractMultiview.spec (Private := P1) (Message := M1)
          (Nonce := Nonce)) (AbstractClient.spec
          (PrivParams := ClientImplementation.PrivateParameters) (Private := P2)
          (Message := M2) (Nonce := Nonce))).ctx0,
      pcall0, st, tr, qy⟩
    have hqv := qv_of_abs args hq
    simp only [ProofBuilder.ContextStepAt, AbstractMultiview.contextStep]
    unfold AbstractMultiview.ContextStep
    split
    next d c l1 hb1 =>
      intro ⟨node, hnode⟩
      have hb1' : (AbstractProtocol2OptionalBroadcast.transition1 args.codec
          args.ctx0 args.st
          { base := ProofBuilder.restrictTransition
              OptionalBroadcastImplementation.context args.crypto args.codec
              args.ctx0 args.qy args.tr.base, abs := args.tr.abs }).base =
          .local_ d c l1 := hb1
      have hdv : d < args.st.nodes.length ∧
          args.st.nodes[d]!.isSome = true := by
        obtain ⟨a, b, -⟩ := honestNode_iff_get!.1 hnode
        simp only [AbstractProtocol2OptionalBroadcast.state1, nodes1_length,
          nodes1_getElem!, Option.isSome_map] at a b
        exact ⟨a, b⟩
      obtain ⟨c', l, hb⟩ := (restricted_local args).1 _ _ _ hb1'
      obtain ⟨q, hq', -, -⟩ := queryValidity_local args hqv d c' l hb hdv
      rw [(restricted_halves args hqv d c' l hb hdv).1] at hb1'
      obtain ⟨l1', hl1, -⟩ :=
          base1_local args.crypto args.codec d c' l args.ctx0 q
      simp only [transition1, hb, hq', hl1, EnumeratedNetwork.Transition.local_.injEq]
          at hb1'
      obtain ⟨-, rfl, -⟩ := hb1'
      have hcs := contextStepOk args hI hqv (by rw [hb]; trivial)
        (by rw [hb]; exact hdv.1) (by rw [hb]; exact hdv.2)
      simp only [hq'] at hcs
      obtain ⟨-, hvc, hve⟩ := hcs
      exact ⟨(validContextNodes1_iff _ _).mp hvc, hve⟩
    · trivial
  case rel => exact ProofBuilder.relation_eq
  case qcc =>
    intro evt ctx qy qy' h
    obtain ⟨h1, h2⟩ := h
    have hu : AbstractMultiview.UnsealEquivalent
        (OptionalBroadcastImplementation.preprepareUnseal
            qy.second.checkReceivedMessage)
        (OptionalBroadcastImplementation.preprepareUnseal
            qy'.second.checkReceivedMessage) := by
      intro pf
      simp only [AbstractMultiview.UnsealEquivalentAt,
        OptionalBroadcastImplementation.preprepareUnseal, h2.2.2.1 pf]
    have e1 : OptionalBroadcastImplementation.preprepareInterrupt
        qy.second.nowSendableMessage =
        OptionalBroadcastImplementation.preprepareInterrupt
          qy'.second.nowSendableMessage := by
      funext u
      cases u
      simp only [OptionalBroadcastImplementation.preprepareInterrupt, h2.1]
    have e2 : OptionalBroadcastImplementation.preprepareUnseal
        qy.second.checkReceivedMessage =
        OptionalBroadcastImplementation.preprepareUnseal
          qy'.second.checkReceivedMessage :=
      funext fun pay => RuntimeLibrary.FutureOption.ext <| funext fun u => by cases u; exact hu pay
    have e4 : OptionalBroadcastImplementation.clientInterrupt evt qy ctx =
        OptionalBroadcastImplementation.clientInterrupt evt qy' ctx := by
      funext u
      cases u
      simp only [OptionalBroadcastImplementation.clientInterrupt, (h1 _ _ hu).1]
    have e5 : OptionalBroadcastImplementation.nowCommitViewImpl evt qy ctx =
        OptionalBroadcastImplementation.nowCommitViewImpl evt qy' ctx :=
      funext fun view => (h1 _ _ hu).2 view
    refine ⟨?_, ?_⟩
    · simp only [OptionalBroadcastImplementation.context,
        OptionalBroadcastImplementation.viewContext, e1, e2]
      exact rfl
    · simp only [OptionalBroadcastImplementation.context,
        OptionalBroadcastImplementation.clientContext, e4, e5]
      exact rfl
  case qep =>
    intro evt qy qy' h
    have e : qy.second.nowTerminate = qy'.second.nowTerminate :=
      RuntimeLibrary.FutureOption.ext <| funext fun u => by cases u; exact h.2.2.1
    show (⟨qy.second.nowTerminate⟩ : OptionalBroadcastAPI.Query) =
        ⟨qy'.second.nowTerminate⟩
    rw [e]
  case cep =>
    intro evt qy ctx ctx' h
    obtain ⟨-, h⟩ := h
    subst h
    exact ⟨rfl, rfl⟩
  case qvc => exact ProofBuilder.queryValidCompatible_eq _
  case nd =>
    intro st tr qy id h
    split <;> rfl
  case tk =>
    intro atask st tr qy ⟨hI, hq, _⟩
    let args : NextArgs M1 M2 P1 P2 Nonce := ⟨crypto,
      ProofBuilder.mapParams OptionalBroadcastImplementation.pp aparams, codec,
      (AbstractProtocol2OptionalBroadcast.spec
          (AbstractMultiview.spec (Private := P1) (Message := M1)
          (Nonce := Nonce)) (AbstractClient.spec
          (PrivParams := ClientImplementation.PrivateParameters) (Private := P2)
          (Message := M2) (Nonce := Nonce))).ctx0,
      pcall0, st, tr, qy⟩
    have hqv := qv_of_abs args hq
    have hsn := (simplify_next args hI hqv).2
    have := reachable_task args hI hqv
    cases atask
    have e : ProofBuilder.next (AbstractProtocol2OptionalBroadcast.spec
        (AbstractMultiview.spec (Private := P1) (Message := M1)
        (Nonce := Nonce)) (AbstractClient.spec (Private := P2) (Message := M2)
        (Nonce := Nonce))).Tickp
        ((AbstractProtocol2OptionalBroadcast.spec
            (AbstractMultiview.spec (Private := P1) (Message := M1)
            (Nonce := Nonce))
            (AbstractClient.spec (Private := P2) (Message := M2)
            (Nonce := Nonce))).extra' crypto codec pcall0)
        ((AbstractProtocol2OptionalBroadcast.spec
            (AbstractMultiview.spec (Private := P1) (Message := M1)
            (Nonce := Nonce))
            (AbstractClient.spec (Private := P2) (Message := M2)
            (Nonce := Nonce))).node' crypto codec pcall0) st
        { base := ProofBuilder.restrictTransition
            OptionalBroadcastImplementation.context
            crypto codec
              (AbstractProtocol2OptionalBroadcast.spec
                (AbstractMultiview.spec (Private := P1) (Message := M1)
                (Nonce := Nonce)) (AbstractClient.spec
                (PrivParams := ClientImplementation.PrivateParameters)
                (Private := P2) (Message := M2) (Nonce := Nonce))).ctx0 qy
              tr.base,
          abs := tr.abs } = OptionalBroadcastRestriction.next args := hsn
    show _ ∨ _
    rw [e]
    exact this
  case qy =>
    intro st id evt qy ⟨hI, hq⟩
    simp only [AbstractOptionalBroadcast.spec,
        AbstractOptionalBroadcast.QueryValid]
    rw [ifHonest_eq_dite]
    split
    swap
    · trivial
    next hid =>
    have hid' : id < st.nodes.length ∧ st.nodes[id]!.isSome = true := by
      have := hid
      simp only [refinement, ProofBuilder.semiInterpretStateExtra,
        si_nodes_length, si_nodes_isSome] at this
      exact this
    have hP : proxy2 (applyCodec pcall0 codec) crypto st =
        AbstractClient.proxy (applyCodec pcall0 codec).second crypto
          (AbstractProtocol2OptionalBroadcast.state2 st) := by
      obtain ⟨-, hs2⟩ :=
        simplify_next_summarize st.time st.delay st.extra.first st.nodes
        (OptionalBroadcastImplementation.preprepareUnseal
            qy.second.checkReceivedMessage)
      simp only [proxy2, AbstractClient.proxy_old,
        AbstractProtocol2OptionalBroadcast.state2,
        nodes2_length, nodes2_getElem!, Option.isSome_map, hs2]
    have hiff := terminateOk_iff pcall0 crypto codec st hI id hid' evt
    simp only at hiff
    rw [hP] at hiff
    have hq2 := hq.2
    simp only [AbstractClient.spec, AbstractClient.queryValid_old] at hq2
    have hid2 :
        id < (AbstractProtocol2OptionalBroadcast.state2 st).nodes.length ∧
        (AbstractProtocol2OptionalBroadcast.state2 st).nodes[id]!.isSome =
          true := by
      simp only [AbstractProtocol2OptionalBroadcast.state2, nodes2_length,
        nodes2_getElem!, Option.isSome_map]
      exact hid'
    simp only [hid2, and_self, ↓reduceIte] at hq2
    obtain ⟨-, ⟨t1, t2⟩, -, -⟩ := hq2
    simp only [AbstractOptionalBroadcast.QueryValidHelper,
      AbstractOptionalBroadcast.NowTerminateOk,
      OptionalBroadcastImplementation.interface]
    refine ⟨t1.trans hiff.symm, fun hs => ?_⟩
    have t2' := t2 hs
    have hab := hiff.2 (t1.1 hs)
    cases evt with
    | message msg sigs =>
      rw [t2']
      obtain ⟨-, -, hrs, -⟩ := hab
      simp only at hrs ⊢
      have hrecv : (interpretPrivateCall pcall0 codec).recv
          (AbstractOptionalBroadcast.proxy
            (interpretPrivateCall pcall0 codec) crypto
            (ProofBuilder.semiInterpretStateExtra codec
              interpretExtra interpretNode st)).extra.priv id msg sigs =
          interpretReceive codec (applyCodec pcall0 codec) (interpretPrivate st)
            id msg sigs := rfl
      rw [hrecv] at hrs
      show _ = interpretReceive codec (applyCodec pcall0 codec)
          (interpretPrivate st) id msg sigs
      simp only [interpretReceive] at hrs ⊢
      split_ifs at hrs ⊢
      · rfl
      · simp at hrs
      · simp at hrs
    | _ => exact t2'
  case st =>
    intro st
    refine ⟨fun hinit => ?_, fun ⟨_, htk⟩ => ?_⟩
    swap
    · obtain ⟨t1, t2, -⟩ := tickp_facts st htk
      intro ⟨hs, hsend⟩
      have hsend' : st.extra.second.send.isSome = true := hsend
      have hts : InterpretTickSync st :=
          ⟨t1 hs, hsend', fun ⟨hc, hc2⟩ => t2 ⟨hs, hc, hc2⟩⟩
      exact ⟨by simpa [refinement, ProofBuilder.semiInterpretStateExtra,
                 interpretExtra]
          using hts,
        by simpa [refinement, ProofBuilder.semiInterpretStateExtra,
            interpretExtra] using
          (tick_sync_strength st hts).1⟩
    obtain ⟨hpat, -, ⟨-, i1, i1h, i1s, i1c, -, i1p, -⟩,
      ⟨hpin2, i2, i2s, i2r, i2d, i2t, i2tv⟩⟩ := hinit
    simp only [AbstractProtocol2OptionalBroadcast.state1] at i1h i1s i1c i1p
    simp only [AbstractProtocol2OptionalBroadcast.state2, honestNode_iff_guard]
        at i2s i2r i2d i2t i2tv
    replace i2 := (AbstractClient.initNodes_iff _).1 i2
    replace i1 := (AbstractMultiview.initNodes_iff _).1 i1
    simp only [Option.isNone_iff_eq_none] at i1s i1c i2s i2r i2d
    have hn1 : ∀ id, id < st.nodes.length → st.nodes[id]!.isSome = true →
        st.nodes[id]!.get!.first = AbstractMultiview.initNode := by
      intro id hi hs
      have := i1 id
          ⟨by simpa [AbstractProtocol2OptionalBroadcast.state1] using hi, by
        simp only [AbstractProtocol2OptionalBroadcast.state1, nodes1_getElem!,
                         Option.isSome_map]
        exact hs⟩
      simp only [AbstractProtocol2OptionalBroadcast.state1, nodes1_getElem!]
          at this
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
      rw [hn] at this ⊢
      simpa using this
    have hn2 : ∀ id, id < st.nodes.length → st.nodes[id]!.isSome = true →
        st.nodes[id]!.get!.second.recvreq = none ∧
          st.nodes[id]!.get!.second.sendresp = none := by
      intro id hi hs
      have := i2 id
          ⟨by simpa [AbstractProtocol2OptionalBroadcast.state2] using hi, by
        simp only [AbstractProtocol2OptionalBroadcast.state2, nodes2_getElem!,
                         Option.isSome_map]
        exact hs⟩
      simp only [AbstractProtocol2OptionalBroadcast.state2, nodes2_getElem!]
          at this
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
      rw [hn] at this ⊢
      simpa using this
    refine
        ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [← seqHonest_nodes1]
      exact i1h
    · intro h; simp [i2s] at h
    · intro ⟨h, _⟩; simp [i1s] at h
    · intro h; simp [i1c] at h
    · intro ⟨h, _⟩; simp [i1c] at h
    · intro ⟨⟨hl, hls⟩, hr⟩
      rw [(hn2 _ hl hls).1] at hr; simp at hr
    · intro _; exact i1p
    · simp only [nodes2_length, nodes2_getElem!, Option.isSome_map] at i2t
      exact i2t
    · intro h; simp [i2d] at h
    · intro ⟨h, _⟩; simp [i1s] at h
    · intro ⟨h, _⟩; simp [i1s] at h
    · intro h; simp [i2r] at h
    · intro ⟨_, hc⟩; rw [i2tv hc]; exact Nat.zero_le _
    · intro ⟨h, _⟩; simp [i2s] at h
    · intro id ⟨hi, hs⟩
      have a := hn1 id hi hs
      have b := hn2 id hi hs
      dsimp only
      simp only [b.1, b.2, a, AbstractMultiview.initNode, Option.isSome_none,
        Option.isNone_none,
        Bool.false_eq_true, false_implies, false_and, and_self, Nat.zero_le,
        implies_true]
    ·
      change ProofBuilder.Params.PublicAt
        (fun p : ClientImplementation.ImplParameters => p.toPublicParameters)
        st.extra.second.params
        (JoinNetwork2.computeParams1
          (ProofBuilder.mapParams OptionalBroadcastImplementation.pp
          aparams)) at hpin2
      rw [(param_refinement_maps aparams).2] at hpin2
      intro i p hp
      have e' := congrArg (·.client) (hpin2 i _ (honestNode_map.2 ⟨p, hp, rfl⟩))
      simp only [OptionalBroadcastImplementation.pp] at e'
      show _ = ({ client := st.extra.second.params.client } :
          OptionalBroadcastAPI.PublicParameters)
      rw [← e']
    · show st.extra.second.send.isNone = true ∧
          ¬ st.extra.second.recv.isSome = true
      exact ⟨by simp [i2s], by simp [i2r]⟩
  case tr =>
    intro st tr qy ⟨hI, hq, _⟩
    let args : NextArgs M1 M2 P1 P2 Nonce := ⟨crypto,
      ProofBuilder.mapParams OptionalBroadcastImplementation.pp aparams, codec,
      (AbstractProtocol2OptionalBroadcast.spec
          (AbstractMultiview.spec (Private := P1) (Message := M1)
          (Nonce := Nonce)) (AbstractClient.spec
          (PrivParams := ClientImplementation.PrivateParameters) (Private := P2)
          (Message := M2) (Nonce := Nonce))).ctx0,
      pcall0, st, tr, qy⟩
    have hqv := qv_of_abs args hq
    have hsn := (simplify_next args hI hqv).2
    have hI' := reachable_invar_next args hI hqv
    have e : ProofBuilder.next (AbstractProtocol2OptionalBroadcast.spec
        (AbstractMultiview.spec (Private := P1) (Message := M1)
        (Nonce := Nonce)) (AbstractClient.spec (Private := P2) (Message := M2)
        (Nonce := Nonce))).Tickp
        ((AbstractProtocol2OptionalBroadcast.spec
            (AbstractMultiview.spec (Private := P1) (Message := M1)
            (Nonce := Nonce))
            (AbstractClient.spec (Private := P2) (Message := M2)
            (Nonce := Nonce))).extra' crypto codec pcall0)
        ((AbstractProtocol2OptionalBroadcast.spec
            (AbstractMultiview.spec (Private := P1) (Message := M1)
            (Nonce := Nonce))
            (AbstractClient.spec (Private := P2) (Message := M2)
            (Nonce := Nonce))).node' crypto codec pcall0) st
        { base := ProofBuilder.restrictTransition
            OptionalBroadcastImplementation.context
            crypto codec
              (AbstractProtocol2OptionalBroadcast.spec
                (AbstractMultiview.spec (Private := P1) (Message := M1)
                (Nonce := Nonce)) (AbstractClient.spec
                (PrivParams := ClientImplementation.PrivateParameters)
                (Private := P2) (Message := M2) (Nonce := Nonce))).ctx0 qy
              tr.base,
          abs := tr.abs } = OptionalBroadcastRestriction.next args := hsn
    show _ ∧ _
    rw [e]
    refine ⟨hI', ?_⟩
    show interpretExtra args.codec (OptionalBroadcastRestriction.next args) =
      AbstractOptionalBroadcast.nextBase
        ((interpretPrivateCall args.pcall0) args.codec) args.crypto args.codec
        (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
            interpretNode args.st)
        { base := args.tr.base,
          abs := interpretTransition args.pcall0 args.cparams args.crypto
            args.codec args.st args.tr args.qy }
    rcases hb : args.tr.base with g | ⟨d, c, l⟩
    · rw [← hb]; exact global_extra_step args hI g hb
    have hm := reachable_node_nextExtra args hI hqv hI' (by rw [hb]; trivial)
    simp only at hm
    rw [hb] at hm
    simp only at hm
    by_cases hv :
        d < (ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
        interpretNode args.st).nodes.length ∧
          (ProofBuilder.semiInterpretStateExtra args.codec
        interpretExtra interpretNode args.st).nodes[d]!.isSome = true
    · rw [hm hv]
      simp only [AbstractOptionalBroadcast.nextBase, ifHonest_eq_dite,
          dite_eq_left hv]
      have hset : (ProofBuilder.semiInterpretStateExtra args.codec
          interpretExtra interpretNode args.st).nodes.set d
            (some ((ProofBuilder.semiInterpretStateExtra args.codec
          interpretExtra interpretNode args.st).nodes[d]!.get hv.2)) =
          (ProofBuilder.semiInterpretStateExtra args.codec
            interpretExtra interpretNode args.st).nodes := by
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hv.2
        rw [Option.get_of_eq_some hv.2 hx]
        rw [getElem!_pos _ d hv.1] at hx
        rw [← hx]
        exact List.set_getElem_self hv.1
      rw [hset]
    · simp only [AbstractOptionalBroadcast.nextBase, ifHonest_eq_dite,
          dite_eq_right hv]
      have hv' :
          ¬ (d < args.st.nodes.length ∧ args.st.nodes[d]!.isSome = true) := by
        simp only [ProofBuilder.semiInterpretStateExtra, si_nodes_length,
            si_nodes_isSome] at hv
        exact hv
      obtain ⟨e1, e2⟩ := nextNodes_skip args (by
        intro d' c' l' q' hb' _
        rw [hb] at hb'
        cases hb'
        exact hv')
      rw [next_local args d c l hb, e1, e2]
      rfl

noncomputable def proof {M1 M2 P1 P2 Nonce : Type} : ProofBuilder.Edge Nonce Nat
          (sig (PrePrivateCall M1 M2 P1 P2) P1 P2 (JoinToExample.U2 M1 M2))
          (AbstractOptionalBroadcast.sig
          (PrivParams := OptionalBroadcastImplementation.PrivateParameters)
          (Codec.Bytes (JoinToExample.U2 M1 M2) →
          AbstractOptionalBroadcast.PrivateCall (Private P1 P2))
          (Private P1 P2) (JoinToExample.U2 M1 M2)) :=
  let spec1 := AbstractMultiview.spec (Private := P1) (Message := M1)
    (Nonce := Nonce)
  let spec2 := AbstractClient.spec (Private := P2) (Message := M2)
    (Nonce := Nonce)

  { ref := refinement,
    cspec :=
      { ParamsOk := ProofBuilder.TreeFrom2ParamsOk
          (ProofBuilder.Params.Agree MultiviewAPI.Parameters.toPublicParameters)
          (ProofBuilder.Params.Agree
              (fun p : ClientImplementation.ImplParameters =>
              p.toPublicParameters)),
        vx := AbstractProtocol2OptionalBroadcast.spec spec1 spec2 },
    aspec := AbstractOptionalBroadcast.proofSpec,
    apcall := interpretPrivateCall (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2),
    prog := OptionalBroadcastImplementation.edge,
    ImplParamsOk := fun _ => OptionalBroadcastImplementation.implParamsOk,
    cContextStep := AbstractProtocol2Sum.contextStep spec1 spec2
      AbstractMultiview.contextStep none }

theorem param_refinement {M1 M2 P1 P2 Nonce : Type} {dir : Runtime.Directory}
    (aparams : List (Option OptionalBroadcastImplementation.ImplParameters))
    (h : (proof (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).aspec.ParamsOk aparams)
    (himp : (proof (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).ImplParamsOk dir aparams) :
    (proof (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).cspec.ParamsOk (ProofBuilder.mapParams
        (proof (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).prog.pp aparams) := by
  obtain ⟨e0, e1⟩ := param_refinement_maps aparams
  obtain ⟨-, b, -, hinit⟩ :=
    ProofBuilder.Params.exists_paramInit himp.2.1 h himp.2.2
  simp only [proof, ProofBuilder.TreeFrom2ParamsOk,
      OptionalBroadcastImplementation.edge]
  rw [e0, e1]
  refine ⟨?_, ?_⟩
  · refine ⟨(OptionalBroadcastImplementation.pp b).1.toPublicParameters,
        fun k q hq => ?_⟩
    obtain ⟨a, ha, rfl⟩ := honestNode_map.1 hq
    obtain ⟨hpub, hpriv⟩ := hinit k a ha
    exact MultiviewAPI.PublicParameters.ext
      (congrArg OptionalBroadcastImplementation.PrivateParameters.leader hpriv)
      (congrArg OptionalBroadcastImplementation.PrivateParameters.vduration
          hpriv)
  · refine ⟨(OptionalBroadcastImplementation.pp b).2.toPublicParameters,
        fun k q hq => ?_⟩
    obtain ⟨a, ha, rfl⟩ := honestNode_map.1 hq
    obtain ⟨hpub, hpriv⟩ := hinit k a ha
    exact ClientAPI.PublicParameters.ext
      (congrArg OptionalBroadcastAPI.PublicParameters.client hpub)
      (congrArg OptionalBroadcastImplementation.PrivateParameters.cduration
          hpriv)

theorem proof_ok {M1 M2 P1 P2 Nonce : Type} [DecidableEq (Message M1 M2)] :
    ProofBuilder.EdgeOk
      (proof (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2) (Nonce := Nonce)) := by
  intro pcall crypto addr codec params himp
  exact ⟨fun h => param_refinement params h himp,
      traversal pcall crypto codec params⟩

theorem proof_from {M1 M2 P1 P2 Nonce : Type} [DecidableEq (Message M1 M2)] :
    ProofBuilderImplementation.EdgeFrom
      (fun dir p => OptionalBroadcastImplementation.implParamsOk p ∧
        ProofBuilder.Params.HonestQuorum p ∧
        ProofBuilder.Params.DirectoryAt OptionalBroadcastAPI.Parameters.dir dir
          p ∧ OptionalBroadcastImplementation.NamedNodes p)
      (fun dir => ProofBuilder.TreeFrom2ParamsOk (ProofBuilder.Params.UI dir)
        (fun p => ProofBuilder.Params.UI dir p ∧ ProofBuilder.Params.Agree
            ClientAPI.Parameters.priv p ∧ ClientImplementation.NamedNodes p))
      (proof (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2) (Nonce := Nonce)) :=
  ⟨proof_ok, fun _ _ h => h.1,
      fun _ _ h => OptionalBroadcastImplementation.pp_implParamsOk
        h.1 h.2.1 h.2.2.1 h.2.2.2⟩

end OptionalBroadcastRestriction
