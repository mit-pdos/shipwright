import Lib4.LogView.Invar

open Runtime (NodeID Time Signature)
open ProtocolDefinitions (ViewValue)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace LogViewRestriction

theorem nextExtra_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h : match args.tr.base with | .local_ _ _ _ => True | .global _ => False) :
    let vx := cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)
    let rtr := restrictedTransition args
    (next args).extra =
      { first := AbstractEphemeralLog.nextBase
             (args.pcall0.first (SumCodec2View.codec1 args.codec)) args.crypto
             (SumCodec2View.codec1 args.codec)
               (AbstractProtocol2ViewChange.state1 args.st)
             (AbstractProtocol2ViewChange.transition1 args.codec
                 vx.ctx0 args.st rtr),
        second := AbstractViewChangeVote.nextBase (args.pcall0.second
              (AbstractProtocol2ViewChange.codec2 args.codec)) args.crypto
              (AbstractProtocol2ViewChange.codec2 args.codec)
                (AbstractProtocol2ViewChange.state2 args.st)
              (AbstractProtocol2ViewChange.transition2 args.codec vx.ctx0
                  args.st rtr) } ∧
    (next args).nodes =
      ProofBuilder.nextNodes (vx.node' args.crypto args.codec args.pcall0)
      args.st rtr ∧
    (next args).stable = args.st.stable ∧ (next args).time = args.st.time ∧
    (next args).delay = args.st.delay := by
  obtain ⟨crypto, cparams, codec, pcall0, st, ⟨base, abs⟩, qy⟩ := args
  cases base with
  | global g => exact absurd h (by simp)
  | local_ dest ctx l =>
    simp only [next, ProofBuilder.next, restrictedTransition,
               ProofBuilder.restrictTransition]
    refine ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem honestQuery {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : QueryValidity args) (dest : Nat) (ctx : LogViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true) :
    ∃ q, args.qy = some q ∧
      (let vx := cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
          (Nonce := Nonce)
       (vx.Qyp args.crypto args.codec args.pcall0) args.st dest
         (EnumeratedNetwork.transitionEvent args.crypto args.tr.base) q) ∧
      restrictedTransition args =
        { base := .local_ dest (LogViewImplementation.context args.codec
            (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q ctx) l,
          abs := args.tr.abs } := by
  have hq := h1.1
  simp only [hb] at hq
  obtain ⟨q, hq'⟩ := Option.isSome_iff_exists.mp (hq.mp hv)
  refine ⟨q, hq', ?_, ?_⟩
  · have := h1.2 q hq'
    simp only [hb] at this ⊢
    exact this
  · simp [restrictedTransition, ProofBuilder.restrictTransition, hb, hq']

theorem transition1_honest {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (dest : Nat) (ctx : LogViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (q : Query)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (hr : restrictedTransition args =
        { base := .local_ dest (LogViewImplementation.context args.codec
            (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q ctx) l,
          abs := args.tr.abs }) :
    let vx := cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)
    AbstractProtocol2ViewChange.transition1 args.codec vx.ctx0 args.st
      (restrictedTransition args) =
      { base := AbstractProtocol2ViewChange.lockstep1 args.codec (.local_ dest
          (LogViewImplementation.context args.codec
            (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q ctx)
              l),
        abs := args.tr.abs.first } ∧
    AbstractProtocol2ViewChange.transition2 args.codec vx.ctx0 args.st
      (restrictedTransition args) =
      { base := AbstractProtocol2ViewChange.lockstep2 args.codec (.local_ dest
          (LogViewImplementation.context args.codec
            (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q ctx)
              l),
        abs := args.tr.abs.second } := by
  simp only [hr, AbstractProtocol2ViewChange.transition1,
    AbstractProtocol2ViewChange.transition2,
    AbstractProtocol2ViewChange.wrapTransition, hv, and_self, ↓reduceIte]

theorem state1_honest {P1 P2 : Type} (st : State P1 P2) (dest : Nat)
    (hv : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) :
    dest < (AbstractProtocol2ViewChange.state1 st).nodes.length ∧
      (AbstractProtocol2ViewChange.state1 st).nodes[dest]!.isSome = true := by
  have := AbstractProtocol2ViewChange.nodes1_spec st.nodes
  simp only [AbstractProtocol2ViewChange.state1, nodes1_getElem!,
      Option.isSome_map, ← this]
  exact hv

theorem lockstep1_local {NN M1 M2 C1 C2 : Type}
    (codec : Codec.Bytes (JoinToView.U2 M1 M2))
    (dest : Nat) (c : JoinToView.X2 C1 C2) (l : EnumeratedNetwork.LocalTransition NN) :
    ∃ l', AbstractProtocol2ViewChange.lockstep1 codec (.local_ dest c l) =
      .local_ dest c.first l' := by
  cases l with
  | interrupt => exact ⟨_, rfl⟩
  | timeout t => exact ⟨_, rfl⟩
  | message cr src msg ps =>
    dsimp only [AbstractProtocol2ViewChange.lockstep1]
    split <;> exact ⟨_, rfl⟩

theorem lockstep2_local {NN M1 M2 C1 C2 : Type}
    (codec : Codec.Bytes (JoinToView.U2 M1 M2))
    (dest : Nat) (c : JoinToView.X2 C1 C2) (l : EnumeratedNetwork.LocalTransition NN) :
    ∃ l', AbstractProtocol2ViewChange.lockstep2 codec (.local_ dest c l) =
      .local_ dest c.second l' := by
  cases l with
  | interrupt => exact ⟨_, rfl⟩
  | timeout t => exact ⟨_, rfl⟩
  | message cr src msg ps =>
    dsimp only [AbstractProtocol2ViewChange.lockstep2]
    split <;> exact ⟨_, rfl⟩

theorem restrictedTransition_base {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (dest : Nat) (ctx : LogViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l) :
    ∃ c, (restrictedTransition args).base = .local_ dest c l := by
  simp only [restrictedTransition, ProofBuilder.restrictTransition, hb]
  exact ⟨_, rfl⟩

theorem wrapTransition_local {Nonce C S N : Type} (ctx0 : C)
    (st : ProofBuilder.AbstractState S N)
    (dest : Nat) (c : C) (l : EnumeratedNetwork.LocalTransition Nonce) :
    ∃ c', AbstractProtocol2ViewChange.wrapTransition ctx0 st
      (.local_ dest c l) = .local_ dest c' l := by
  simp only [AbstractProtocol2ViewChange.wrapTransition]
  split <;> exact ⟨_, rfl⟩

theorem transition1_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (dest : Nat) (ctx : LogViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l) :
    let vx := cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
     (Nonce := Nonce)
    ∃ c l', (AbstractProtocol2ViewChange.transition1 args.codec vx.ctx0 args.st
      (restrictedTransition args)).base = .local_ dest c l' := by
  obtain ⟨c, e⟩ := restrictedTransition_base args dest ctx l hb
  obtain ⟨c', e'⟩ := wrapTransition_local
    (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2) (Nonce := Nonce)).ctx0
      args.st dest c l
  obtain ⟨l', e''⟩ := lockstep1_local args.codec dest c' l
  exact ⟨c'.first,
      l', by simp only [AbstractProtocol2ViewChange.transition1, e, e', e'']⟩

theorem transition2_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (dest : Nat) (ctx : LogViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l) :
    let vx := cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
     (Nonce := Nonce)
    ∃ c l', (AbstractProtocol2ViewChange.transition2 args.codec vx.ctx0 args.st
      (restrictedTransition args)).base = .local_ dest c l' := by
  obtain ⟨c, e⟩ := restrictedTransition_base args dest ctx l hb
  obtain ⟨c', e'⟩ := wrapTransition_local
    (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2) (Nonce := Nonce)).ctx0
      args.st dest c l
  obtain ⟨l', e''⟩ := lockstep2_local args.codec dest c' l
  exact ⟨c'.second,
      l', by simp only [AbstractProtocol2ViewChange.transition2, e, e', e'']⟩

theorem next_eb_honest {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (dest : Nat) (ctx : LogViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true) :
    let vx := cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
     (Nonce := Nonce)
    (next args).extra.first = AbstractEphemeralLog.nextExtra
      (args.pcall0.first (SumCodec2View.codec1 args.codec)) args.crypto
      (SumCodec2View.codec1 args.codec)
        (AbstractProtocol2ViewChange.state1 args.st)
      (AbstractProtocol2ViewChange.transition1 args.codec vx.ctx0 args.st
          (restrictedTransition args)) := by
  have hl :
      match args.tr.base with | .local_ _ _ _ =>
                                 True | .global _ => False := by simp [hb]
  rw [(nextExtra_local args hl).1]
  obtain ⟨c, l', e⟩ := transition1_local args dest ctx l hb
  have h1 := state1_honest args.st dest hv
  simp only [AbstractEphemeralLog.nextBase_old, e, h1]
  rfl

theorem abstractStateOf_nodes_length {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) :
    (abstractStateOf args).nodes.length = args.st.nodes.length :=
  ProofBuilder.semiInterpretNodes_spec _ _ _

theorem abstractStateOf_node {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (i : Nat) :
    (abstractStateOf args).nodes[i]! =
      Option.map interpretNodeHelper args.st.nodes[i]! :=
  semiInterpretNodes_getElem! _ _ _

theorem state1_nodes_length {P1 P2 : Type} (st : State P1 P2) :
    (AbstractProtocol2ViewChange.state1 st).nodes.length = st.nodes.length :=
  (AbstractProtocol2ViewChange.nodes1_spec st.nodes).symm

theorem state2_nodes_length {P1 P2 : Type} (st : State P1 P2) :
    (AbstractProtocol2ViewChange.state2 st).nodes.length = st.nodes.length :=
  (AbstractProtocol2ViewChange.nodes2_spec st.nodes).symm

theorem state1_node {P1 P2 : Type} (st : State P1 P2) (i : Nat) :
    (AbstractProtocol2ViewChange.state1 st).nodes[i]! =
      Option.map (fun n => n.first) st.nodes[i]! :=
  nodes1_getElem! _ _

theorem state2_node {P1 P2 : Type} (st : State P1 P2) (i : Nat) :
    (AbstractProtocol2ViewChange.state2 st).nodes[i]! =
      Option.map (fun n => n.second) st.nodes[i]! :=
  nodes2_getElem! _ _

theorem leader_agree {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (h : ParamsViewsAgree args.st) :
    AbstractLogView.leader (abstractStateOf args).extra.params
      (abstractStateOf args).nodes.length = AbstractEphemeralLog.leader
        (AbstractProtocol2ViewChange.state1 args.st).extra.params
        (AbstractProtocol2ViewChange.state1 args.st).nodes.length := by
  simp only [AbstractLogView.leader, AbstractEphemeralLog.leader,
    abstractStateOf_nodes_length, state1_nodes_length]
  simp only [abstractStateOf, ProofBuilder.semiInterpretStateExtra,
    interpretExtra, AbstractProtocol2ViewChange.state1]
  rw [h]

theorem leaderOk_agree {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (h : ParamsViewsAgree args.st) :
    AbstractLogView.LeaderOk (abstractStateOf args) ↔
      AbstractEphemeralLog.LeaderOk
        (AbstractProtocol2ViewChange.state1 args.st) := by
  have hL := leader_agree args h
  rw [abstractStateOf_nodes_length, state1_nodes_length] at hL
  simp only [AbstractLogView.leaderOk_iff, AbstractEphemeralLog.leaderOk_iff,
    abstractStateOf_nodes_length, state1_nodes_length,
      abstractStateOf_node, state1_node,
    Option.isSome_map, hL]

theorem query_timed_out {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : Nat) (q : Query)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (hq : ((cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)).Qyp args.crypto args.codec args.pcall0) args.st
      dest (EnumeratedNetwork.transitionEvent args.crypto args.tr.base) q) :
    q.second.checkTimedOut () =
      args.st.nodes[dest]!.get!.second.send.isSome := by
  have h2 := hq.2
  simp only [AbstractViewChangeVote.spec, AbstractViewChangeVote.QueryValid,
    AbstractViewChangeVote.QueryValidHelper] at h2
  have hv2 : dest < (AbstractProtocol2ViewChange.state2 args.st).nodes.length ∧
      (AbstractProtocol2ViewChange.state2 args.st).nodes[dest]!.isSome =
        true := by
    rw [state2_nodes_length, state2_node, Option.isSome_map]; exact hv
  have := ((forall_honestNode_iff_get! _ _ _).1 h2.2.1 hv2).2.2.2.1
  rw [this, state2_node]
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hv.2
  simp [hn]

theorem send_guards_agree_aux {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : ParamsViewsAgree args.st) (h2 : QueryValidity args)
    (dest : Nat) (ctx : LogViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true) :
    (AbstractLogView.HonestSendTransitionOk (abstractStateOf args)
      (abstractTransitionOf args) ↔ AbstractEphemeralLog.HonestSendTransitionOk
        (AbstractProtocol2ViewChange.state1 args.st)
        (AbstractProtocol2ViewChange.transition1 args.codec
          (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
              (Nonce := Nonce)).ctx0 args.st
          (restrictedTransition args))) := by
  obtain ⟨q, hq, hqv, hr⟩ := honestQuery args h2 dest ctx l hb hv
  have ht1 := (transition1_honest args dest ctx l q hv hr).1
  have hL := leader_agree args h1
  have hLO := leaderOk_agree args h1
  rw [abstractStateOf_nodes_length, state1_nodes_length] at hL
  rw [ht1]
  have hab : (abstractTransitionOf args).base = .local_ dest ctx l := hb
  have hsend : (abstractStateOf args).extra.send =
    (AbstractProtocol2ViewChange.state1 args.st).extra.send := rfl
  have hentry : (abstractStateOf args).extra.params.entry =
    (AbstractProtocol2ViewChange.state1 args.st).extra.params.entry := rfl
  simp only [AbstractLogView.honestSendTransitionOk_old,
    AbstractEphemeralLog.honestSendTransitionOk_old, hab,
    abstractStateOf_nodes_length, state1_nodes_length,
      abstractStateOf_node, state1_node,
    Option.isSome_map, hL, hLO, hsend, hentry]
  cases l with
  | interrupt =>
    simp only [AbstractProtocol2ViewChange.lockstep1,
      LogViewImplementation.context,
      LogViewImplementation.ephemeralLogInterrupt, EnumeratedNetwork.transitionEvent]
    cases ctx.interrupt () <;> simp
  | timeout t => simp [AbstractProtocol2ViewChange.lockstep1]
  | message cr src msg ps =>
    simp only [AbstractProtocol2ViewChange.lockstep1]
    rcases hd : args.codec.dec msg with _ | (x | x) <;>
      simp [LogViewImplementation.context,
                                             LogViewImplementation.ephemeralLogInterrupt,
        EnumeratedNetwork.transitionEvent] <;> split <;> rename_i heq <;>
      (try (split_ifs at heq <;> simp at heq)) <;> simp

theorem transition1_global {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (g : EnumeratedNetwork.GlobalTransition) (hb : args.tr.base = .global g) :
    (AbstractProtocol2ViewChange.transition1 args.codec
      (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
          (Nonce := Nonce)).ctx0 args.st
      (restrictedTransition args)).base = .global g := by
  simp only [AbstractProtocol2ViewChange.transition1, restrictedTransition,
    ProofBuilder.restrictTransition, hb,
      AbstractProtocol2ViewChange.wrapTransition,
    AbstractProtocol2ViewChange.lockstep1]

theorem next_global {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (g : EnumeratedNetwork.GlobalTransition) (hb : args.tr.base = .global g) :
    (next args).nodes = args.st.nodes ∧
      (next args).extra.second = args.st.extra.second ∧
    ((next args).extra.first = args.st.extra.first ∨
     (next args).extra.first = AbstractEphemeralLog.nextExtra
      (args.pcall0.first (SumCodec2View.codec1 args.codec)) args.crypto
      (SumCodec2View.codec1 args.codec)
      (AbstractProtocol2ViewChange.state1 args.st)
      (AbstractProtocol2ViewChange.transition1 args.codec
        (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
            (Nonce := Nonce)).ctx0 args.st
        (restrictedTransition args))) := by
  have ht := transition1_global args g hb
  obtain ⟨crypto, cparams, codec, pcall0, st, ⟨base, abs⟩, qy⟩ := args
  simp only at hb ht ⊢
  subst hb
  have ht2 : (AbstractProtocol2ViewChange.transition2 codec
      (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
          (Nonce := Nonce)).ctx0 st
      (restrictedTransition
          ⟨crypto, cparams, codec, pcall0, st, ⟨.global g, abs⟩, qy⟩)).base =
      .global g := by
    simp only [AbstractProtocol2ViewChange.transition2, restrictedTransition,
      ProofBuilder.restrictTransition,
        AbstractProtocol2ViewChange.wrapTransition,
      AbstractProtocol2ViewChange.lockstep2]
  have hX : ((cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)).extra' crypto codec pcall0) st
      (restrictedTransition
          ⟨crypto, cparams, codec, pcall0, st, ⟨.global g, abs⟩, qy⟩) =
      { first := AbstractEphemeralLog.nextExtra
             (pcall0.first (SumCodec2View.codec1 codec)) crypto
             (SumCodec2View.codec1 codec)
             (AbstractProtocol2ViewChange.state1 st)
             (AbstractProtocol2ViewChange.transition1 codec
               (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
                   (Nonce := Nonce)).ctx0 st
               (restrictedTransition ⟨crypto, cparams, codec, pcall0, st,
                   ⟨.global g, abs⟩, qy⟩)),
        second := st.extra.second } := by
    show JoinToView.X2.mk
      (AbstractEphemeralLog.nextBase (pcall0.first (SumCodec2View.codec1 codec))
        crypto (SumCodec2View.codec1 codec)
        (AbstractProtocol2ViewChange.state1 st)
        (AbstractProtocol2ViewChange.transition1 codec
            (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
                (Nonce := Nonce)).ctx0 st
            (restrictedTransition
                ⟨crypto, cparams, codec, pcall0, st, ⟨.global g, abs⟩, qy⟩)))
      (AbstractViewChangeVote.nextBase
        (pcall0.second (AbstractProtocol2ViewChange.codec2 codec)) crypto
        (AbstractProtocol2ViewChange.codec2 codec)
        (AbstractProtocol2ViewChange.state2 st)
        (AbstractProtocol2ViewChange.transition2 codec
            (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
                (Nonce := Nonce)).ctx0 st
            (restrictedTransition ⟨crypto, cparams, codec, pcall0, st,
                ⟨.global g, abs⟩, qy⟩))) = _
    simp only [AbstractEphemeralLog.nextBase_old,
      AbstractViewChangeVote.nextBase,
      AbstractViewChangeVote.nextBaseHelper_old, ht, ht2]
    simp [AbstractProtocol2ViewChange.state2]
  have hN : next ⟨crypto, cparams, codec, pcall0, st, ⟨.global g, abs⟩, qy⟩ =
      ProofBuilder.next
        (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
            (Nonce := Nonce)).Tickp
        ((cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
            (Nonce := Nonce)).extra' crypto codec pcall0)
        ((cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
            (Nonce := Nonce)).node' crypto codec pcall0) st
        (restrictedTransition
            ⟨crypto, cparams, codec, pcall0, st, ⟨.global g, abs⟩, qy⟩) := rfl
  rw [hN]
  have hrb : (restrictedTransition
      ⟨crypto, cparams, codec, pcall0, st, ⟨.global g, abs⟩, qy⟩).base
      = .global g := rfl
  simp only [ProofBuilder.next, hrb, hX]
  cases g <;> split_ifs <;> simp

theorem msend_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (dest : Nat) (ctx : LogViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l) :
    (abstractTransitionOf args).abs.msend =
      if dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome ∧
          args.st.extra.first.send.isNone ∧
            (next args).extra.first.send.isSome ∧
          (next args).extra.first.send.get!.2.isNone then
        match EnumeratedNetwork.transitionEvent args.crypto args.tr.base with
        | .message msg sigs =>
          let pp := (applyCodec args.pcall0 args.codec).first.pproof ctx.unseal_
            args.st.extra.first.priv dest msg sigs
          if pp.isSome then some pp.get! else none
        | _ => none
      else none := by
  obtain ⟨crypto, cparams, codec, pcall0, st, ⟨base, abs⟩, qy⟩ := args
  simp only at hb ⊢
  subst hb
  rfl

theorem log_send_field {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)

    (h1 : ParamsViewsAgree args.st)
    (h2 : QueryValidity args)
    (h3 : match args.tr.base with
      | .local_ dest _ _ => dest < args.st.nodes.length ∧
          args.st.nodes[dest]!.isSome = true
      | .global _ => True) :

    (next args).extra.first.send = (abstractNextExtra args).send := by
  have hR : (abstractNextExtra args).send =
      AbstractLogView.nextSend (abstractStateOf args)
        (abstractTransitionOf args) := rfl
  have hsend : (abstractStateOf args).extra.send = args.st.extra.first.send :=
      rfl
  rw [hR]
  rcases hbase : args.tr.base with g | ⟨dest, ctx, l⟩
  · have hab : (abstractTransitionOf args).base = .global g := hbase
    have hR' : AbstractLogView.nextSend (abstractStateOf args)
        (abstractTransitionOf args) = args.st.extra.first.send := by
      simp only [AbstractLogView.nextSend,
        AbstractLogView.honestSendTransitionOk_old,
        AbstractLogView.maliciousSendTransitionOk_old, hab, hsend]
      simp
    rw [hR']
    rcases (next_global args g hbase).2.2 with h | h
    · rw [h]
    · rw [h]
      show AbstractEphemeralLog.nextSend _ _ _ _ = _
      simp only [AbstractEphemeralLog.nextSend,
        AbstractEphemeralLog.honestSendTransitionOk_old,
        AbstractEphemeralLog.maliciousSendTransitionOk_old,
          transition1_global args g hbase]
      simp [AbstractProtocol2ViewChange.state1]
  · have hv : dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true := by simpa [hbase] using h3
    obtain ⟨q, hq, hqv, hr⟩ := honestQuery args h2 dest ctx l hbase hv
    have hNE := next_eb_honest args dest ctx l hbase hv
    have hSG := send_guards_agree_aux args h1 h2 dest ctx l hbase hv
    have hLO := leaderOk_agree args h1
    have hTO := query_timed_out args dest q hv hqv
    have ht1 := (transition1_honest args dest ctx l q hv hr).1
    have hMS := msend_local args dest ctx l hbase
    have hab : (abstractTransitionOf args).base = .local_ dest ctx l := hbase
    have hL : (next args).extra.first.send = AbstractEphemeralLog.nextSend
        (args.pcall0.first (SumCodec2View.codec1 args.codec)) args.crypto
        (AbstractProtocol2ViewChange.state1 args.st)
        (AbstractProtocol2ViewChange.transition1 args.codec
          (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
              (Nonce := Nonce)).ctx0 args.st
          (restrictedTransition args)) := by rw [hNE]; rfl
    have hs1 : (AbstractProtocol2ViewChange.state1 args.st).extra.send =
        args.st.extra.first.send := rfl
    rw [hL]
    by_cases hs : args.st.extra.first.send.isSome = true
    · simp only [AbstractEphemeralLog.nextSend, AbstractLogView.nextSend, hs1,
          hsend, hs, ite_true]
    have hs' : args.st.extra.first.send = none := by simpa using hs
    cases l with
    | interrupt =>
      have hm :
          ¬ AbstractLogView.MaliciousSendTransitionOk (abstractStateOf args)
          (abstractTransitionOf args) := by
        simp [AbstractLogView.maliciousSendTransitionOk_old, hab]
      have hm1 : ¬ AbstractEphemeralLog.MaliciousSendTransitionOk
          (args.pcall0.first (SumCodec2View.codec1 args.codec)) args.crypto
          (AbstractProtocol2ViewChange.state1 args.st)
          (AbstractProtocol2ViewChange.transition1 args.codec
            (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
                (Nonce := Nonce)).ctx0 args.st
            (restrictedTransition args)) := by
        rw [ht1]
        simp [AbstractEphemeralLog.maliciousSendTransitionOk_old,
            AbstractProtocol2ViewChange.lockstep1]
      simp only [AbstractEphemeralLog.nextSend, AbstractLogView.nextSend, hs1,
        hsend, hs, hm, hm1, Bool.false_eq_true, ite_false]
      by_cases hh :
          AbstractLogView.HonestSendTransitionOk (abstractStateOf args)
          (abstractTransitionOf args)
      · rw [ite_eq_left hh, ite_eq_left (hSG.mp hh), ht1, hab]
        simp only [AbstractProtocol2ViewChange.lockstep1,
          LogViewImplementation.context,
          LogViewImplementation.ephemeralLogInterrupt, EnumeratedNetwork.transitionEvent]
        cases ctx.interrupt () <;> rfl
      · rw [ite_eq_right hh, ite_eq_right (fun h => hh (hSG.mpr h))]
    | timeout t =>
      have hm :
          ¬ AbstractLogView.MaliciousSendTransitionOk (abstractStateOf args)
          (abstractTransitionOf args) := by
        simp [AbstractLogView.maliciousSendTransitionOk_old, hab]
      have hm1 : ¬ AbstractEphemeralLog.MaliciousSendTransitionOk
          (args.pcall0.first (SumCodec2View.codec1 args.codec)) args.crypto
          (AbstractProtocol2ViewChange.state1 args.st)
          (AbstractProtocol2ViewChange.transition1 args.codec
            (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
                (Nonce := Nonce)).ctx0 args.st
            (restrictedTransition args)) := by
        rw [ht1]
        simp [AbstractEphemeralLog.maliciousSendTransitionOk_old,
            AbstractProtocol2ViewChange.lockstep1]
      have hh : ¬ AbstractLogView.HonestSendTransitionOk (abstractStateOf args)
          (abstractTransitionOf args) := by
        simp [AbstractLogView.honestSendTransitionOk_old, hab]
      have hh1 : ¬ AbstractEphemeralLog.HonestSendTransitionOk
          (AbstractProtocol2ViewChange.state1 args.st)
          (AbstractProtocol2ViewChange.transition1 args.codec
            (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
                (Nonce := Nonce)).ctx0 args.st
            (restrictedTransition args)) := fun h => hh (hSG.mpr h)
      simp only [AbstractEphemeralLog.nextSend, AbstractLogView.nextSend, hs1,
        hsend, hs, hm, hm1, hh, hh1, Bool.false_eq_true, ite_false]
    | message cr src msg ps =>
      have hh : ¬ AbstractLogView.HonestSendTransitionOk (abstractStateOf args)
          (abstractTransitionOf args) := by
        simp [AbstractLogView.honestSendTransitionOk_old, hab]
      have hh1 : ¬ AbstractEphemeralLog.HonestSendTransitionOk
          (AbstractProtocol2ViewChange.state1 args.st)
          (AbstractProtocol2ViewChange.transition1 args.codec
            (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
                (Nonce := Nonce)).ctx0 args.st
            (restrictedTransition args)) := fun h => hh (hSG.mpr h)
      simp only [AbstractEphemeralLog.nextSend, AbstractLogView.nextSend,
        hs1, hsend, hs, hh, hh1, Bool.false_eq_true, ite_false]
      by_cases hm1 : AbstractEphemeralLog.MaliciousSendTransitionOk
          (args.pcall0.first (SumCodec2View.codec1 args.codec)) args.crypto
          (AbstractProtocol2ViewChange.state1 args.st)
          (AbstractProtocol2ViewChange.transition1 args.codec
            (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
                (Nonce := Nonce)).ctx0 args.st
            (restrictedTransition args))
      · have hm1' := hm1
        rw [ht1] at hm1'
        simp only [AbstractProtocol2ViewChange.lockstep1] at hm1'
        rcases hd : args.codec.dec msg with _ | (x | x)
        rotate_left
        · simp only [hd, AbstractEphemeralLog.maliciousSendTransitionOk_old,
            EnumeratedNetwork.transitionEvent, LogViewImplementation.context] at hm1'
          obtain ⟨-, -, -, hnlo, hnto, hsn, -, hpp⟩ := hm1'
          have hpriv : (AbstractProtocol2ViewChange.state1 args.st).extra.priv =
            args.st.extra.first.priv := rfl
          rw [hpriv] at hpp
          have hpost : (next args).extra.first.send = some ((ctx.unseal_
              ((args.pcall0.first (SumCodec2View.codec1 args.codec)).pproof
                ctx.unseal_ args.st.extra.first.priv dest msg
                (EnumeratedNetwork.signMessages args.crypto ps src)).get! ()).get!.1,
              none) := by
            rw [hL]
            simp only [AbstractEphemeralLog.nextSend, hs1, hs, hh1, hm1,
                ite_false, ite_true]
            rw [ht1]
            simp [AbstractProtocol2ViewChange.lockstep1, hd,
              EnumeratedNetwork.transitionEvent, LogViewImplementation.context, hpriv]
          rw [ite_eq_left hm1, ht1]
          simp only [AbstractProtocol2ViewChange.lockstep1, hd,
            EnumeratedNetwork.transitionEvent, LogViewImplementation.context, hpriv]
          have hatr : (abstractTransitionOf args).abs.msend = some
                ((args.pcall0.first (SumCodec2View.codec1 args.codec)).pproof
                ctx.unseal_ args.st.extra.first.priv dest msg
                  (EnumeratedNetwork.signMessages args.crypto ps src)).get! := by
            rw [hMS, hbase, hpost,
                ite_eq_left ⟨hv.1, hv.2, by simp [hs'], by simp, by simp⟩]
            simp only [EnumeratedNetwork.transitionEvent]
            have hac : (applyCodec args.pcall0 args.codec).first =
              args.pcall0.first (SumCodec2View.codec1 args.codec) := rfl
            rw [hac, ite_eq_left hpp.1]
          have hmal :
              AbstractLogView.MaliciousSendTransitionOk (abstractStateOf args)
              (abstractTransitionOf args) := by
            simp only [AbstractLogView.maliciousSendTransitionOk_old, hab, hatr]
            refine ⟨trivial, fun h => hnlo (hLO.mp h), by rw
                                                           [abstractStateOf_nodes_length]; exact hv.1,
              by rw [abstractStateOf_node, Option.isSome_map]; exact hv.2, ?_, by simp [hsend, hs'],
              by simp, by simpa using hpp.2⟩
            obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hv.2
            rw [abstractStateOf_node, hn]
            rw [hTO, hn] at hnto
            simpa [interpretNodeHelper] using hnto
          rw [ite_eq_left hmal]
          simp only [hab, hatr, Option.get!_some]
        all_goals simp [hd, AbstractEphemeralLog.maliciousSendTransitionOk_old]
            at hm1'
      · rw [ite_eq_right hm1]
        have hnone : (next args).extra.first.send = none := by
          rw [hL]
          simp only [AbstractEphemeralLog.nextSend, hs1, hh1, hm1,
            ite_false, hs', ite_self]
        by_cases hm :
            AbstractLogView.MaliciousSendTransitionOk (abstractStateOf args)
            (abstractTransitionOf args)
        · exfalso
          have hsome := hm
          simp only [AbstractLogView.maliciousSendTransitionOk_old, hab]
              at hsome
          have hms := hsome.2.2.2.2.2.2.1
          rw [hMS] at hms
          split_ifs at hms with hg
          · exact absurd hg.2.2.2.1 (by simp [hnone])
          · simp at hms
        · rw [ite_eq_right hm]

theorem log_sentry_field {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)

    (h1 : InvarAt args.st)
    (h2 : QueryValidity args)
    (h3 : match args.tr.base with
      | .local_ dest _ _ => dest < args.st.nodes.length ∧
          args.st.nodes[dest]!.isSome = true
      | .global _ => True) :

    (next args).extra.first.sentry = (abstractNextExtra args).sentry := by
  have hS := log_send_field args h1.1 h2 h3
  have hA : (abstractNextExtra args).sentry =
      if (abstractNextExtra args).send.isSome then some
                                                    args.st.extra.first.params.entry
      else none := rfl
  rw [hA, ← hS]
  have key : ∀ e, e = AbstractEphemeralLog.nextExtra
      (args.pcall0.first (SumCodec2View.codec1 args.codec)) args.crypto
      (SumCodec2View.codec1 args.codec)
        (AbstractProtocol2ViewChange.state1 args.st)
      (AbstractProtocol2ViewChange.transition1 args.codec
        (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
            (Nonce := Nonce)).ctx0 args.st
        (restrictedTransition args)) →
      e.sentry =
        if e.send.isSome then
        some args.st.extra.first.params.entry else none := by
    intro e he; subst he; rfl
  rcases hbase : args.tr.base with g | ⟨dest, ctx, l⟩
  · rcases (next_global args g hbase).2.2 with h | h
    · rw [h]; exact h1.2.1
    · exact key _ h
  · have hv : dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true := by simpa [hbase] using h3
    exact key _ (next_eb_honest args dest ctx l hbase hv)

theorem context_steps_agree_at {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (u : PreprepareAPI.UnsealQ) :
    (AbstractLogView.ValidContextNodesBase (abstractStateOf args).nodes u ∧
      AbstractLogView.ValidContextExtra (abstractStateOf args).extra u) ↔
    (AbstractEphemeralLog.ValidContextNodes
      (AbstractProtocol2ViewChange.state1 args.st).nodes u ∧
      AbstractEphemeralLog.ValidContextExtra
        (AbstractProtocol2ViewChange.state1 args.st).extra u) := by
  refine and_congr ?_ Iff.rfl
  simp only [AbstractLogView.validContextNodesBase_iff,
    AbstractEphemeralLog.validContextNodes_iff,
    AbstractEphemeralLog.ValidContextNodeAt, abstractStateOf_nodes_length,
      state1_nodes_length,
    abstractStateOf_node, state1_node]
  refine forall_congr' fun id => ?_
  cases args.st.nodes[id]! <;> simp [interpretNodeHelper]

theorem transition1_honest_base {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (h2 : QueryValidity args)
    (dest : Nat) (ctx : LogViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true) :
    ∃ c1 l1, (AbstractProtocol2ViewChange.transition1 args.codec
      (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
          (Nonce := Nonce)).ctx0 args.st
      (restrictedTransition args)).base = .local_ dest c1 l1 ∧
        c1.unseal_ = ctx.unseal_ := by
  obtain ⟨q, _, _, hr⟩ := honestQuery args h2 dest ctx l hb hv
  have ht1 := (transition1_honest args dest ctx l q hv hr).1
  obtain ⟨l1, e⟩ :=
    lockstep1_local args.codec dest (LogViewImplementation.context args.codec
    (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q ctx) l
  exact ⟨_, l1, by rw [ht1, e], rfl⟩

theorem el_nextDeadline_bound
    (dl0 w : Option Time) (stable : Bool) (time delay : Time)
    (delivered' pstable' : Bool) (dsend : Option ViewValue)
    (newsend : Bool) (h : dl0.isSome = true → time ≤ dl0.get! + 1) :
    (AbstractEphemeralLog.nextDeadline dl0 w stable time delay
      delivered' pstable' dsend newsend).isSome = true →
    time ≤ (AbstractEphemeralLog.nextDeadline dl0 w stable time delay
      delivered' pstable' dsend newsend).get! + 1 := by
  intro hs
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
  rw [hx, Option.get!_some]
  clear hs
  unfold AbstractEphemeralLog.nextDeadline
      AbstractEphemeralLog.ValidAcquireDeadline at hx
  unfold Time at *
  rcases dl0 with _ | d0 <;> rcases w with _ | w0 <;>
    simp only [Option.isSome_none, Option.isSome_some, Option.get!_some,
                                                Bool.false_eq_true,
      false_and, and_false, true_and, true_implies, IsEmpty.forall_iff, ↓reduceIte] at h hx <;>
    split_ifs at hx <;> (try simp only [Option.some.injEq] at hx) <;> omega

theorem el_nextExtra_deadline_local {M1 P1 Nonce : Type}
    (pcall : Codec.Bytes M1 → AbstractEphemeralLog.PrivateCall P1)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M1)
    (st : AbstractEphemeralLog.State P1)
    (tr : AbstractEphemeralLog.Transition P1 Nonce)
    (dest : Nat) (c : EphemeralLogAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ dest c l) :
    (AbstractEphemeralLog.nextExtra (pcall codec) crypto codec st tr).deadline =
      if ¬ AbstractEphemeralLog.EntryStepped (pcall codec) st.extra tr.base then st.extra.deadline
      else
        AbstractEphemeralLog.nextCommitDeadline (pcall codec) crypto codec st tr
          (AbstractEphemeralLog.nextExtra (pcall codec) crypto
              codec st tr).pstable := by
  obtain ⟨base, abs⟩ := tr
  simp only at hb
  subst hb
  simp only [AbstractEphemeralLog.nextExtra]

theorem next_global_cases {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (g : EnumeratedNetwork.GlobalTransition) (hb : args.tr.base = .global g) :
    let X : ExtraState P1 P2 :=
      { first := AbstractEphemeralLog.nextExtra
             (args.pcall0.first (SumCodec2View.codec1 args.codec)) args.crypto
             (SumCodec2View.codec1 args.codec)
               (AbstractProtocol2ViewChange.state1 args.st)
             (AbstractProtocol2ViewChange.transition1 args.codec
               (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
                   (Nonce := Nonce)).ctx0 args.st
               (restrictedTransition args)),
        second := args.st.extra.second }
    next args = args.st ∨
    (g = .stabilize ∧ next args = { args.st with stable := true, extra := X }) ∨
    (g = .tick ∧ (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)).Tickp args.st ∧
      next args = { args.st with time := args.st.time + 1, extra := X }) := by
  intro X
  have ht := transition1_global args g hb
  obtain ⟨crypto, cparams, codec, pcall0, st, ⟨base, abs⟩, qy⟩ := args
  simp only at hb ht X ⊢
  subst hb
  have ht2 : (AbstractProtocol2ViewChange.transition2 codec
      (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
          (Nonce := Nonce)).ctx0 st
      (restrictedTransition
          ⟨crypto, cparams, codec, pcall0, st, ⟨.global g, abs⟩, qy⟩)).base =
      .global g := by
    simp only [AbstractProtocol2ViewChange.transition2, restrictedTransition,
      ProofBuilder.restrictTransition,
        AbstractProtocol2ViewChange.wrapTransition,
      AbstractProtocol2ViewChange.lockstep2]
  have hX : ((cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)).extra' crypto codec pcall0) st
      (restrictedTransition
          ⟨crypto, cparams, codec, pcall0, st, ⟨.global g, abs⟩, qy⟩) = X := by
    show JoinToView.X2.mk
      (AbstractEphemeralLog.nextBase (pcall0.first (SumCodec2View.codec1 codec))
        crypto (SumCodec2View.codec1 codec)
        (AbstractProtocol2ViewChange.state1 st)
        (AbstractProtocol2ViewChange.transition1 codec
            (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
                (Nonce := Nonce)).ctx0 st
            (restrictedTransition
                ⟨crypto, cparams, codec, pcall0, st, ⟨.global g, abs⟩, qy⟩)))
      (AbstractViewChangeVote.nextBase
        (pcall0.second (AbstractProtocol2ViewChange.codec2 codec)) crypto
        (AbstractProtocol2ViewChange.codec2 codec)
        (AbstractProtocol2ViewChange.state2 st)
        (AbstractProtocol2ViewChange.transition2 codec
            (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
                (Nonce := Nonce)).ctx0 st
            (restrictedTransition ⟨crypto, cparams, codec, pcall0, st,
                ⟨.global g, abs⟩, qy⟩))) = _
    simp only [AbstractEphemeralLog.nextBase_old,
      AbstractViewChangeVote.nextBase,
      AbstractViewChangeVote.nextBaseHelper_old, ht, ht2]
    simp [AbstractProtocol2ViewChange.state2, X]
  have hN : next ⟨crypto, cparams, codec, pcall0, st, ⟨.global g, abs⟩, qy⟩ =
      ProofBuilder.next
        (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
            (Nonce := Nonce)).Tickp
        ((cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
            (Nonce := Nonce)).extra' crypto codec pcall0)
        ((cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
            (Nonce := Nonce)).node' crypto codec pcall0) st
        (restrictedTransition
            ⟨crypto, cparams, codec, pcall0, st, ⟨.global g, abs⟩, qy⟩) := rfl
  rw [hN]
  have hrb : (restrictedTransition
      ⟨crypto, cparams, codec, pcall0, st, ⟨.global g, abs⟩, qy⟩).base
      = .global g := rfl
  simp only [ProofBuilder.next, hrb, hX]
  cases g with
  | stabilize => right; left; simp
  | noop => left; simp
  | tick =>
    by_cases hT :
        (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
            (Nonce := Nonce)).Tickp st
    · right; right; simp [hT]
    · left; simp [hT]

theorem el_nextExtraGlobal {M1 P1 Nonce : Type}
    (pcall : Codec.Bytes M1 → AbstractEphemeralLog.PrivateCall P1)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M1)
    (st : AbstractEphemeralLog.State P1)
    (tr : AbstractEphemeralLog.Transition P1 Nonce)
    (g : EnumeratedNetwork.GlobalTransition) (hb : tr.base = .global g) :
    (AbstractEphemeralLog.nextExtra (pcall codec) crypto codec st tr).deadline =
      st.extra.deadline ∧
    (AbstractEphemeralLog.nextExtra (pcall codec) crypto codec st tr).pstable =
      st.extra.pstable ∧
    (AbstractEphemeralLog.nextExtra (pcall codec) crypto codec st tr).send =
      st.extra.send := by
  obtain ⟨base, abs⟩ := tr
  simp only at hb
  subst hb
  refine ⟨rfl, rfl, ?_⟩
  · show AbstractEphemeralLog.nextSend _ _ _ _ = _
    simp [AbstractEphemeralLog.nextSend,
      AbstractEphemeralLog.honestSendTransitionOk_old,
      AbstractEphemeralLog.maliciousSendTransitionOk_old]

theorem log_deadline_bound_step_aux {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)

    (h1 : match args.tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h2 : match args.tr.base with
      | .local_ dest _ _ => dest < args.st.nodes.length ∧
          args.st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h3 : InterpretContextOkDeadline args.st)
    (h4 :
      let vx := cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)
      let tr1 := AbstractProtocol2ViewChange.transition1 args.codec
        vx.ctx0 args.st (restrictedTransition args)
      let st1 := AbstractProtocol2ViewChange.state1 args.st
      (next args).extra.first = AbstractEphemeralLog.nextExtra
        (args.pcall0.first (SumCodec2View.codec1 args.codec)) args.crypto
        (SumCodec2View.codec1 args.codec) st1 tr1) :

    InterpretContextOkDeadline (next args) := by
  rcases hbase : args.tr.base with g | ⟨dest, ctx, l⟩
  · simp [hbase] at h1
  · have hl :
        match args.tr.base with | .local_ _ _ _ =>
                                   True | .global _ => False := by
      simp [hbase]
    have htime := (nextExtra_local args hl).2.2.2.1
    obtain ⟨c1, l1, e⟩ := transition1_local args dest ctx l hbase
    have hNE := h4
    simp only [InterpretContextOkDeadline, htime, hNE]
    rw [el_nextExtra_deadline_local _ _ _ _ _ dest c1 l1 e]
    have hs1 : (AbstractProtocol2ViewChange.state1 args.st).extra.deadline =
      args.st.extra.first.deadline := rfl
    have ht1 : (AbstractProtocol2ViewChange.state1 args.st).time =
        args.st.time := rfl
    split_ifs with hE
    · unfold AbstractEphemeralLog.nextCommitDeadline
      rw [hs1, ht1]
      exact el_nextDeadline_bound _ _ _ _ _ _ _ _ _ h3
    · rw [hs1]; exact h3

theorem log_deadline_bound_next {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h2 : match args.tr.base with
      | .local_ dest _ _ => dest < args.st.nodes.length ∧
          args.st.nodes[dest]!.isSome = true
      | .global _ => True)
    (hok : InterpretContextOkDeadline args.st) :
    InterpretContextOkDeadline (next args) := by
  have hs1 : (AbstractProtocol2ViewChange.state1 args.st).extra =
      args.st.extra.first := rfl
  rcases hbase : args.tr.base with g | ⟨dest, ctx, l⟩
  · have ht1 := transition1_global args g hbase
    have hG := el_nextExtraGlobal args.pcall0.first args.crypto
      (SumCodec2View.codec1 args.codec)
      (AbstractProtocol2ViewChange.state1 args.st)
      (AbstractProtocol2ViewChange.transition1 args.codec
        (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
            (Nonce := Nonce)).ctx0 args.st
        (restrictedTransition args)) g ht1
    rw [hs1] at hG
    rcases next_global_cases args g hbase with h | ⟨_, h⟩ | ⟨_, htk, h⟩
    · rw [h]; exact hok
    · rw [h]
      simp only [InterpretContextOkDeadline, hG.1]
      exact hok
    · rw [h]
      simp only [InterpretContextOkDeadline, hG.1]
      have htk1 := htk.1
      simp only [ AbstractProtocol2ViewChange.state1] at htk1
      intro hd
      exact Nat.add_le_add_right (htk1 hd) 1
  · have hv : dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true := by simpa [hbase] using h2
    have hNE := next_eb_honest args dest ctx l hbase hv
    exact log_deadline_bound_step_aux args (by simp [hbase])
      (by simpa [hbase] using hv) hok hNE

theorem el_nextExtra_pstable_local {M1 P1 Nonce : Type}
    (pcall : Codec.Bytes M1 → AbstractEphemeralLog.PrivateCall P1)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M1)
    (st : AbstractEphemeralLog.State P1)
    (tr : AbstractEphemeralLog.Transition P1 Nonce)
    (dest : Nat) (c : EphemeralLogAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ dest c l) :
    (AbstractEphemeralLog.nextExtra (pcall codec) crypto codec st tr).pstable =
      if st.extra.pstable = true ∧ ¬ c.checkTimedOut () = true then
        (st.stable || !decide
            (AbstractEphemeralLog.PerturbProtocolStable st tr) ||
            tr.abs.pstable)
      else tr.abs.pstable := by
  obtain ⟨base, abs⟩ := tr
  simp only at hb
  subst hb
  simp only [AbstractEphemeralLog.nextExtra]

theorem perturb_commit_agree {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : ParamsViewsAgree args.st) (h2 : QueryValidity args)
    (dest : Nat) (ctx : LogViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true) :
    (AbstractLogView.PerturbCommitProtocolStable (abstractStateOf args)
      (abstractTransitionOf args) ↔ AbstractEphemeralLog.PerturbProtocolStable
        (AbstractProtocol2ViewChange.state1 args.st)
        (AbstractProtocol2ViewChange.transition1 args.codec
          (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
              (Nonce := Nonce)).ctx0 args.st
          (restrictedTransition args))) := by
  obtain ⟨q, hq, hqv, hr⟩ := honestQuery args h2 dest ctx l hb hv
  have ht1 := (transition1_honest args dest ctx l q hv hr).1
  have hLO := leaderOk_agree args h1
  rw [ht1]
  have hab : (abstractTransitionOf args).base = .local_ dest ctx l := hb
  have hsend : (abstractStateOf args).extra.send =
    (AbstractProtocol2ViewChange.state1 args.st).extra.send := rfl
  simp only [AbstractLogView.PerturbCommitProtocolStable,
    AbstractEphemeralLog.PerturbProtocolStable, hab, hLO, hsend]
  cases l with
  | interrupt =>
    simp only [AbstractProtocol2ViewChange.lockstep1,
      LogViewImplementation.context,
      LogViewImplementation.ephemeralLogInterrupt, EnumeratedNetwork.transitionEvent]
    cases ctx.interrupt () <;> simp
  | timeout t =>
    simp [AbstractProtocol2ViewChange.lockstep1, LogViewImplementation.context,
      LogViewImplementation.ephemeralLogInterrupt, EnumeratedNetwork.transitionEvent]
  | message cr src msg ps =>
    simp only [AbstractProtocol2ViewChange.lockstep1]
    rcases hd : args.codec.dec msg with _ | (x | x) <;>
      simp [LogViewImplementation.context,
                                             LogViewImplementation.ephemeralLogInterrupt,
        EnumeratedNetwork.transitionEvent] <;> split <;> rename_i heq <;>
      (try (split_ifs at heq <;> simp at heq)) <;> simp

theorem logCommit_stable_field {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)

    (h1 : ParamsViewsAgree args.st)
    (h2 : QueryValidity args)
    (h3 : match args.tr.base with
      | .local_ dest _ _ => dest < args.st.nodes.length ∧
          args.st.nodes[dest]!.isSome = true
      | .global _ => True) :

    (next args).extra.first.pstable = (abstractNextExtra args).cstable := by
  simp only [abstractNextExtra, AbstractLogView.nextExtra]
  have hcst : (abstractStateOf args).extra.cstable =
      args.st.extra.first.pstable := rfl
  have hwit : (abstractTransitionOf args).abs.cstable =
      (next args).extra.first.pstable := rfl
  have hs1 : (AbstractProtocol2ViewChange.state1 args.st).extra =
      args.st.extra.first := rfl
  rcases hbase : args.tr.base with g | ⟨dest, ctx, l⟩
  · have hab : (abstractTransitionOf args).base = .global g := hbase
    simp only [hab, hcst]
    have ht1 := transition1_global args g hbase
    have hG := el_nextExtraGlobal args.pcall0.first args.crypto
      (SumCodec2View.codec1 args.codec)
      (AbstractProtocol2ViewChange.state1 args.st)
      (AbstractProtocol2ViewChange.transition1 args.codec
        (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
            (Nonce := Nonce)).ctx0 args.st
        (restrictedTransition args)) g ht1
    rcases (next_global args g hbase).2.2 with h | h
    · rw [h]
    · rw [h, hG.2.1, hs1]
  · have hab : (abstractTransitionOf args).base = .local_ dest ctx l := hbase
    have hv : dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true := by simpa [hbase] using h3
    obtain ⟨q, hq, hqv, hr⟩ := honestQuery args h2 dest ctx l hbase hv
    have ht1 := (transition1_honest args dest ctx l q hv hr).1
    have hTO := query_timed_out args dest q hv hqv
    have hPC := perturb_commit_agree args h1 h2 dest ctx l hbase hv
    have hNE := next_eb_honest args dest ctx l hbase hv
    obtain ⟨l1, e⟩ :=
      lockstep1_local args.codec dest (LogViewImplementation.context args.codec
      (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q ctx) l
    have e1 : (AbstractProtocol2ViewChange.transition1 args.codec
        (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
            (Nonce := Nonce)).ctx0 args.st
        (restrictedTransition args)).base =
          .local_ dest (LogViewImplementation.context args.codec
          (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q
            ctx).first l1 := by
      rw [ht1, e]
    simp only [hab, hcst, hwit]
    split_ifs with hg
    · obtain ⟨hp, hvc⟩ := hg
      have hto : ¬ (LogViewImplementation.context args.codec
          (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q
            ctx).first.checkTimedOut () =
          true := by
        show ¬ q.second.checkTimedOut () = true
        rw [hTO]
        obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hv.2
        have := hvc _ (honestNode_iff_get!.2 ⟨by rw
                                                  [abstractStateOf_nodes_length]; exact hv.1,
          by rw [abstractStateOf_node, Option.isSome_map]; exact hv.2, rfl⟩)
        rw [abstractStateOf_node, hn] at this
        simpa [hn, interpretNodeHelper] using this
      rw [hNE, el_nextExtra_pstable_local _ _ _ _ _ dest _ l1 e1, hs1]
      rw [ite_eq_left ⟨hp, hto⟩]
      have hPCe := propext hPC
      rw [hPCe]
      have hst : (abstractStateOf args).stable =
          (AbstractProtocol2ViewChange.state1 args.st).stable := rfl
      rw [hst]
      cases (AbstractProtocol2ViewChange.state1 args.st).stable <;>
        cases (args.tr.abs.first.pstable) <;> simp
    · rfl

theorem getElem!_set_ne {α : Type} [Inhabited α] (l : List α)
    (i j : Nat) (x : α) (h : j ≠ i) : (l.set i x)[j]! = l[j]! := by
  by_cases hj : j < l.length
  · rw [getElem!_pos _ j (by simpa using hj), getElem!_pos _ j hj]
    simp [Ne.symm h]
  · rw [getElem!_neg _ j (by simpa using hj), getElem!_neg _ j hj]

theorem state1_node_get {P1 P2 : Type} (st : State P1 P2) (i : Nat)
    (h : st.nodes[i]!.isSome = true) :
    (AbstractProtocol2ViewChange.state1 st).nodes[i]!.get! =
      (st.nodes[i]!.get!).first := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h
  rw [state1_node, hn]; rfl

theorem abstractStateOf_node_get {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (i : Nat) (h : args.st.nodes[i]!.isSome = true) :
    (abstractStateOf args).nodes[i]!.get! =
      interpretNodeHelper (args.st.nodes[i]!.get!) := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h
  rw [abstractStateOf_node, hn]; rfl

theorem abstractStateOf_honest {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (i : Nat) (h : i < args.st.nodes.length ∧ args.st.nodes[i]!.isSome = true) :
    i < (abstractStateOf args).nodes.length ∧
      (abstractStateOf args).nodes[i]!.isSome = true := by
  rw [abstractStateOf_nodes_length, abstractStateOf_node, Option.isSome_map];
      exact h

theorem step_nodes {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (dest : Nat) (ctx : LogViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true) :
    (next args).nodes.length = args.st.nodes.length ∧
    (∀ i : NodeID, i < args.st.nodes.length ∧ i ≠ dest →
      (next args).nodes[i]! = args.st.nodes[i]!) ∧
    (next args).nodes[dest]!.isSome = true ∧
    (next args).nodes[dest]!.get!.first = AbstractEphemeralLog.nextNodeLocal
      (args.pcall0.first (SumCodec2View.codec1 args.codec))
      args.crypto (SumCodec2View.codec1 args.codec)
      (AbstractProtocol2ViewChange.state1 args.st)
      (AbstractProtocol2ViewChange.transition1 args.codec
        (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
            (Nonce := Nonce)).ctx0 args.st
        (restrictedTransition args)) dest
          (args.st.nodes[dest]!.get!).first := by
  have h := local_nodes_step args (by simp [hb]) (by simpa [hb] using hv)
  simp only [hb] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, ?_⟩
  obtain ⟨c2, l2, e2⟩ := transition2_local args dest ctx l hb
  simp only [e2] at h4
  exact h4.2.2

theorem commitFields_agree {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (h1 : QueryValidity args)
    (dest : Nat) (ctx : LogViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true) :
    let enode' := AbstractEphemeralLog.nextNodeLocal
      (args.pcall0.first (SumCodec2View.codec1 args.codec))
      args.crypto (SumCodec2View.codec1 args.codec)
        (AbstractProtocol2ViewChange.state1 args.st)
      (AbstractProtocol2ViewChange.transition1 args.codec
        (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
            (Nonce := Nonce)).ctx0 args.st
        (restrictedTransition args)) dest (args.st.nodes[dest]!.get!).first
    AbstractLogView.commitFields ((interpretPrivateCall args.pcall0) args.codec)
      args.crypto args.codec (abstractStateOf args) (abstractTransitionOf args)
      (interpretNodeHelper args.st.nodes[dest]!.get!) =
        (enode'.ccert, enode'.vcommit, enode'.ventry) := by
  intro enode'
  have hab : (abstractTransitionOf args).base = .local_ dest ctx l := hb
  simp only [AbstractLogView.commitFields, hab]
  all_goals
    obtain ⟨q, hq, hqv, hr⟩ := honestQuery args h1 dest ctx l hb hv
    have ht1 := (transition1_honest args dest ctx l q hv hr).1
    have hdec := hqv.1.2.2.2.2.2.2.2.2.1
    simp only [enode', ht1]
    have hpriv : (abstractStateOf args).extra.priv.extra.first.priv =
      (AbstractProtocol2ViewChange.state1 args.st).extra.priv := rfl
    have hsentry : (abstractStateOf args).extra.sentry =
      (AbstractProtocol2ViewChange.state1 args.st).extra.sentry := rfl
    have hsend : (abstractStateOf args).extra.send =
      (AbstractProtocol2ViewChange.state1 args.st).extra.send := rfl
    have hnode : (interpretNodeHelper args.st.nodes[dest]!.get!).ccert =
      (args.st.nodes[dest]!.get!).first.ccert := rfl
    have hnode2 : (interpretNodeHelper args.st.nodes[dest]!.get!).vcommit =
      (args.st.nodes[dest]!.get!).first.vcommit := rfl
    have hnode3 : (interpretNodeHelper args.st.nodes[dest]!.get!).ventry =
      (args.st.nodes[dest]!.get!).first.ventry := rfl
    simp only [hnode, hnode2, hnode3]
    cases l with
    | interrupt =>
      simp [AbstractEphemeralLog.nextNodeLocal,
        AbstractProtocol2ViewChange.lockstep1,
        EnumeratedNetwork.transitionEvent, AbstractEphemeralLog.CommitReceiveTransitionOk,
        AbstractEphemeralLog.nextValueCommit, LogViewImplementation.context]
    | timeout t =>
      simp [AbstractEphemeralLog.nextNodeLocal,
        AbstractProtocol2ViewChange.lockstep1,
        EnumeratedNetwork.transitionEvent, AbstractEphemeralLog.CommitReceiveTransitionOk,
        AbstractEphemeralLog.nextValueCommit, LogViewImplementation.context]
    | message cr src msg ps =>
      simp only [AbstractProtocol2ViewChange.lockstep1]
      rcases hd : args.codec.dec msg with _ | (x | x)
      rotate_left
      · simp only [AbstractEphemeralLog.nextNodeLocal, EnumeratedNetwork.transitionEvent]
        simp [AbstractEphemeralLog.CommitReceiveTransitionOk,
          AbstractEphemeralLog.nextValueCommit, LogViewImplementation.context,
          interpretPrivateCall, applyCodec, hpriv, hsentry, hsend]
        congr
      all_goals
        have hnone :
            ∀ u p, (args.pcall0.first (SumCodec2View.codec1 args.codec)).commit
            u p dest msg (EnumeratedNetwork.signMessages args.crypto ps src) = none := by
          intro u p
          by_contra hc
          have := hdec u p dest msg (EnumeratedNetwork.signMessages args.crypto ps src)
            (Option.ne_none_iff_isSome.mp hc)
          simp [AbstractProtocol2ViewChange.codec1,
            AbstractProtocol2ViewChange.decode1,
            SumCodec2View.decode1, hd] at this
        simp [AbstractEphemeralLog.nextNodeLocal, EnumeratedNetwork.transitionEvent,
          AbstractEphemeralLog.CommitReceiveTransitionOk,
          AbstractEphemeralLog.nextValueCommit, LogViewImplementation.context,
          interpretPrivateCall, applyCodec, hnone]

theorem entryStepped_agree_aux {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)

    (h1 : QueryValidity args)
    (h2 : match args.tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h3 : match args.tr.base with
      | .local_ dest _ _ => dest < args.st.nodes.length ∧
          args.st.nodes[dest]!.isSome = true
      | .global _ => False) :

    let vx :=
        cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2) (Nonce := Nonce)
    let tr1 :=
      AbstractProtocol2ViewChange.transition1 args.codec vx.ctx0 args.st
      (restrictedTransition args)
    let st1 := AbstractProtocol2ViewChange.state1 args.st
    let ast := abstractStateOf args
    let codec1 := SumCodec2View.codec1 args.codec
    (match tr1.base with | .local_ _ _ _ => True | .global _ => False) ∧
    (AbstractLogView.EntryStepped (interpretPrivateCall args.pcall0 args.codec)
        ast.extra args.tr.base ↔
      AbstractEphemeralLog.EntryStepped (args.pcall0.first codec1) st1.extra
        tr1.base) := by
  rcases hbase : args.tr.base with g | ⟨dest, ctx, l⟩
  · simp [hbase] at h2
  · have hv : dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true := by simpa [hbase] using h3
    obtain ⟨q, hq, hqv, hr⟩ := honestQuery args h1 dest ctx l hbase hv
    have ht1 := (transition1_honest args dest ctx l q hv hr).1
    simp only [ht1]
    have hentry : (abstractStateOf args).extra.params.entry =
      (AbstractProtocol2ViewChange.state1 args.st).extra.params.entry := rfl
    cases l with
    | interrupt =>
      simp [AbstractProtocol2ViewChange.lockstep1, AbstractLogView.EntryStepped,
        AbstractEphemeralLog.EntryStepped]
    | timeout t =>
      simp [AbstractProtocol2ViewChange.lockstep1, AbstractLogView.EntryStepped,
        AbstractEphemeralLog.EntryStepped]
    | message cr src msg ps =>
      simp only [AbstractProtocol2ViewChange.lockstep1]
      have hab :
        abstractStateOf args = ProofBuilder.semiInterpretStateExtra args.codec
        interpretExtra interpretNode args.st := rfl
      rcases hd : args.codec.dec msg with _ | (x | x) <;>
        simp [AbstractLogView.EntryStepped, AbstractEphemeralLog.EntryStepped,
                                               interpretPrivateCall,
          hd, ← hentry, applyCodec]

theorem deliveredAfter_agrees_aux {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)

    (h1 : QueryValidity args)
    (h2 : match args.tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h3 : match args.tr.base with
      | .local_ dest _ _ => dest < args.st.nodes.length ∧
          args.st.nodes[dest]!.isSome = true
      | .global _ => False) :

    let vx :=
        cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2) (Nonce := Nonce)
    let tr1 :=
      AbstractProtocol2ViewChange.transition1 args.codec vx.ctx0 args.st
      (restrictedTransition args)
    let st1 := AbstractProtocol2ViewChange.state1 args.st
    let ast := abstractStateOf args
    let atr := abstractTransitionOf args
    (AbstractLogView.DeliveredAfter
        ((interpretPrivateCall args.pcall0) args.codec)
        args.crypto args.codec ast atr ↔ AbstractEphemeralLog.DeliveredAfter
        (args.pcall0.first (SumCodec2View.codec1 args.codec)) args.crypto
        (SumCodec2View.codec1 args.codec) st1 tr1) := by
  rcases hbase : args.tr.base with g | ⟨dest, ctx, l⟩
  · simp [hbase] at h2
  · have hv : dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true := by simpa [hbase] using h3
    obtain ⟨c1, l1, e⟩ := transition1_local args dest ctx l hbase
    have hab : (abstractTransitionOf args).base = .local_ dest ctx l := hbase
    have hCF := commitFields_agree args h1 dest ctx l hbase hv
    have hva := abstractStateOf_honest args dest hv
    have hv1 := state1_honest args.st dest hv
    have hcc : (AbstractLogView.nextNodeLocal
        ((interpretPrivateCall args.pcall0) args.codec) args.crypto
        args.codec (abstractStateOf args) (abstractTransitionOf args) dest
        (interpretNodeHelper args.st.nodes[dest]!.get!)).ccert =
        (AbstractEphemeralLog.nextNodeLocal
          (args.pcall0.first (SumCodec2View.codec1 args.codec))
          args.crypto (SumCodec2View.codec1 args.codec)
            (AbstractProtocol2ViewChange.state1 args.st)
          (AbstractProtocol2ViewChange.transition1 args.codec
            (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
                (Nonce := Nonce)).ctx0 args.st
            (restrictedTransition args)) dest
              (args.st.nodes[dest]!.get!).first).ccert := by
      have : (AbstractLogView.nextNodeLocal
          ((interpretPrivateCall args.pcall0) args.codec) args.crypto
          args.codec (abstractStateOf args) (abstractTransitionOf args) dest
          (interpretNodeHelper args.st.nodes[dest]!.get!)).ccert =
          (AbstractLogView.commitFields
            ((interpretPrivateCall args.pcall0) args.codec)
            args.crypto args.codec
            (abstractStateOf args) (abstractTransitionOf args)
            (interpretNodeHelper args.st.nodes[dest]!.get!)).1 := by
        simp only [AbstractLogView.nextNodeLocal, hab]
      rw [this, hCF]
    simp only [AbstractLogView.deliveredAfter_old,
      AbstractEphemeralLog.deliveredAfter_old, hab, e, hva, hv1,
      and_self, ite_true, abstractStateOf_node_get args dest hv.2,
        state1_node_get args.st dest hv.2]
    simp only [AbstractLogView.allNodesCommitted_iff,
      AbstractEphemeralLog.allNodesCommitted_iff, List.length_set,
      abstractStateOf_nodes_length, state1_nodes_length]
    refine forall_congr' fun i => ?_
    by_cases hi : i = dest
    · subst hi
      rw [List.getElem!_set_self _ _ _
        (by rw [abstractStateOf_nodes_length]; exact hv.1),
        List.getElem!_set_self _ _ _ (by rw [state1_nodes_length]; exact hv.1)]
      simp only [Option.isSome_some, Option.get!_some, and_true, hcc]
    · rw [getElem!_set_ne _ _ _ _ hi, getElem!_set_ne _ _ _ _ hi,
          abstractStateOf_node, state1_node]
      cases args.st.nodes[i]! <;> simp [interpretNodeHelper]

theorem view_commit_deadline_idempotent_aux
    (dl0 : Option Time) (wk : Option Time) (stable : Bool) (time : Time)
    (delay : Time) (delivered' : Bool) (pstable' : Bool)
    (dsend : Option ViewValue) (newsend : Bool) :
    let d := AbstractEphemeralLog.nextDeadline dl0 wk stable time delay
      delivered' pstable' dsend newsend
    AbstractLogView.nextDeadline dl0 d stable time delay delivered' pstable'
      dsend newsend = d := by
  intro d
  by_cases ha : delivered' = true
  · simp
        [d, AbstractEphemeralLog.nextDeadline, AbstractLogView.nextDeadline, ha]
  have ha' : delivered' = false := by simpa using ha
  by_cases h2 : dsend.isSome = true ∧ dl0.isSome = true ∧ pstable' = true
  · obtain ⟨hds, hdl, hp⟩ := h2
    obtain ⟨d0, rfl⟩ := Option.isSome_iff_exists.mp hdl
    simp only [d, AbstractEphemeralLog.nextDeadline,
      AbstractLogView.nextDeadline, ha', hds, hp,
      Option.isSome_some, Bool.and_self, Bool.false_eq_true, ite_false,
        ite_true, true_and,
      and_self, Option.get!_some]
    unfold Time at *
    rcases wk with _ | w0 <;>
      simp only [Option.isSome_none, Option.isSome_some, Option.get!_some,
                        Bool.false_eq_true,
        false_and, true_and, ite_false, Option.some.injEq] <;>
      split_ifs <;> rfl
  have h2' : (dsend.isSome && dl0.isSome && pstable') = false := by
    simpa [Bool.and_eq_true] using h2
  by_cases h3 : stable = true ∧ pstable' = true ∧ newsend = true
  · obtain ⟨hs, hp, hn⟩ := h3
    subst hs hp hn
    have hdd : ¬ (dsend.isSome = true ∧ dl0.isSome = true) :=
        fun h => h2 ⟨h.1, h.2, rfl⟩
    have hdd' : (dsend.isSome && dl0.isSome) =
        false := by simpa [Bool.and_eq_true] using hdd
    simp only [d, AbstractEphemeralLog.nextDeadline,
      AbstractLogView.nextDeadline, ha',
      Bool.false_eq_true, ite_false, ite_true, Bool.and_self, Bool.and_true,
        hdd, hdd', and_true,
      and_self]
    split_ifs <;>
      (try simp only [AbstractLogView.ValidAcquireCommitDeadline,
        AbstractEphemeralLog.ValidAcquireDeadline, Option.isSome_some,
          Option.get!_some,
        true_and, Option.some.injEq] at *); unfold Time at *; omega
  have h3' : (stable && pstable' && newsend) = false := by
    simpa [Bool.and_eq_true] using h3
  by_cases h4 : dsend.isNone = true ∧ ¬ newsend = true
  · obtain ⟨hds, hn⟩ := h4
    simp only [Bool.not_eq_true] at hn
    subst hn
    rw [Option.isNone_iff_eq_none] at hds
    subst hds
    simp [d, AbstractEphemeralLog.nextDeadline,
        AbstractLogView.nextDeadline, ha']
  have h4' :
      (dsend.isNone && !newsend) = false := by simpa [Bool.and_eq_true] using h4
  simp only [d, AbstractEphemeralLog.nextDeadline, AbstractLogView.nextDeadline,
    ha', h2, h3, h4, h2', h3', h4', Bool.false_eq_true, ite_false]
  rcases wk with _ | w0
  · simp
  · simp only [Option.isSome_some, ite_true]
    generalize ht0 :
        (if AbstractEphemeralLog.ValidAcquireDeadline (some w0) time delay then
      (some w0).get! else time) = t0
    have hb : time ≤ t0 + 1 ∧ t0 ≤ time + delay + delay + delay + delay +
        delay + 6 := by
      rw [← ht0]
      split_ifs with h
      · simp only [AbstractEphemeralLog.ValidAcquireDeadline,
          Option.isSome_some, Option.get!_some, true_and] at h ⊢
        exact h
      · unfold Time at *; omega
    unfold Time at *
    rcases dl0 with _ | d0
    · simp only [Option.isSome_none, Bool.false_eq_true, false_and, ite_false,
        Option.isSome_some,
        ite_true, Option.get!_some, AbstractLogView.ValidAcquireCommitDeadline,
          hb,
        and_self]
    · by_cases hlt : d0 < t0
      · simp only [Option.isSome_some, Option.get!_some,
          true_and, hlt, ite_true, AbstractLogView.ValidAcquireCommitDeadline]
        split_ifs with hv
        · rfl
        · rfl
        · rfl
        · refine absurd ⟨?_, ?_⟩ hv
          · show @LE.le Nat _ time (d0 + 1); omega
          · show @LE.le Nat _ d0
                (time + delay + delay + delay + delay + delay + 6); omega
      · simp only [Option.isSome_some, Option.get!_some, true_and, hlt,
          ite_false, ite_true,
          AbstractLogView.ValidAcquireCommitDeadline, hb, and_self]

theorem logCommit_deadline_field {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)

    (h1 : InvarAt args.st)
    (h2 : QueryValidity args)
    (h3 : match args.tr.base with
      | .local_ dest _ _ => dest < args.st.nodes.length ∧
          args.st.nodes[dest]!.isSome = true
      | .global _ => True) :

    (next args).extra.first.deadline = (abstractNextExtra args).cdeadline := by
  have hcs := logCommit_stable_field args h1.1 h2 h3
  have hcd0 : (abstractStateOf args).extra.cdeadline =
      args.st.extra.first.deadline := rfl
  have hwit : (abstractTransitionOf args).abs.cdeadline =
      (next args).extra.first.deadline := rfl
  have hs1 : (AbstractProtocol2ViewChange.state1 args.st).extra =
      args.st.extra.first := rfl
  simp only [abstractNextExtra, AbstractLogView.nextExtra] at hcs ⊢
  rw [← hcs]
  rcases hbase : args.tr.base with g | ⟨dest, ctx, l⟩
  · have hab : (abstractTransitionOf args).base = .global g := hbase
    simp only [hab, hcd0, not_false_eq_true, true_or, ite_true]
    have ht1 := transition1_global args g hbase
    have hG := el_nextExtraGlobal args.pcall0.first args.crypto
      (SumCodec2View.codec1 args.codec)
      (AbstractProtocol2ViewChange.state1 args.st)
      (AbstractProtocol2ViewChange.transition1 args.codec
        (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
            (Nonce := Nonce)).ctx0 args.st
        (restrictedTransition args)) g ht1
    rcases (next_global args g hbase).2.2 with h | h
    · rw [h]
    · rw [h, hG.1, hs1]
  · have hab : (abstractTransitionOf args).base = .local_ dest ctx l := hbase
    have hv : dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true := by simpa [hbase] using h3
    have hl2 :
        match args.tr.base with | .local_ _ _ _ =>
                                   True | .global _ => False := by
      simp [hbase]
    have hv2 : match args.tr.base with
        | .local_ dest _ _ => dest < args.st.nodes.length ∧
                               args.st.nodes[dest]!.isSome = true
        | .global _ => False := by simpa [hbase] using hv
    have hES := (entryStepped_agree_aux args h2 hl2 hv2).2
    have hDA := deliveredAfter_agrees_aux args h2 hl2 hv2
    have hHS := send_guards_agree_aux args h1.1 h2 dest ctx l hbase hv
    have hLO := leaderOk_agree args h1.1
    have hNE := next_eb_honest args dest ctx l hbase hv
    obtain ⟨c1, l1, e, hu⟩ :=
        transition1_honest_base args h2 dest ctx l hbase hv
    simp only [hab, hcd0, not_true_eq_false, false_or]
    simp only [hbase] at hES
    by_cases hst : AbstractLogView.EntryStepped
        (interpretPrivateCall args.pcall0 args.codec)
        (abstractStateOf args).extra (.local_ dest ctx l)
    · rw [ite_eq_right (not_not.mpr hst)]
      have hd : (next args).extra.first.deadline =
          AbstractEphemeralLog.nextCommitDeadline
          (args.pcall0.first (SumCodec2View.codec1 args.codec)) args.crypto
            (SumCodec2View.codec1 args.codec)
          (AbstractProtocol2ViewChange.state1 args.st)
          (AbstractProtocol2ViewChange.transition1 args.codec
            (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
                (Nonce := Nonce)).ctx0 args.st
            (restrictedTransition args)) (next args).extra.first.pstable := by
        conv_lhs => rw [hNE]
        rw [el_nextExtra_deadline_local _ _ _ _ _ dest c1 l1 e, ← hNE,
          ite_eq_right (not_not.mpr (e ▸ hES.mp hst))]
      have hDS : AbstractLogView.deliverySend (abstractStateOf args) =
          AbstractEphemeralLog.deliverySend
            (AbstractProtocol2ViewChange.state1 args.st) := by
        simp only [AbstractLogView.deliverySend,
            AbstractEphemeralLog.deliverySend, hLO]
        rfl
      conv_lhs => rw [hd]
      unfold AbstractLogView.nextCommitDeadline
      rw [hwit, hd, hDS]
      unfold AbstractEphemeralLog.nextCommitDeadline
      simp only [hDA, hHS]
      exact (view_commit_deadline_idempotent_aux _ _ _ _ _ _ _ _ _).symm
    · rw [ite_eq_left hst, hNE, el_nextExtra_deadline_local _ _ _ _
        _ dest c1 l1 e, ite_eq_left (fun h => hst (hES.mpr h))]
      rfl

theorem vc_nextNodeLocal_timer {Private Message Nonce : Type}
    (vv : AbstractViewChangeVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractViewChangeVote.StateProxy Private)
    (tr : AbstractViewChangeVote.Transition Private Nonce) (B D : Nat)
    (h : if st.node.vproof.isSome then
        B < st.node.start + D else B < st.node.time + D) :
    let n' := AbstractViewChangeVote.nextNodeLocal vv crypto codec st tr
    if n'.vproof.isSome then B < n'.start + D else B < n'.time + D := by
  intro n'
  suffices F : st.node.time ≤ n'.time ∧
      ((n'.vproof.isSome = st.node.vproof.isSome ∧ n'.start = st.node.start) ∨
       (st.node.vproof = none ∧ n'.start = st.node.time ∧ n'.time =
           st.node.time)) by
    rcases F with ⟨ht, ⟨hv, hs⟩ | ⟨hv, hs, ht'⟩⟩
    all_goals unfold Time at ht
    · rw [hv, hs]; split_ifs at h ⊢ <;> omega
    · simp only [hv, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
      rw [hs, ht']; split_ifs <;> omega
  obtain ⟨base, abs⟩ := tr
  have key : n' = AbstractViewChangeVote.nextNodeLocal vv crypto codec st
      ⟨base, abs⟩ := rfl
  rw [key]
  unfold AbstractViewChangeVote.nextNodeLocal
  cases base with
  | global g =>
    simp only [AbstractViewChangeVote.InterruptWakeOk,
      AbstractViewChangeVote.TimeoutOk, ↓reduceIte, le_refl, and_self, true_or]
  | local_ dest ctx l =>
    cases l with
    | interrupt =>
      simp only [AbstractViewChangeVote.TimeoutOk, ↓reduceIte]
      split_ifs with hw
      · obtain ⟨-, hn, -⟩ := hw
        simp only [Option.isNone_iff_eq_none] at hn
        split
        · exact ⟨le_rfl, .inr ⟨hn, rfl, rfl⟩⟩
        · exact ⟨le_rfl, .inl ⟨rfl, rfl⟩⟩
      · exact ⟨le_rfl, .inl ⟨rfl, rfl⟩⟩
    | timeout t =>
      simp only [AbstractViewChangeVote.InterruptWakeOk, false_and, ↓reduceIte,
        apply_ite AbstractViewChangeVote.Node.vproof,
        apply_ite AbstractViewChangeVote.Node.start,
          apply_ite AbstractViewChangeVote.Node.time,
        ite_self, and_self, true_or, and_true]
      split_ifs <;> unfold Time at * <;> omega
    | message cr src msg ps =>
      simp only [AbstractViewChangeVote.InterruptWakeOk,
        AbstractViewChangeVote.TimeoutOk,
        false_and, ↓reduceIte, EnumeratedNetwork.transitionEvent,
        apply_ite AbstractViewChangeVote.Node.vproof,
          apply_ite AbstractViewChangeVote.Node.start,
        apply_ite AbstractViewChangeVote.Node.time, ite_self, le_refl,
          true_and, and_true]
      cases hv : st.node.vproof <;>
        simp only [Option.isSome_none, Option.isSome_some, Option.isNone_none,
          Option.isNone_some, Bool.false_eq_true, ↓reduceIte, ite_self] <;>
        (try split_ifs) <;> simp

theorem next_node_timer {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (dest : Nat) (ctx : LogViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l)
    (i : Nat) (n : Node) (hn : args.st.nodes[i]! = some n) (B D : Nat)
    (h : if n.second.vproof.isSome then
        B < n.second.start + D else B < n.second.time + D) :
    ∃ n', (next args).nodes[i]! = some n' ∧
      (if n'.second.vproof.isSome then
          B < n'.second.start + D else B < n'.second.time + D) := by
  by_cases hi : i = dest
  · subst hi
    obtain ⟨c2, l2, -, hd⟩ := next_dest args i ctx l hb n hn
    exact ⟨_, hd, vc_nextNodeLocal_timer _ _ _ _ _ B D h⟩
  · exact ⟨n, by rw [next_other args dest ctx l hb i hi, hn], h⟩

theorem commit_before_timeout_step {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (dest : Nat) (ctx : LogViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (hpre : ∀ i : Nat, i < args.st.nodes.length → ∀ n : Node,
      args.st.nodes[i]! = some n →
      let duration :=
        ProtocolDefinitions.duration args.st.extra.second.params.duration0
        args.st.nodes.length args.st.extra.second.params.view
      if n.second.vproof.isSome then (next args).extra.first.deadline.get! <
                                      n.second.start + duration
      else (next args).extra.first.deadline.get! < n.second.time + duration) :
    AllNodesCommitBeforeTimeout (next args).extra (next args).nodes := by
  obtain ⟨hlen, -, -, -⟩ := step_nodes args dest ctx l hb hv
  have hpar := (extra_params_step args).2
  rintro i ⟨hi, hs, -⟩
  rw [hlen] at hi ⊢
  rw [hpar]
  have hs0 : args.st.nodes[i]!.isSome = true := by
    by_cases hid : i = dest
    · subst hid; exact hv.2
    · rw [next_other args dest ctx l hb i hid] at hs; exact hs
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs0
  obtain ⟨n', hn', hb'⟩ :=
      next_node_timer args dest ctx l hb i n hn _ _ (hpre i hi n hn)
  rw [hn']
  exact hb'

theorem el_deliveredAfter_iff {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (dest : Nat) (ctx : LogViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true) :
    AbstractEphemeralLog.DeliveredAfter
        (args.pcall0.first (SumCodec2View.codec1 args.codec)) args.crypto
        (SumCodec2View.codec1 args.codec)
        (AbstractProtocol2ViewChange.state1 args.st)
        (AbstractProtocol2ViewChange.transition1 args.codec
          (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
              (Nonce := Nonce)).ctx0 args.st
          (restrictedTransition args)) ↔
      AllCommitDelivered (next args).nodes := by
  obtain ⟨c1, l1, ht1⟩ := transition1_local args dest ctx l hb
  obtain ⟨hlen, hoth, hds, heb⟩ := step_nodes args dest ctx l hb hv
  have h1 := state1_honest args.st dest hv
  have hl1 : (AbstractProtocol2ViewChange.state1 args.st).nodes.length =
      args.st.nodes.length := state1_nodes_length args.st
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hv.2
  have hn1 : (AbstractProtocol2ViewChange.state1 args.st).nodes[dest]! =
      some n.first := by rw [state1_node, hn]; rfl
  rw [AbstractEphemeralLog.deliveredAfter_old]
  rw [ht1]
  simp only [h1, and_self, ↓reduceIte]
  rw [hn1, Option.get!_some]
  rw [hn, Option.get!_some] at heb
  simp only [AbstractEphemeralLog.allNodesCommitted_iff,
    AllCommitDelivered, List.length_set, hl1, hlen]
  constructor
  · rintro h i ⟨hi, hs⟩
    have := h i
    by_cases hid : i = dest
    · subst hid
      rw [List.getElem!_set_self _ _ _ (by rw [hl1]; exact hi)] at this
      have hx := this ⟨hi, rfl⟩
      rw [heb]
      exact hx
    · rw [getElem!_set_ne _ _ _ _ hid, state1_node] at this
      rw [hoth i ⟨hi, hid⟩] at hs ⊢
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hs
      rw [hm] at this ⊢
      exact this ⟨hi, rfl⟩
  · rintro h i ⟨hi, hs⟩
    by_cases hid : i = dest
    · subst hid
      rw [List.getElem!_set_self _ _ _ (by rw [hl1]; exact hi)]
      have := h i ⟨hi, hds⟩
      rw [heb] at this
      exact this
    · rw [getElem!_set_ne _ _ _ _ hid, state1_node] at hs ⊢
      have := h i ⟨hi, by rw [hoth i ⟨hi, hid⟩]; simpa using hs⟩
      rw [hoth i ⟨hi, hid⟩] at this
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp
          (by simpa using hs : args.st.nodes[i]!.isSome = true)
      rw [hm] at this ⊢
      exact this

theorem log_committing_proposal {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : InvarAt args.st) (h2 : QueryValidity args)
    (dest : Nat) (ctx : LogViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (hst : args.st.stable = true)
    (hcst' : (abstractNextExtra args).cstable = true)
    (hsn : args.st.extra.first.send.isNone = true)
    (hss : (abstractNextExtra args).send.isSome = true)
    (hsp : (abstractNextExtra args).send.get!.2.isSome = true)
    (hdel : AbstractLogView.DelayOk args.st.delay
      (ProtocolDefinitions.duration args.st.extra.second.params.duration0
        args.st.nodes.length args.st.extra.second.params.view))
    (hsync : AbstractLogView.NodesSynchronized args.st.time args.st.delay
      (abstractStateOf args).nodes) : InterpretCommitting (next args) := by
  by_cases hdl : AllCommitDelivered (next args).nodes
  · exact Or.inl hdl
  right
  have hpv : ParamsViewsAgree args.st := h1.1
  have hsend := log_send_field args hpv h2 (by rw [hb]; exact hv)
  have hcst := logCommit_stable_field args hpv h2 (by rw [hb]; exact hv)
  have hhon : AbstractLogView.HonestSendTransitionOk (abstractStateOf args)
      (abstractTransitionOf args) := by
    by_contra hH
    have e : (abstractNextExtra args).send =
        AbstractLogView.nextSend (abstractStateOf args)
          (abstractTransitionOf args) := rfl
    have hsn' : (abstractStateOf args).extra.send = none := by
      show args.st.extra.first.send = none
      simpa [Option.isNone_iff_eq_none] using hsn
    unfold AbstractLogView.nextSend at e
    simp only [hsn', Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hH]
        at e
    split_ifs at e
    · rw [e] at hsp; split at hsp
      · simp at hsp
      · exact absurd hsp (by decide)
    · rw [e] at hss; simp at hss
  have hel := (send_guards_agree_aux args hpv h2 dest ctx l hb hv).mp hhon
  obtain ⟨c1, l1, ht1, hu⟩ := transition1_honest_base args h2 dest ctx l hb hv
  have hint : l1 = .interrupt := by
    have := hel
    unfold AbstractEphemeralLog.HonestSendTransitionOk at this
    rw [ht1] at this
    cases l1 with
    | interrupt => rfl
    | timeout t => exact this.1.elim
    | message cr src msg ps => exact this.1.elim
  have hES : AbstractEphemeralLog.EntryStepped
      (args.pcall0.first (SumCodec2View.codec1 args.codec))
      (AbstractProtocol2ViewChange.state1 args.st).extra
      (AbstractProtocol2ViewChange.transition1 args.codec
        (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
            (Nonce := Nonce)).ctx0 args.st
        (restrictedTransition args)).base := by
    rw [ht1, hint]; exact Or.inl trivial
  have heb := next_eb_honest args dest ctx l hb hv
  simp only at heb
  have hps : (next args).extra.first.pstable = true := by rw [hcst]; exact hcst'
  have hdeq := el_nextExtra_deadline_local args.pcall0.first args.crypto
    (SumCodec2View.codec1 args.codec)
    (AbstractProtocol2ViewChange.state1 args.st) _ dest c1 l1 ht1
  rw [← heb] at hdeq
  simp only [hES, not_true_eq_false, ↓reduceIte, hps] at hdeq
  have hdel' := mt (el_deliveredAfter_iff args dest ctx l hb hv).mp hdl
  have hds : AbstractEphemeralLog.deliverySend
      (AbstractProtocol2ViewChange.state1 args.st) = none := by
    unfold AbstractEphemeralLog.deliverySend
    have : (AbstractProtocol2ViewChange.state1 args.st).extra.send = none := by
      show args.st.extra.first.send = none
      simpa [Option.isNone_iff_eq_none] using hsn
    simp [this]
  have hst1 : (AbstractProtocol2ViewChange.state1 args.st).stable = true := hst
  simp only [AbstractEphemeralLog.nextCommitDeadline,
    AbstractEphemeralLog.nextDeadline, hdel',
    decide_false, hds, hst1, hel, decide_true, Option.isSome_none,
      Bool.false_eq_true,
    false_and, ↓reduceIte, and_self] at hdeq
  have hdb : (next args).extra.first.deadline.get! ≤ args.st.time +
      args.st.delay + args.st.delay +
      args.st.delay + args.st.delay + args.st.delay + 6 := by
    rw [hdeq, Option.get!_some]
    split_ifs with hva
    · exact hva.2.2
    · show args.st.time ≤ _
      unfold Time at *
      omega
  refine
      ⟨hps, by rw [hsend]; exact hss, by
                rw [hsend]; exact hsp, by rw [hdeq]; rfl, ?_⟩
  apply commit_before_timeout_step args dest ctx l hb hv
  intro i hi n hn
  have hsy := (AbstractLogView.nodeSynchronizedAt_iff _ _ _ _).1 (hsync i)
    ⟨by rw [abstractStateOf_nodes_length]; exact hi,
    by rw [abstractStateOf_node, hn]; rfl⟩
  rw [abstractStateOf_node, hn] at hsy
  simp only [Option.get!_some, Option.map_some, interpretNodeHelper] at hsy
  simp only [AbstractLogView.DelayOk, AbstractLogView.delayLowerBound,
    AbstractLogView.synchronizationTolerance] at hdel hsy
  simp only
  have hdb' : @LE.le Nat _ (next args).extra.first.deadline.get!
      (args.st.time + args.st.delay +
      args.st.delay + args.st.delay + args.st.delay + args.st.delay + 6) := hdb
  have hdel' : @LT.lt Nat _
      (args.st.delay + args.st.delay + args.st.delay + args.st.delay +
      args.st.delay + 6 +
        (args.st.delay + args.st.delay + args.st.delay + args.st.delay + 1 + 1 +
      1 + 1) +
        1) (ProtocolDefinitions.duration args.st.extra.second.params.duration0
        args.st.nodes.length args.st.extra.second.params.view) := hdel
  by_cases hp : n.second.vproof.isSome = true
  · simp only [hp, ↓reduceIte] at hsy ⊢
    have e1 : @LE.le Nat _ args.st.time
      (n.second.start + (args.st.delay + args.st.delay +
      args.st.delay + args.st.delay + 1 + 1 + 1 + 1)) := hsy
    show @LT.lt Nat _ _ _
    omega
  · simp only [hp, ↓reduceIte, Bool.false_eq_true] at hsy ⊢
    have e1 : @LE.le Nat _ args.st.time
      (n.second.time + (args.st.delay + args.st.delay +
      args.st.delay + args.st.delay + 1 + 1 + 1 + 1)) := hsy
    show @LT.lt Nat _ _ _
    omega

theorem log_committing_carry {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (h1 : InvarAt args.st) (h2 : QueryValidity args)
    (dest : Nat) (ctx : LogViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (hst : args.st.stable = true) (hcm : InterpretCommitting args.st)
    (hok : InterpretContextOkDeadline args.st) :
    InterpretCommitting (next args) := by
  obtain ⟨q, hq, hqv, hr⟩ := honestQuery args h2 dest ctx l hb hv
  have ht1e := (transition1_honest args dest ctx l q hv hr).1
  obtain ⟨l1, el1⟩ :=
    lockstep1_local args.codec dest (LogViewImplementation.context args.codec
    (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q ctx) l
  have ht1 : (AbstractProtocol2ViewChange.transition1 args.codec
      (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
          (Nonce := Nonce)).ctx0 args.st
      (restrictedTransition args)).base =
        .local_ dest (LogViewImplementation.context args.codec
        (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q
          ctx).first l1 := by
    rw [ht1e, el1]
  set c1 := (LogViewImplementation.context args.codec
        (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q
          ctx).first with hc1
  obtain ⟨hlen, hoth, hds, hebn⟩ := step_nodes args dest ctx l hb hv
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hv.2
  rcases hcm with hdel0 | hatc
  ·
    left
    rintro i ⟨hi, hs⟩
    rw [hlen] at hi
    by_cases hid : i = dest
    · subst hid
      rw [hebn, hn, Option.get!_some]
      have hc0 : n.first.ccert.isSome = true := by
        have := hdel0 i ⟨hi, by rw [hn]; rfl⟩
        rwa [hn, Option.get!_some] at this
      unfold AbstractEphemeralLog.nextNodeLocal
      rw [ht1]
      simp only [↓reduceIte, hc0]
    · rw [hoth i ⟨hi, hid⟩] at hs ⊢
      exact hdel0 i ⟨hi, hs⟩
  · by_cases hdl : AllCommitDelivered (next args).nodes
    · exact Or.inl hdl
    right
    obtain ⟨hps0, hss0, hsp0, hdl0, hall0⟩ := hatc
    have hdl0' := hok hdl0
    have hnt : NoNodesTimedOut args.st := by
      rintro i ⟨hi, hs, hvp, hlt⟩
      have := hall0 i ⟨hi, hs, hdl0⟩
      simp only [hvp, ↓reduceIte] at this
      have e1 : @LT.lt Nat _ args.st.extra.first.deadline.get!
        (args.st.nodes[i]!.get!.second.start +
        ProtocolDefinitions.duration args.st.extra.second.params.duration0
          args.st.nodes.length args.st.extra.second.params.view) := this
      have e2 : @LT.lt Nat _ (args.st.nodes[i]!.get!.second.start +
        ProtocolDefinitions.duration args.st.extra.second.params.duration0
          args.st.nodes.length
          args.st.extra.second.params.view) args.st.time := hlt
      have e3 :
          @LE.le Nat _ args.st.time (args.st.extra.first.deadline.get! + 1) :=
          hdl0'
      omega
    have hvsn := h1.2.2.1 hnt dest hv
    have hto : c1.checkTimedOut () = false := by
      show q.second.checkTimedOut () = false
      rw [query_timed_out args dest q hv hqv]
      simpa [Option.isNone_iff_eq_none] using hvsn
    have heb := next_eb_honest args dest ctx l hb hv
    simp only at heb
    have hst1 : (AbstractProtocol2ViewChange.state1 args.st).stable = true :=
        hst
    have hps1 : (AbstractProtocol2ViewChange.state1 args.st).extra.pstable =
        true := hps0
    have hpsl := el_nextExtra_pstable_local args.pcall0.first args.crypto
      (SumCodec2View.codec1 args.codec)
      (AbstractProtocol2ViewChange.state1 args.st) _ dest c1 l1 ht1
    rw [← heb] at hpsl
    simp only [hps1, hto, and_self, Bool.false_eq_true,
      not_false_eq_true, ↓reduceIte, hst1, Bool.true_or] at hpsl
    have hsend' := eb_send_step args hss0
    have hdeq := el_nextExtra_deadline_local args.pcall0.first args.crypto
      (SumCodec2View.codec1 args.codec)
      (AbstractProtocol2ViewChange.state1 args.st) _ dest c1 l1 ht1
    rw [← heb] at hdeq
    simp only [hpsl] at hdeq
    have hd' : (next args).extra.first.deadline.isSome = true ∧
        @LE.le Nat _ (next args).extra.first.deadline.get!
          args.st.extra.first.deadline.get! := by
      split_ifs at hdeq with hES
      · have hdel' := mt (el_deliveredAfter_iff args dest ctx l hb hv).mp hdl
        have hLO : AbstractEphemeralLog.LeaderOk
            (AbstractProtocol2ViewChange.state1 args.st) := by
          have := h1.2.2.2.1 ⟨hss0, hsp0⟩
          simp only [AbstractEphemeralLog.leaderOk_iff,
            state1_nodes_length, state1_node, Option.isSome_map]
          exact this
        have hdsend : (AbstractEphemeralLog.deliverySend
            (AbstractProtocol2ViewChange.state1 args.st)).isSome = true := by
          unfold AbstractEphemeralLog.deliverySend
          have e : (AbstractProtocol2ViewChange.state1 args.st).extra.send =
              args.st.extra.first.send := rfl
          simp [hLO, e, hss0, hsp0]
        have hdl1 :
            (AbstractProtocol2ViewChange.state1 args.st).extra.deadline.isSome =
            true := hdl0
        simp only [AbstractEphemeralLog.nextCommitDeadline,
          AbstractEphemeralLog.nextDeadline,
          hdel', decide_false, Bool.false_eq_true, ↓reduceIte, hdsend, hdl1,
            and_self] at hdeq
        rw [hdeq]
        refine ⟨rfl, ?_⟩
        rw [Option.get!_some]
        split_ifs with hw
        · exact hw.2.2
        · exact le_refl _
      · rw [hdeq]; exact ⟨hdl0, le_refl _⟩
    refine
        ⟨hpsl, by rw [hsend']; exact hss0, by
                   rw [hsend']; exact hsp0, hd'.1, ?_⟩
    apply commit_before_timeout_step args dest ctx l hb hv
    intro i hi m hm
    have := hall0 i ⟨hi, by rw [hm]; rfl, hdl0⟩
    rw [hm, Option.get!_some] at this
    simp only at this ⊢
    have e0 := hd'.2
    split_ifs at this ⊢
    · have e1 : @LT.lt Nat _ args.st.extra.first.deadline.get! (m.second.start +
        ProtocolDefinitions.duration args.st.extra.second.params.duration0
          args.st.nodes.length args.st.extra.second.params.view) := this
      show @LT.lt Nat _ _ _
      omega
    · have e1 : @LT.lt Nat _ args.st.extra.first.deadline.get! (m.second.time +
        ProtocolDefinitions.duration args.st.extra.second.params.duration0
          args.st.nodes.length args.st.extra.second.params.view) := this
      show @LT.lt Nat _ _ _
      omega

theorem interpretCommitting_congr {P1 P2 : Type} (st st' : State P1 P2)
    (hn : st'.nodes = st.nodes)
    (hp : st'.extra.first.pstable = st.extra.first.pstable)
    (hs : st'.extra.first.send = st.extra.first.send)
    (hd : st'.extra.first.deadline = st.extra.first.deadline)
    (hvc : st'.extra.second.params = st.extra.second.params) :
    InterpretCommitting st' ↔ InterpretCommitting st := by
  simp only [InterpretCommitting, AboutToCommit, AllNodesCommitBeforeTimeout,
    NodeCommitsBeforeTimeout, AllCommitDelivered, hn, hp, hs, hd, hvc]

theorem lv_nextExtra_committing {Private Message Nonce : Type}
    (pcall : Codec.Bytes Message → AbstractLogView.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractLogView.State Private)
    (tr : AbstractLogView.Transition Private Nonce) :
    let X := AbstractLogView.nextExtra (pcall codec) crypto codec st tr
    let duration :=
      ProtocolDefinitions.duration st.extra.params.duration0 st.nodes.length
      st.extra.params.view
    X.committing = decide (
      (st.stable = true ∧ st.extra.cstable = true ∧ X.cstable = true ∧
        (st.extra.send.isNone = true ∧ X.send.isSome = true ∧
            X.send.get!.2.isSome = true) ∧
        AbstractLogView.DelayOk st.delay duration ∧
        AbstractLogView.NodesSynchronized st.time st.delay st.nodes) ∨
      (st.stable = true ∧ st.extra.committing = true) ∨
      tr.abs.committing = true) := by
  intro X duration
  rfl

theorem log_committing_field {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)

    (h1 : InvarAt args.st)
    (h2 : QueryValidity args)
    (h3 : match args.tr.base with
      | .local_ dest _ _ => dest < args.st.nodes.length ∧
          args.st.nodes[dest]!.isSome = true
      | .global _ => True)
    (hok : InterpretContextOkDeadline args.st) :

    (InterpretCommitting (next args) ↔
        (abstractNextExtra args).committing = true) := by
  have hcm : (abstractTransitionOf args).abs.committing =
      decide (InterpretCommitting (next args)) := rfl
  have hform := lv_nextExtra_committing (interpretPrivateCall args.pcall0)
    args.crypto args.codec (abstractStateOf args) (abstractTransitionOf args)
  have hAX : abstractNextExtra args =
    AbstractLogView.nextExtra ((interpretPrivateCall args.pcall0) args.codec)
    args.crypto args.codec (abstractStateOf args) (abstractTransitionOf args) :=
      rfl
  simp only at hform
  rw [hAX, hform, hcm, decide_eq_true_iff]
  rw [← hAX]
  constructor
  · intro h; right; right; simpa using h
  intro hR
  have hatr : (abstractTransitionOf args).base = args.tr.base := rfl
  have hast :
      (abstractStateOf args).extra = interpretExtra args.codec args.st := rfl
  rcases hR with hD1 | hD2 | hD3
  rotate_left
  rotate_left
  · simpa using hD3
  ·
    cases hb : args.tr.base with
    | global g =>
      exfalso
      obtain ⟨-, -, -, ⟨hn, hs, -⟩, -⟩ := hD1
      have : (abstractNextExtra args).send =
          (abstractStateOf args).extra.send := by
        show AbstractLogView.nextSend _ _ = _
        unfold AbstractLogView.nextSend AbstractLogView.HonestSendTransitionOk
          AbstractLogView.MaliciousSendTransitionOk
        rw [hatr, hb]
        simp
      rw [this] at hs
      simp only [Option.isNone_iff_eq_none] at hn
      rw [hn] at hs
      cases hs
    | local_ dest ctx l =>
      have hv : dest < args.st.nodes.length ∧
          args.st.nodes[dest]!.isSome = true := by
        rw [hb] at h3; exact h3
      obtain ⟨hst, -, hcst', ⟨hsn, hss, hsp⟩, hdel, hsync⟩ := hD1
      rw [abstractStateOf_nodes_length] at hdel
      exact log_committing_proposal args h1 h2 dest ctx l hb hv hst
        hcst' hsn hss hsp hdel hsync
  ·
    cases hb : args.tr.base with
    | global g =>
      obtain ⟨-, hc⟩ := hD2
      have hc' : InterpretCommitting args.st := by
        rw [hast] at hc; exact of_decide_eq_true hc
      obtain ⟨hn, hvc, heb⟩ := next_global args g hb
      have ht1 := transition1_global args g hb
      obtain ⟨hdl, hps, hsd⟩ := el_nextExtraGlobal args.pcall0.first args.crypto
        (SumCodec2View.codec1 args.codec)
          (AbstractProtocol2ViewChange.state1 args.st) _ g ht1
      refine (interpretCommitting_congr args.st (next args) hn ?_ ?_ ?_
          (by rw [hvc])).mpr hc'
      · rcases heb with h | h <;> rw [h]; exact hps
      · rcases heb with h | h <;> rw [h]; exact hsd
      · rcases heb with h | h <;> rw [h]; exact hdl
    | local_ dest ctx l =>
      have hv : dest < args.st.nodes.length ∧
          args.st.nodes[dest]!.isSome = true := by
        rw [hb] at h3; exact h3
      obtain ⟨hst, hc⟩ := hD2
      have hc' : InterpretCommitting args.st := by
        rw [hast] at hc; exact of_decide_eq_true hc
      exact log_committing_carry args h1 h2 dest ctx l hb hv hst hc' hok

noncomputable def viewProxy {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) :
    AbstractViewChangeVote.StateProxy P2 :=
  let vx := cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2) (Nonce := Nonce)
  let rtr := restrictedTransition args
  let tr2 := AbstractProtocol2ViewChange.transition2 args.codec
    vx.ctx0 args.st rtr
  let st2 := AbstractProtocol2ViewChange.state2 args.st
  let evt := EnumeratedNetwork.transitionEvent args.crypto tr2.base
  let node := match args.tr.base with
    | .local_ dest _ _ => args.st.nodes[dest]!.get!.second
    | .global _ => default
  AbstractViewChangeVote.proxy
    (applyCodec args.pcall0 args.codec).second st2 evt node

theorem nodesViewChangeSent_semi_interpret {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) (st : State P1 P2) :
    AbstractLogView.nodesViewChangeSent
      (ProofBuilder.semiInterpretNodes interpretNode codec st) =
      nodesViewChangeSent st.nodes := by
  have hl := ProofBuilder.semiInterpretNodes_spec interpretNode codec st
  apply List.ext_getElem
  · simp [AbstractLogView.nodesViewChangeSent, nodesViewChangeSent, hl]
  · intro i h1 h2
    have hi : i < st.nodes.length := by simpa [nodesViewChangeSent] using h2
    simp only [AbstractLogView.nodesViewChangeSent, nodesViewChangeSent,
      Dafny.Seq.getElem_gen, Fin.getElem_fin]
    have e := semiInterpretNodes_getElem! codec st i
    rw [getElem!_pos _ i (by omega), getElem!_pos _ i hi] at e
    rw [e]
    cases st.nodes[i] <;> simp [interpretNodeHelper]

theorem existsSent_aligns {M1 M2 P1 P2 : Type}
    (codec : Codec.Bytes (JoinToView.U2 M1 M2)) (st : State P1 P2) :
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
      interpretNode st
    (AbstractLogView.ExistsViewChangeSent ast.nodes ↔
      AbstractViewChangeVote.ExistsSent
        (AbstractProtocol2ViewChange.nodes2 st.nodes)) := by
  intro ast
  simp only [AbstractLogView.ExistsViewChangeSent,
    AbstractViewChangeVote.ExistsSent, ast,
    ProofBuilder.semiInterpretStateExtra, nodesViewChangeSent_semi_interpret,
    nodesViewChangeSent_nodes2]

theorem majoritySent_aligns (nodes : List (Option Node)) :
    (MajorityViewChangeSent nodes ↔ AbstractViewChangeVote.MajoritySent
        (AbstractProtocol2ViewChange.nodes2 nodes)) :=
  majorityViewChangeSent_nodes2 nodes

theorem lockstep2_ctx {NN M1 M2 C1 C2 : Type}
    (codec : Codec.Bytes (JoinToView.U2 M1 M2))
    (dest : Nat) (c : JoinToView.X2 C1 C2) (l : EnumeratedNetwork.LocalTransition NN) :
    ∃ l2, AbstractProtocol2ViewChange.lockstep2 codec (.local_ dest c l) =
      .local_ dest c.second l2 := by
  cases l with
  | interrupt => exact ⟨_, rfl⟩
  | timeout t => exact ⟨_, rfl⟩
  | message cr src msg presigs =>
    simp only [AbstractProtocol2ViewChange.lockstep2]
    split <;> exact ⟨_, rfl⟩

theorem transition2_honest_ctx {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (dest : Nat) (ctx : LogViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (h : QueryValidity args) :
    let evt := EnumeratedNetwork.transitionEvent args.crypto args.tr.base
    ∃ q : Query, args.qy = some q ∧ AbstractEphemeralLog.QueryValid
        (args.pcall0.first (AbstractProtocol2ViewChange.codec1 args.codec))
        (AbstractProtocol2ViewChange.codec1 args.codec)
        (AbstractProtocol2ViewChange.state1 args.st) dest evt q.first ∧
      AbstractViewChangeVote.QueryValid
        (args.pcall0.second (AbstractProtocol2ViewChange.codec2 args.codec))
        (AbstractProtocol2ViewChange.codec2 args.codec)
        (AbstractProtocol2ViewChange.state2 args.st) dest evt q.second ∧
      ∃ l2, (AbstractProtocol2ViewChange.transition2 args.codec
        (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
            (Nonce := Nonce)).ctx0 args.st
        (restrictedTransition args)).base =
        .local_ dest (LogViewImplementation.viewChangeContext q ctx evt)
          l2 := by
  intro evt
  obtain ⟨q, hq, hEL, hVC, hr⟩ := queryValidity_local args dest ctx l hb hv h
  obtain ⟨l2, hl2⟩ := lockstep2_ctx args.codec dest
    (LogViewImplementation.context args.codec evt q ctx) l
  refine ⟨q, hq, hEL, hVC, l2, ?_⟩
  rw [transition2_honest args.codec _ args.st _ dest _ l hr hv, hl2]
  rfl

theorem enter_view_check_aligns {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)

    (h1 : QueryValidity args)
    (h2 : match args.tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h3 : match args.tr.base with
      | .local_ dest _ _ => dest < args.st.nodes.length ∧
          args.st.nodes[dest]!.isSome = true
      | .global _ => False) :

    let vx :=
        cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2) (Nonce := Nonce)
    let pcall := applyCodec args.pcall0 args.codec
    let tr2 :=
      AbstractProtocol2ViewChange.transition2 args.codec vx.ctx0 args.st
      (restrictedTransition args)
    match args.tr.base, tr2.base with
    | .local_ _ ctx _, .local_ _ ctx2 _ =>
      let ccheck := checkPrepareCertificate args.st.extra.second.params.view
        args.st.extra.first.priv
        pcall.first.certx ctx.checkEarlierPrepareCertificate
      AbstractViewChangeVote.CheckPrepareCertificateEquivalence
          ctx2.checkPrepareCertificate ccheck
    | _, _ => True := by
  intro vx pcall tr2
  cases hb : args.tr.base with
  | global g => rw [hb] at h2; exact h2.elim
  | local_ dest ctx l =>
    rw [hb] at h3
    obtain ⟨q, -, hEL, hVC, l2, ht2⟩ :=
        transition2_honest_ctx args dest ctx l hb h3 h1
    have ht2' : tr2.base = _ := ht2
    rw [ht2']
    have hloc := hEL.1
    have hview := hVC.1
    simp only [AbstractEphemeralLog.CheckPrepareCertificateLocalizes,
      AbstractProtocol2ViewChange.state1,
        AbstractProtocol2ViewChange.state2] at hloc hview
    intro cert
    simp only [AbstractViewChangeVote.CheckPrepareCertificateEquivalenceAt,
      LogViewImplementation.viewChangeContext,
        LogViewImplementation.checkCertificate,
      checkPrepareCertificate, hview, pcall, applyCodec]
    split_ifs
    · exact hloc cert
    · rfl

theorem viewChangeContext_valid {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)

    (h1 : QueryValidity args)
    (h2 : match args.tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h3 : match args.tr.base with
      | .local_ dest _ _ => dest < args.st.nodes.length ∧
          args.st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h4 : AbstractValidContextNodes args) :

    let vx :=
        cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2) (Nonce := Nonce)
    let tr2 :=
      AbstractProtocol2ViewChange.transition2 args.codec vx.ctx0 args.st
      (restrictedTransition args)
    match tr2.base with
    | .local_ _ ctx2 _ =>
      AbstractViewChangeVote.ValidContext
        (AbstractProtocol2ViewChange.nodes2 args.st.nodes)
        ctx2.checkPrepareCertificate ctx2.checkViewProof
    | .global _ => True := by
  intro vx tr2
  have hal := enter_view_check_aligns args h1 h2 h3
  cases hb : args.tr.base with
  | global g => rw [hb] at h2; exact h2.elim
  | local_ dest ctx l =>
    rw [hb] at h3
    obtain ⟨q, -, -, -, l2, ht2⟩ :=
        transition2_honest_ctx args dest ctx l hb h3 h1
    have ht2' : tr2.base = _ := ht2
    simp only at hal
    rw [hb, ht2'] at hal
    rw [ht2']
    simp only [AbstractValidContextNodes, hb,
      AbstractLogView.validContextNodes_iff,
      ProofBuilder.semiInterpretStateExtra] at h4
    refine (AbstractViewChangeVote.validContext_iff _ _ _).2 ?_
    intro id ⟨hid, hsome⟩
    have hl2 := AbstractProtocol2ViewChange.nodes2_spec args.st.nodes
    have hid' : id < args.st.nodes.length := by rw [hl2]; exact hid
    have hs : args.st.nodes[id]!.isSome = true := by
      rw [nodes2_getElem!, Option.isSome_map] at hsome; exact hsome
    have hl :=
        ProofBuilder.semiInterpretNodes_spec interpretNode args.codec args.st
    have hn := h4 id
        ⟨by rw [hl]; exact hid', by
             rw [semiInterpretNodes_getElem!, Option.isSome_map]; exact hs⟩
    rw [semiInterpretNodes_getElem!] at hn
    rw [nodes2_getElem!]
    obtain ⟨node, hnode⟩ := Option.isSome_iff_exists.mp hs
    rw [hnode] at hn ⊢
    simp only [Option.map_some, Option.get!_some,
      AbstractLogView.ValidContextNodeAt, interpretNodeHelper] at hn ⊢
    obtain ⟨-, hvp, hcert⟩ := hn
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [LogViewImplementation.viewChangeContext,
        LogViewAPI.checkViewProof, RuntimeLibrary.futureOptionBool]
      exact hvp h
    · have hc := hcert (by simp [h])
      have he := hal node.second.send.get!.get!.1
      simp only [AbstractViewChangeVote.CheckPrepareCertificateEquivalenceAt]
          at he
      rw [he]
      simp only [h, and_self, ↓reduceIte, Option.get!_some,
        AbstractLogView.checkCertificate,
        interpretPrivateCall, applyCodec, interpretPrivate,
          interpretExtra] at hc
      simp only [checkPrepareCertificate, applyCodec]
      split_ifs at hc ⊢ <;> simpa using hc

theorem perturb_aligns {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)

    (h1 : match args.tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h2 : match args.tr.base with
      | .local_ dest _ _ => dest < args.st.nodes.length ∧
          args.st.nodes[dest]!.isSome = true
      | .global _ => False) :

    let vx :=
        cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2) (Nonce := Nonce)
    let tr2 :=
      AbstractProtocol2ViewChange.transition2 args.codec vx.ctx0 args.st
      (restrictedTransition args)
    AbstractViewChangeVote.PerturbProtocolStable
        (applyCodec args.pcall0 args.codec).second args.crypto
        (AbstractProtocol2ViewChange.codec2 args.codec) (viewProxy args) tr2
      → AbstractLogView.PerturbViewProtocolStable (abstractStateOf args)
        (abstractTransitionOf args) := by
  intro vx tr2 hP
  cases hb : args.tr.base with
  | global g => rw [hb] at h1; exact h1.elim
  | local_ dest ctx l =>
    rw [hb] at h2
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h2.2
    obtain ⟨c, hr⟩ := restrictedTransition_local args dest ctx l hb
    have ht2 : tr2.base = AbstractProtocol2ViewChange.lockstep2 args.codec
        (.local_ dest c l) :=
      transition2_honest args.codec _ args.st _ dest c l hr h2
    obtain ⟨c2, l2, ht2', hd⟩ := next_dest args dest ctx l hb n hn
    have hVP : viewProxy args = AbstractViewChangeVote.proxy
          (args.pcall0.second (AbstractProtocol2ViewChange.codec2 args.codec))
        (AbstractProtocol2ViewChange.state2 args.st)
        (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest c2 l2))
          n.second := by
      have e : (AbstractProtocol2ViewChange.transition2 args.codec
        (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
            (Nonce := Nonce)).ctx0 args.st
        (restrictedTransition args)).base = .local_ dest c2 l2 := ht2'
      simp only [viewProxy, e, hb, hn]
      rfl
    have hatr : (abstractTransitionOf args).base = .local_ dest ctx l := hb
    have hA := abstractStateOf_honest args dest h2
    have hAn : (abstractStateOf args).nodes[dest]!.get! =
        interpretNodeHelper n := by
      rw [abstractStateOf_node_get args dest h2.2, hn]; rfl
    rw [hVP] at hP
    have e2 : tr2.base = .local_ dest c2 l2 := ht2'
    have ht2'' := e2
    rw [ht2] at ht2''
    unfold AbstractLogView.PerturbViewProtocolStable
    rw [AbstractLogView.nodeFirstSendOk_old,
        AbstractLogView.nodeEarlySendOk_old]
    rw [hatr]
    simp only [AbstractViewChangeVote.PerturbProtocolStable,
      AbstractViewChangeVote.NodeFirstSendOk,
      AbstractViewChangeVote.TimeoutOk, e2] at hP
    cases l with
    | interrupt =>
      simp [AbstractProtocol2ViewChange.lockstep2] at ht2''
      obtain ⟨rfl, rfl⟩ := ht2''
      simp at hP
    | timeout t =>
      simp [AbstractProtocol2ViewChange.lockstep2] at ht2''
      obtain ⟨rfl, rfl⟩ := ht2''
      simp only [EnumeratedNetwork.transitionEvent] at hP
      left
      simp only [AbstractViewChangeVote.proxy,
          AbstractProtocol2ViewChange.state2, or_false] at hP
      obtain ⟨⟨htl, htt⟩, hsend, hdur, hvp⟩ := hP
      have hvp' : n.second.vproof.isNone = false := by
        cases h : n.second.vproof <;> simp_all
      have hgt : t > n.second.time := htl
      simp only [hvp', hgt, Bool.false_eq_true, ↓reduceIte] at hdur
      have hl2 := AbstractProtocol2ViewChange.nodes2_spec args.st.nodes
      refine ⟨hA.1, hA.2, ?_⟩
      simp only [hAn, interpretNodeHelper, abstractStateOf_nodes_length]
      simp only [abstractStateOf, ProofBuilder.semiInterpretStateExtra,
          interpretExtra]
      refine ⟨by simpa using hsend, hvp, ?_, htl, htt⟩
      rw [hl2]
      exact hdur
    | message cr src msg ps =>
      cases hdec : args.codec.dec msg with
      | none =>
        simp [AbstractProtocol2ViewChange.lockstep2, hdec] at ht2''
        obtain ⟨rfl, rfl⟩ := ht2''
        simp at hP
      | some m =>
        cases m with
        | first b =>
          simp [AbstractProtocol2ViewChange.lockstep2, hdec] at ht2''
          obtain ⟨rfl, rfl⟩ := ht2''
          simp at hP
        | second v =>
          simp [AbstractProtocol2ViewChange.lockstep2, hdec] at ht2''
          obtain ⟨rfl, rfl⟩ := ht2''
          simp only [EnumeratedNetwork.transitionEvent] at hP
          obtain ⟨hvote, hdec2, hsrc, hearly⟩ := hP.resolve_left (by simp)
          have hearly' := hearly
          simp only [AbstractViewChangeVote.NodeEarlySendOk,
              AbstractViewChangeVote.proxy, e2] at hearly'
          obtain ⟨hmok, hsn, hes, -⟩ := hearly'
          have hpost :
              ((next args).nodes[dest]!.get!.second.send).isSome = true := by
            rw [hd, Option.get!_some]
            simp only
            apply (vc_nextNodeLocal_send_isSome _ _ _ _ _).mpr
            right; right
            rw [ht2']
            exact ⟨hvote, hsrc, hdec2, hmok, by exact hearly⟩
          have hpost' :
              (next args).nodes[dest]!.isSome = true := by rw [hd]; rfl
          have hlen : dest < (next args).nodes.length := by
            by_contra hc
            rw [getElem!_neg (next args).nodes dest hc] at hpost'
            cases hpost'
          right
          refine ⟨trivial, hA.1, hA.2, ?_, ?_, ?_⟩
          · rw [hAn]; simpa [interpretNodeHelper] using hsn
          · exact (existsSent_aligns args.codec args.st).mpr
              (by
                simp only [AbstractViewChangeVote.summarize,
                           AbstractProtocol2ViewChange.state2] at hes
                exact of_decide_eq_true hes)
          · simp only [abstractTransitionOf, interpretTransition, hb,
                decide_eq_true_eq]
            exact ⟨h2.1, h2.2, by rw [hn]; simpa using hsn, hlen, hpost', hpost⟩

theorem view_stable_field {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)

    (h2 : match args.tr.base with
      | .local_ dest _ _ => dest < args.st.nodes.length ∧
          args.st.nodes[dest]!.isSome = true
      | .global _ => True) :

    (next args).extra.second.pstable = (abstractNextExtra args).vstable := by
  have hvs : (abstractTransitionOf args).abs.vstable =
      (next args).extra.second.pstable := rfl
  simp only [abstractNextExtra, AbstractLogView.nextExtra, hvs]
  cases hp : (next args).extra.second.pstable
  · symm
    rw [decide_eq_false_iff_not]
    rintro (⟨hvs0, hstab⟩ | h)
    · have hvs0' : args.st.extra.second.pstable = true := hvs0
      cases hb : args.tr.base with
      | global g =>
        rw [(next_global args g hb).2.1] at hp
        rw [hp] at hvs0'; cases hvs0'
      | local_ dest ctx l =>
        rw [hb] at h2
        obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h2.2
        obtain ⟨c2, l2, ht2, -, hx⟩ := next_vc_local args dest ctx l hb n hn
        rw [hx] at hp
        simp
          only [AbstractViewChangeVote.nextExtra, AbstractViewChangeVote.proxy,
          AbstractProtocol2ViewChange.state2, Bool.or_eq_false_iff,
            Bool.and_eq_false_iff] at hp
        rcases hp with ⟨hA | ⟨hC, hD⟩, -⟩
        · rw [hvs0'] at hA; cases hA
        · rcases hstab with hS | hPV
          · have : args.st.stable = true := hS
            rw [this] at hC; cases hC
          · have hVP : viewProxy args = AbstractViewChangeVote.proxy
                  (args.pcall0.second
                    (AbstractProtocol2ViewChange.codec2 args.codec))
                (AbstractProtocol2ViewChange.state2 args.st)
                (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest c2 l2))
                  n.second := by
              have e : (AbstractProtocol2ViewChange.transition2 args.codec
                (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
                    (Nonce := Nonce)).ctx0 args.st
                (restrictedTransition args)).base = .local_ dest c2 l2 := ht2
              simp only [viewProxy, e, hb, hn]
              rfl
            have hnp := mt (perturb_aligns args (by rw [hb]; trivial)
                (by rw [hb]; exact h2)) hPV
            rw [Bool.not_eq_false'] at hD
            replace hD := of_decide_eq_true hD
            rw [hVP] at hnp
            simp only [AbstractViewChangeVote.proxy,
                AbstractProtocol2ViewChange.state2] at hnp
            exact hnp hD
    · cases h
  · simp

end LogViewRestriction
