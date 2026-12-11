import Lib4.LogView.Queries
import Framework.Std.Lemmas

open Runtime (NodeID Time)
open ProtocolDefinitions (ViewValue ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace LogViewRestriction

theorem restrictedTransition_global {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (g : EnumeratedNetwork.GlobalTransition)
    (hb : args.tr.base = .global g) : (restrictedTransition args).base =
      .global g := by
  simp [restrictedTransition, ProofBuilder.restrictTransition, hb]

theorem restrictedTransition_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (dest : Nat) (ctx : LogViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l) :
    ∃ ctx', (restrictedTransition args).base = .local_ dest ctx' l := by
  simp [restrictedTransition, ProofBuilder.restrictTransition, hb]

theorem next_global_step {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (g : EnumeratedNetwork.GlobalTransition) (hb : args.tr.base = .global g) :
    let vx := cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
     (Nonce := Nonce)
    (next args).nodes = args.st.nodes ∧ args.st.time ≤ (next args).time ∧
    ((next args).extra = args.st.extra ∨
      (next args).extra = (vx.extra' args.crypto args.codec args.pcall0) args.st
        (restrictedTransition args)) := by
  intro vx
  have hr := restrictedTransition_global args g hb
  simp only [next, ProofBuilder.next, hr]
  cases g <;> simp only <;> split <;> simp [vx]

theorem next_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (dest : Nat) (ctx : LogViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l) :
    let vx := cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
     (Nonce := Nonce)
    let rtr := restrictedTransition args
    next args = { args.st with
      extra := (vx.extra' args.crypto args.codec args.pcall0) args.st rtr,
      nodes :=
          ProofBuilder.nextNodes (vx.node' args.crypto args.codec args.pcall0)
          args.st rtr } := by
  intro vx rtr
  obtain ⟨ctx', hr⟩ := restrictedTransition_local args dest ctx l hb
  simp only [next, ProofBuilder.next, hr]
  simp [vx, rtr]

theorem nextNodes_getElem! {E T N C Nonce : Type}
    (nextNode : ProofBuilder.AbstractState E N →
      AbstractNetwork.Transition C Nonce T → NodeID → N → N)
    (st : ProofBuilder.AbstractState E N)
    (tr : AbstractNetwork.Transition C Nonce T)
    (i : Nat) : (ProofBuilder.nextNodes nextNode st tr)[i]! =
      Option.map (nextNode st tr i) st.nodes[i]! := by
  have hl := ProofBuilder.nextNodes_spec nextNode st tr
  by_cases h : i < st.nodes.length
  · rw [getElem!_pos st.nodes i h, getElem!_pos _ i (by omega)]
    simp only [ProofBuilder.nextNodes, Dafny.Seq.getElem_gen, Fin.getElem_fin]
    split <;> simp_all
  · rw [getElem!_neg st.nodes i h, getElem!_neg _ i (by omega)]; rfl

theorem tr1_local {M1 M2 P1 P2 Nonce : Type}
    (codec : Codec.Bytes (JoinToView.U2 M1 M2))
    (ctx0 : Context) (st : State P1 P2)
    (tr : AbstractNetwork.Transition Context Nonce (ExtraTransition P1 P2))
    (dest : Nat) (c : Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ dest c l) :
    ∃ c1 l1, (AbstractProtocol2ViewChange.transition1 codec ctx0 st tr).base =
      .local_ dest c1 l1 := by
  simp only [AbstractProtocol2ViewChange.transition1,
    AbstractProtocol2ViewChange.wrapTransition,
    AbstractProtocol2ViewChange.lockstep1, hb]
  split_ifs <;> cases l <;> simp <;> split <;> simp

theorem tr2_local {M1 M2 P1 P2 Nonce : Type}
    (codec : Codec.Bytes (JoinToView.U2 M1 M2))
    (ctx0 : Context) (st : State P1 P2)
    (tr : AbstractNetwork.Transition Context Nonce (ExtraTransition P1 P2))
    (dest : Nat) (c : Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ dest c l) :
    ∃ c2 l2, (AbstractProtocol2ViewChange.transition2 codec ctx0 st tr).base =
      .local_ dest c2 l2 := by
  simp only [AbstractProtocol2ViewChange.transition2,
    AbstractProtocol2ViewChange.wrapTransition,
    AbstractProtocol2ViewChange.lockstep2, hb]
  split_ifs <;> cases l <;> simp <;> split <;> simp

theorem tr1_global {M1 M2 P1 P2 Nonce : Type}
    (codec : Codec.Bytes (JoinToView.U2 M1 M2))
    (ctx0 : Context) (st : State P1 P2)
    (tr : AbstractNetwork.Transition Context Nonce (ExtraTransition P1 P2))
    (g : EnumeratedNetwork.GlobalTransition) (hb : tr.base = .global g) :
    (AbstractProtocol2ViewChange.transition1 codec ctx0 st tr).base =
      .global g := by
  simp [AbstractProtocol2ViewChange.transition1,
    AbstractProtocol2ViewChange.wrapTransition,
    AbstractProtocol2ViewChange.lockstep1, hb]

theorem tr2_global {M1 M2 P1 P2 Nonce : Type}
    (codec : Codec.Bytes (JoinToView.U2 M1 M2))
    (ctx0 : Context) (st : State P1 P2)
    (tr : AbstractNetwork.Transition Context Nonce (ExtraTransition P1 P2))
    (g : EnumeratedNetwork.GlobalTransition) (hb : tr.base = .global g) :
    (AbstractProtocol2ViewChange.transition2 codec ctx0 st tr).base =
      .global g := by
  simp [AbstractProtocol2ViewChange.transition2,
    AbstractProtocol2ViewChange.wrapTransition,
    AbstractProtocol2ViewChange.lockstep2, hb]

theorem node_step_other {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (dest : Nat) (c : Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : (restrictedTransition args).base = .local_ dest c l) (i : Nat)
    (hi : i ≠ dest) (n : Node) :
    ((cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).node' args.crypto args.codec args.pcall0) args.st
      (restrictedTransition args) i n = n := by
  obtain ⟨c1, l1, h1⟩ := tr1_local args.codec
    (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2) (Nonce := Nonce)).ctx0
      args.st _ dest c l hb
  obtain ⟨c2, l2, h2⟩ := tr2_local args.codec
    (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2) (Nonce := Nonce)).ctx0
      args.st _ dest c l hb
  simp only [cVertex, AbstractProtocol2ViewChange.spec,
    AbstractProtocol2ViewChange.node,
    AbstractEphemeralLog.spec, AbstractViewChangeVote.spec,
      AbstractEphemeralLog.nextNode,
    AbstractViewChangeVote.nextNode] at h1 h2 ⊢
  rw [h1, h2]
  simp [hi]

theorem el_nextBase_params {P M Nonce : Type}
    (pc : Codec.Bytes M → AbstractEphemeralLog.PrivateCall P)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes M) (st : AbstractEphemeralLog.State P)
    (tr : AbstractEphemeralLog.Transition P Nonce) :
    (AbstractEphemeralLog.nextBase (pc codec) crypto codec st tr).params =
      st.extra.params := by
  simp only [AbstractEphemeralLog.nextBase_old]
  split_ifs <;> rfl

theorem vc_nextBase_params {P M Nonce : Type}
    (pc : Codec.Bytes M → AbstractViewChangeVote.PrivateCall P)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes M) (st : AbstractViewChangeVote.State P)
    (tr : AbstractViewChangeVote.Transition P Nonce) :
    (AbstractViewChangeVote.nextBase (pc codec) crypto codec st tr).params =
      st.extra.params := by
  simp only [AbstractViewChangeVote.nextBase,
      AbstractViewChangeVote.nextBaseHelper_old]
  split
  · rfl
  · split_ifs <;> rfl

theorem el_nextBase_send {P M Nonce : Type}
    (pc : Codec.Bytes M → AbstractEphemeralLog.PrivateCall P)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes M) (st : AbstractEphemeralLog.State P)
    (tr : AbstractEphemeralLog.Transition P Nonce)
    (h : st.extra.send.isSome = true) :
    (AbstractEphemeralLog.nextBase (pc codec) crypto codec st tr).send =
      st.extra.send := by
  simp only [AbstractEphemeralLog.nextBase_old]
  split_ifs
  · rfl
  · simp only [AbstractEphemeralLog.nextExtra, AbstractEphemeralLog.nextSend, h,
        ↓reduceIte]

theorem next_extra_cases {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) :
    let vx := cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
     (Nonce := Nonce)
    (next args).extra = args.st.extra ∨
      (next args).extra = (vx.extra' args.crypto args.codec args.pcall0) args.st
        (restrictedTransition args) := by
  intro vx
  cases hb : args.tr.base with
  | global g => exact (next_global_step args g hb).2.2
  | local_ dest ctx l => rw [next_local args dest ctx l hb]; exact Or.inr rfl

theorem list_ext_getElem! {T : Type} [Inhabited T] (l1 l2 : List T)
    (hl : l1.length = l2.length)
    (h : ∀ i : Nat, l1[i]! = l2[i]!) : l1 = l2 := by
  apply List.ext_getElem hl
  intro i h1 h2
  rw [← getElem!_pos l1 i h1, ← getElem!_pos l2 i h2]
  exact h i

theorem extra_params_step {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) :
    (next args).extra.first.params = args.st.extra.first.params ∧
    (next args).extra.second.params = args.st.extra.second.params := by
  rcases next_extra_cases args with h | h <;> rw [h]
  · exact ⟨rfl, rfl⟩
  · exact ⟨el_nextBase_params _ _ _ _ _, vc_nextBase_params _ _ _ _ _⟩

theorem eb_send_step {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) :
    let pre := args.st.extra.first.send
    let post := (next args).extra.first.send
    pre.isSome = true → post = pre := by
  intro pre post hpre
  simp only [post, pre] at hpre ⊢
  rcases next_extra_cases args with h | h <;> rw [h]
  exact el_nextBase_send _ _ _ _ _ hpre

theorem byzantine_destination_stable {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)

    (h1 : match args.tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h2 : match args.tr.base with
      | .local_ dest _ _ =>
          ¬ (dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
      | .global _ => False) :

    (next args).extra.first = args.st.extra.first ∧
    (next args).extra.second = args.st.extra.second ∧
    (next args).nodes = args.st.nodes := by
  cases hb : args.tr.base with
  | global g => rw [hb] at h1; exact h1.elim
  | local_ dest ctx l =>
    rw [hb] at h2
    rw [next_local args dest ctx l hb]
    obtain ⟨c, hr⟩ := restrictedTransition_local args dest ctx l hb
    obtain ⟨c1, l1, ht1⟩ := tr1_local args.codec
      (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
          (Nonce := Nonce)).ctx0 args.st _ dest c l hr
    obtain ⟨c2, l2, ht2⟩ := tr2_local args.codec
      (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
          (Nonce := Nonce)).ctx0 args.st _ dest c l hr
    have hl1 := AbstractProtocol2ViewChange.nodes1_spec args.st.nodes
    have hl2 := AbstractProtocol2ViewChange.nodes2_spec args.st.nodes
    refine ⟨?_, ?_, ?_⟩
    · simp only [cVertex, AbstractProtocol2ViewChange.spec,
        AbstractProtocol2ViewChange.extra,
        AbstractEphemeralLog.spec, AbstractEphemeralLog.nextBase_old] at ht1 ⊢
      rw [ht1]
      have :
          ¬ (dest < (AbstractProtocol2ViewChange.state1 args.st).nodes.length ∧
          (AbstractProtocol2ViewChange.state1 args.st).nodes[dest]!.isSome =
            true) := by
        simp only [AbstractProtocol2ViewChange.state1, nodes1_getElem!,
            Option.isSome_map, ← hl1]
        exact h2
      simp only [this, not_false_eq_true, ↓reduceIte]
      rfl
    · simp only [cVertex, AbstractProtocol2ViewChange.spec,
        AbstractProtocol2ViewChange.extra,
        AbstractViewChangeVote.spec, AbstractViewChangeVote.nextBase,
        AbstractViewChangeVote.nextBaseHelper_old] at ht2 ⊢
      rw [ht2]
      have :
          ¬ (dest < (AbstractProtocol2ViewChange.state2 args.st).nodes.length ∧
          (AbstractProtocol2ViewChange.state2 args.st).nodes[dest]!.isSome =
            true) := by
        simp only [AbstractProtocol2ViewChange.state2, nodes2_getElem!,
            Option.isSome_map, ← hl2]
        exact h2
      simp only [this, ↓reduceIte]
      rfl
    · apply list_ext_getElem! _ _ (ProofBuilder.nextNodes_spec _ _ _)
      intro i
      rw [nextNodes_getElem!]
      cases hn : args.st.nodes[i]! with
      | none => rfl
      | some n =>
        have hlt : i < args.st.nodes.length := by
          by_contra hc; rw [getElem!_neg args.st.nodes i hc] at hn; cases hn
        have hi : i ≠ dest := by
          intro hid
          subst hid
          exact h2 ⟨hlt, by rw [hn]; rfl⟩
        simp only [Option.map_some]
        rw [node_step_other args dest c l hr i hi n]

theorem next_nodes_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (dest : Nat) (ctx : LogViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l) (i : Nat) :
    (next args).nodes[i]! = Option.map
      (((cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).node' args.crypto args.codec args.pcall0) args.st
        (restrictedTransition args) i) args.st.nodes[i]! := by
  rw [next_local args dest ctx l hb]
  exact nextNodes_getElem! _ _ _ i

theorem next_nodes_length {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) :
    (next args).nodes.length = args.st.nodes.length := by
  cases hb : args.tr.base with
  | global g => rw [(next_global_step args g hb).1]
  | local_ dest ctx l =>
    rw [next_local args dest ctx l hb]
    exact ProofBuilder.nextNodes_spec _ _ _

theorem local_nodes_step {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)

    (h1 : match args.tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h2 : match args.tr.base with
      | .local_ dest _ _ => dest < args.st.nodes.length ∧
          args.st.nodes[dest]!.isSome = true
      | .global _ => False) :

    match args.tr.base with
    | .local_ dest _ _ =>
      let st' := next args
      st'.nodes.length = args.st.nodes.length ∧
      (∀ i : NodeID, i < args.st.nodes.length ∧ i ≠ dest →
        st'.nodes[i]! = args.st.nodes[i]!) ∧
      st'.nodes[dest]!.isSome = true ∧
      (let vx := cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
          (Nonce := Nonce)
       let rtr := restrictedTransition args
       let tr2 := AbstractProtocol2ViewChange.transition2 args.codec
         vx.ctx0 args.st rtr
       let st2 := AbstractProtocol2ViewChange.state2 args.st
       let evt2 := EnumeratedNetwork.transitionEvent args.crypto tr2.base
       let pcall := applyCodec args.pcall0 args.codec
       let node := args.st.nodes[dest]!.get!
       match tr2.base with
       | .local_ dest2 _ _ =>
         let sp2 :=
             AbstractViewChangeVote.proxy pcall.second st2 evt2 node.second
         dest2 = dest ∧
         st'.nodes[dest]!.get!.second = AbstractViewChangeVote.nextNodeLocal
           pcall.second args.crypto
           (AbstractProtocol2ViewChange.codec2 args.codec) sp2 tr2 ∧
         st'.nodes[dest]!.get!.first = AbstractEphemeralLog.nextNodeLocal
           (args.pcall0.first (SumCodec2View.codec1 args.codec)) args.crypto
           (SumCodec2View.codec1 args.codec)
             (AbstractProtocol2ViewChange.state1 args.st)
           (AbstractProtocol2ViewChange.transition1 args.codec vx.ctx0 args.st
               rtr) dest node.first
       | .global _ => False)
    | .global _ => True := by
  clear h1
  cases hb : args.tr.base with
  | global g => trivial
  | local_ dest ctx l =>
    rw [hb] at h2
    obtain ⟨hlt, hs⟩ := h2
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨c, hr⟩ := restrictedTransition_local args dest ctx l hb
    obtain ⟨c1, l1, ht1⟩ := tr1_local args.codec
      (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
          (Nonce := Nonce)).ctx0 args.st _ dest c l hr
    obtain ⟨c2, l2, ht2⟩ := tr2_local args.codec
      (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
          (Nonce := Nonce)).ctx0 args.st _ dest c l hr
    refine ⟨next_nodes_length args, ?_, ?_, ?_⟩
    · intro i ⟨_, hi⟩
      rw [next_nodes_local args dest ctx l hb i]
      cases args.st.nodes[i]! with
      | none => rfl
      | some m =>
         simp only [Option.map_some, node_step_other args dest c l hr i hi m]
    · rw [next_nodes_local args dest ctx l hb dest, hn]; rfl
    · simp only
      rw [ht2]
      simp only
      rw [next_nodes_local args dest ctx l hb dest, hn]
      simp only [Option.map_some, Option.get!_some]
      refine ⟨trivial, ?_, ?_⟩
      · simp only [cVertex, AbstractProtocol2ViewChange.spec,
          AbstractProtocol2ViewChange.node,
          AbstractViewChangeVote.spec, AbstractViewChangeVote.nextNode] at ht2 ⊢
        rw [ht2]
        simp only [↓reduceIte]
        rfl
      · simp only [cVertex, AbstractProtocol2ViewChange.spec,
          AbstractProtocol2ViewChange.node,
          AbstractEphemeralLog.spec, AbstractEphemeralLog.nextNode] at ht1 ⊢
        rw [ht1]
        simp only [↓reduceIte]
        rfl

private theorem ite3_isSome {α : Type} {c1 c2 c3 : Prop}
    [Decidable c1] [Decidable c2] [Decidable c3] (p : α) (s : Option α) :
    (if c1 then (if c2 then (if c3 then some p else s) else s) else s).isSome =
      true ↔ s.isSome = true ∨ (c1 ∧ c2 ∧ c3) := by
  by_cases h1 : c1 <;> by_cases h2 : c2 <;> by_cases h3 :
      c3 <;> simp [h1, h2, h3]

theorem vc_nextNodeLocal_send {Private Message Nonce : Type}
    (vv : AbstractViewChangeVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractViewChangeVote.StateProxy Private)
    (tr : AbstractViewChangeVote.Transition Private Nonce)
    (h : st.node.send.isSome = true) :
    (AbstractViewChangeVote.nextNodeLocal vv crypto codec st tr).send.isSome =
      true := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => simp [AbstractViewChangeVote.nextNodeLocal,
                 AbstractViewChangeVote.InterruptWakeOk,
      AbstractViewChangeVote.TimeoutOk, h]
  | local_ dest ctx l =>
    cases l with
    | interrupt =>
      simp only [AbstractViewChangeVote.nextNodeLocal,
          AbstractViewChangeVote.TimeoutOk, ↓reduceIte]
      split_ifs <;> (try split) <;> exact h
    | timeout t =>
      simp only [AbstractViewChangeVote.nextNodeLocal,
        AbstractViewChangeVote.InterruptWakeOk,
        false_and, ↓reduceIte, apply_ite AbstractViewChangeVote.Node.send]
      split_ifs <;> first | rfl | exact h
    | message cr src msg presigs =>
      simp only [AbstractViewChangeVote.nextNodeLocal,
        AbstractViewChangeVote.InterruptWakeOk,
        AbstractViewChangeVote.TimeoutOk, EnumeratedNetwork.transitionEvent,
          false_and, ↓reduceIte,
        apply_ite AbstractViewChangeVote.Node.send]
      exact (ite3_isSome _ _).mpr (.inl h)

theorem vc_nextNode_send {Private Message Nonce : Type}
    (vv : Codec.Bytes Message → AbstractViewChangeVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractViewChangeVote.State Private)
    (tr : AbstractViewChangeVote.Transition Private Nonce) (id : NodeID)
    (node : AbstractViewChangeVote.Node) (h : node.send.isSome = true) :
    (AbstractViewChangeVote.nextNode (vv codec) crypto codec st tr id
        node).send.isSome = true := by
  simp only [AbstractViewChangeVote.nextNode]
  split
  · split_ifs
    · exact vc_nextNodeLocal_send _ _ _ _ _ h
    · exact h
  · exact h

theorem next_nodes_isSome {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (i : Nat) : (next args).nodes[i]!.isSome = args.st.nodes[i]!.isSome := by
  cases hb : args.tr.base with
  | global g => rw [(next_global_step args g hb).1]
  | local_ dest ctx l =>
     rw [next_nodes_local args dest ctx l hb, Option.isSome_map]

theorem next_nodes_send {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (i : Nat) (hp : args.st.nodes[i]!.get!.second.send.isSome = true) :
    (next args).nodes[i]!.get!.second.send.isSome = true := by
  cases hb : args.tr.base with
  | global g => rw [(next_global_step args g hb).1]; exact hp
  | local_ dest ctx l =>
    rw [next_nodes_local args dest ctx l hb]
    cases hn : args.st.nodes[i]! with
    | none => rw [hn] at hp; exact hp
    | some n =>
      rw [hn] at hp
      exact vc_nextNode_send _ _ _ _ _ _ _ hp

theorem viewChange_sent_monotonic_aux {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) :
    let st' := next args
    AbstractLogView.seqHonest st'.nodes =
      AbstractLogView.seqHonest args.st.nodes ∧
    Partition.sub_ (nodesViewChangeSent args.st.nodes)
      (nodesViewChangeSent st'.nodes) = true ∧
    (MajorityViewChangeSent args.st.nodes → MajorityViewChangeSent
        st'.nodes) := by
  intro st'
  have hl := next_nodes_length args
  have hh : AbstractLogView.seqHonest st'.nodes =
      AbstractLogView.seqHonest args.st.nodes := by
    apply List.ext_getElem
    · simp [AbstractLogView.seqHonest, EnumeratedNetwork.honestNodes, st', hl]
    · intro i h1 h2
      rw [← getElem!_pos _ i h1, ← getElem!_pos _ i h2, seqHonest_getElem!,
        seqHonest_getElem!, next_nodes_isSome]
  have hsub : Partition.sub_ (nodesViewChangeSent args.st.nodes)
      (nodesViewChangeSent st'.nodes) = true := by
    rw [Partition.sub_iff]
    refine ⟨by simp [nodesViewChangeSent, st', hl], fun i h h' hi => ?_⟩
    have hil :
        i < args.st.nodes.length := by simpa [nodesViewChangeSent] using h
    simp only [nodesViewChangeSent, Dafny.Seq.getElem_gen, Fin.getElem_fin,
      Bool.and_eq_true] at hi ⊢
    rw [← getElem!_pos _ i hil] at hi
    rw [← getElem!_pos _ i (by simp only [st']; rw [hl]; exact hil),
        next_nodes_isSome]
    exact ⟨hi.1, next_nodes_send args i hi.2⟩
  refine ⟨hh, hsub, fun hm => ?_⟩
  unfold MajorityViewChangeSent at hm ⊢
  rw [hh]
  have := Partition.less_eq _ _ hsub
  simp only [Quorum.majority, decide_eq_true_eq] at hm ⊢
  omega

theorem viewChange_sent_monotonic {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)

    (h1 : match args.tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h2 : match args.tr.base with
      | .local_ dest _ _ => dest < args.st.nodes.length ∧
          args.st.nodes[dest]!.isSome = true
      | .global _ => False) :

    MajorityViewChangeSent args.st.nodes →
        MajorityViewChangeSent (next args).nodes := by
  clear h1 h2
  exact (viewChange_sent_monotonic_aux args).2.2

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
        AbstractViewChangeVote.InterruptWakeOk, false_and, ↓reduceIte]
      have hf : AbstractViewChangeVote.NodeFirstSendOk st
          ({ base := .local_ dest ctx (.timeout t), abs := abs } :
            AbstractViewChangeVote.Transition Private Nonce) →
          AbstractViewChangeVote.TimeoutOk st.node st.time
            ({ base := .local_ dest ctx (.timeout t), abs := abs } :
              AbstractViewChangeVote.Transition Private Nonce) :=
        fun h => h.1
      simp only [apply_ite AbstractViewChangeVote.Node.send]
      by_cases hF : AbstractViewChangeVote.NodeFirstSendOk st
          ({ base := .local_ dest ctx (.timeout t), abs := abs } :
            AbstractViewChangeVote.Transition Private Nonce)
      · rw [ite_eq_left (hf hF), ite_eq_left hF]; simp [hF]
      · rw [ite_eq_right hF, ite_self]; simp [hF]
    | message cr src msg presigs =>
      simp only [AbstractViewChangeVote.nextNodeLocal,
        AbstractViewChangeVote.InterruptWakeOk,
        AbstractViewChangeVote.TimeoutOk,
          AbstractViewChangeVote.NodeFirstSendOk,
        EnumeratedNetwork.transitionEvent, false_and, and_false, ↓reduceIte, false_or,
        apply_ite AbstractViewChangeVote.Node.send]
      rw [ite3_isSome]
      refine or_congr_right ⟨fun ⟨⟨a, b, d, _⟩, mo, e⟩ => ⟨a, b, d, mo, e⟩,
        fun ⟨a, b, d, mo, e⟩ => ⟨⟨a, b, d, mo.1⟩, mo, e⟩⟩

theorem vc_nextNodeLocal_vproof {Private Message Nonce : Type}
    (vv : AbstractViewChangeVote.PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : AbstractViewChangeVote.StateProxy Private)
    (tr : AbstractViewChangeVote.Transition Private Nonce)
    (h : st.node.vproof.isSome = true) :
    (AbstractViewChangeVote.nextNodeLocal vv crypto codec st tr).vproof =
      st.node.vproof ∧
    (AbstractViewChangeVote.nextNodeLocal vv crypto codec st tr).start =
      st.node.start := by
  have hw : ¬ AbstractViewChangeVote.InterruptWakeOk st.node tr := by
    intro hw'
    unfold AbstractViewChangeVote.InterruptWakeOk at hw'
    split at hw'
    · obtain ⟨-, hn, -⟩ := hw'
      rw [Option.isNone_iff_eq_none] at hn
      simp [hn] at h
    · exact hw'
  have hn : st.node.vproof.isNone = false := by
    cases hv : st.node.vproof <;> simp_all
  obtain ⟨base, abs⟩ := tr
  simp only [AbstractViewChangeVote.nextNodeLocal, hw, ↓reduceIte]
  cases base with
  | global g => simp [AbstractViewChangeVote.TimeoutOk]
  | local_ dest ctx l =>
    cases l with
    | interrupt => simp [AbstractViewChangeVote.TimeoutOk]
    | timeout t =>
      simp only [apply_ite AbstractViewChangeVote.Node.vproof,
        apply_ite AbstractViewChangeVote.Node.start, ite_self, and_self]
    | message cr src msg presigs =>
      simp only [AbstractViewChangeVote.TimeoutOk, EnumeratedNetwork.transitionEvent,
        ↓reduceIte, h, hn, Bool.false_eq_true]
      split_ifs <;> exact ⟨rfl, rfl⟩

theorem next_dest {M1 M2 P1 P2 Nonce : Type} (args : NextArgs M1 M2 P1 P2 Nonce)
    (dest : Nat) (ctx : LogViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l) (n : Node)
    (hn : args.st.nodes[dest]! = some n) :
    let vx := cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
     (Nonce := Nonce)
    let rtr := restrictedTransition args
    let tr1 := AbstractProtocol2ViewChange.transition1 args.codec
      vx.ctx0 args.st rtr
    let tr2 := AbstractProtocol2ViewChange.transition2 args.codec
      vx.ctx0 args.st rtr
    let codec2 := AbstractProtocol2ViewChange.codec2 args.codec
    ∃ c2 l2, tr2.base = .local_ dest c2 l2 ∧ (next args).nodes[dest]! = some
        { first := AbstractEphemeralLog.nextNodeLocal (args.pcall0.first
               (AbstractProtocol2ViewChange.codec1 args.codec)) args.crypto
               (AbstractProtocol2ViewChange.codec1 args.codec)
               (AbstractProtocol2ViewChange.state1 args.st) tr1 dest n.first,
          second :=
                AbstractViewChangeVote.nextNodeLocal (args.pcall0.second codec2)
                args.crypto codec2
                (AbstractViewChangeVote.proxy (args.pcall0.second codec2)
                    (AbstractProtocol2ViewChange.state2 args.st)
                  (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest c2 l2))
                    n.second) tr2 } := by
  intro vx rtr tr1 tr2 codec2
  obtain ⟨c, hr⟩ := restrictedTransition_local args dest ctx l hb
  obtain ⟨c1, l1, ht1⟩ := tr1_local args.codec vx.ctx0 args.st _ dest c l hr
  obtain ⟨c2, l2, ht2⟩ := tr2_local args.codec vx.ctx0 args.st _ dest c l hr
  refine ⟨c2, l2, ht2, ?_⟩
  rw [next_nodes_local args dest ctx l hb dest, hn]
  simp only [Option.map_some, Option.some.injEq]
  simp only [vx, cVertex, AbstractProtocol2ViewChange.spec,
    AbstractProtocol2ViewChange.node,
    AbstractEphemeralLog.spec, AbstractViewChangeVote.spec,
      AbstractEphemeralLog.nextNode,
    AbstractViewChangeVote.nextNode] at ht1 ht2 ⊢
  rw [ht1, ht2]
  simp only [↓reduceIte]
  rfl

theorem next_time_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (dest : Nat) (ctx : LogViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l) : (next args).time =
      args.st.time := by
  rw [next_local args dest ctx l hb]

theorem next_other {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (dest : Nat) (ctx : LogViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l) (i : Nat) (hi : i ≠ dest) :
    (next args).nodes[i]! = args.st.nodes[i]! := by
  obtain ⟨c, hr⟩ := restrictedTransition_local args dest ctx l hb
  rw [next_nodes_local args dest ctx l hb i]
  cases args.st.nodes[i]! with
  | none => rfl
  | some m =>
     simp only [Option.map_some, node_step_other args dest c l hr i hi m]

theorem existsSent_some (nodes : List (Option Node))
    (h : AbstractViewChangeVote.ExistsSent
        (AbstractProtocol2ViewChange.nodes2 nodes)) :
    ∃ j, j < nodes.length ∧ nodes[j]!.isSome = true ∧
      nodes[j]!.get!.second.send.isSome = true := by
  obtain ⟨j, hj, hjv⟩ := (Partition.count1 _).mp h
  have hl := AbstractProtocol2ViewChange.nodes2_spec nodes
  have hj' : j < nodes.length := by
    simp only [AbstractViewChangeVote.nodesSent, Dafny.Seq.length_gen]
        at hj; omega
  simp only [AbstractViewChangeVote.nodesSent, Dafny.Seq.getElem_gen,
    Fin.getElem_fin, Bool.and_eq_true] at hjv
  rw [← getElem!_pos _ j (by omega), nodes2_getElem!] at hjv
  refine ⟨j, hj', ?_, ?_⟩
  · simpa using hjv.1
  · obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp
        (by simpa using hjv.1 : nodes[j]!.isSome = true)
    rw [hm] at hjv ⊢
    simpa using hjv.2

theorem votesFollowTimeouts_step {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)

    (h1 : InvarAt args.st)
    (h2 : QueryValidity args)
    (h3 : match args.tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h4 : match args.tr.base with
      | .local_ dest _ _ => dest < args.st.nodes.length ∧
          args.st.nodes[dest]!.isSome = true
      | .global _ => False) :

    VotesFollowTimeouts (next args) := by
  cases hb : args.tr.base with
  | global g => rw [hb] at h3; exact h3.elim
  | local_ dest ctx l =>
    rw [hb] at h4
    obtain ⟨hlt, hs⟩ := h4
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨c2, l2, ht2, hd⟩ := next_dest args dest ctx l hb n hn
    have htime := next_time_local args dest ctx l hb
    have hpar := (extra_params_step args).2
    have hlen := next_nodes_length args
    have hl2 := AbstractProtocol2ViewChange.nodes2_spec args.st.nodes
    intro hno id ⟨hid, his⟩
    have hno0 : NoNodesTimedOut args.st := by
      intro j hj'
      simp only [NodeTimedOut] at hj'
      obtain ⟨hj, hjs, hjvp, hjt⟩ := hj'
      apply hno j
      simp only [NodeTimedOut]
      rw [hlen, htime, hpar]
      by_cases hjd : j = dest
      · subst hjd
        rw [hn] at hjvp hjt
        simp only [Option.get!_some] at hjvp hjt
        have := vc_nextNodeLocal_vproof
          (st := AbstractViewChangeVote.proxy
            (args.pcall0.second (AbstractProtocol2ViewChange.codec2 args.codec))
          (AbstractProtocol2ViewChange.state2 args.st)
          (EnumeratedNetwork.transitionEvent args.crypto (.local_ j c2 l2)) n.second)
          (args.pcall0.second (AbstractProtocol2ViewChange.codec2 args.codec))
            args.crypto
          (AbstractProtocol2ViewChange.codec2 args.codec)
            (AbstractProtocol2ViewChange.transition2
            args.codec
              (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
                  (Nonce := Nonce)).ctx0 args.st
            (restrictedTransition args)) hjvp
        rw [hd]
        simp only [Option.get!_some, Option.isSome_some]
        exact
            ⟨hj, trivial, by rw [this.1]; exact hjvp, by rw [this.2]; exact hjt⟩
      · rw [next_other args dest ctx l hb j hjd]
        exact ⟨hj, hjs, hjvp, hjt⟩
    have hvf := h1.2.2.1 hno0
    rw [hlen] at hid
    by_cases hidd : id = dest
    · subst hidd
      rw [hd]
      simp only [Option.get!_some]
      rw [Option.isNone_iff_eq_none]
      by_contra hne
      have hsome := Option.ne_none_iff_isSome.mp hne
      rcases (vc_nextNodeLocal_send_isSome _ _ _ _ _).mp hsome with h | h | h
      · have := hvf id ⟨hlt, hs⟩
        rw [hn] at this
        simp only [Option.get!_some, Option.isNone_iff_eq_none] at this
        simp only [AbstractViewChangeVote.proxy] at h
        rw [this] at h
        exact absurd h (by simp)
      · apply hno0 id
        obtain ⟨hto, hf⟩ := h
        simp only [AbstractViewChangeVote.TimeoutOk] at hto
        rw [ht2] at hto hf
        cases l2 with
        | timeout lt =>
          simp only [AbstractViewChangeVote.proxy] at hto hf
          obtain ⟨-, hst, hvp⟩ := hf
          simp only [NodeTimedOut]
          rw [hn]
          simp only [Option.get!_some, Option.isSome_some]
          have hgt : lt > n.second.time := hto.1
          simp only [hgt, ↓reduceIte, Option.isNone_iff_eq_none] at hst
          have hvp' : n.second.vproof ≠ none := by
            intro h0; rw [h0] at hvp; simp at hvp
          simp only [hvp', ↓reduceIte] at hst
          refine ⟨hlt, trivial, hvp, ?_⟩
          simp only [AbstractProtocol2ViewChange.state2] at hst
          rw [← hl2] at hst
          simp only [AbstractProtocol2ViewChange.state2] at hto
          exact lt_of_lt_of_le hst hto.2
        | interrupt => exact hto.elim
        | message cr src msg presigs => exact hto.elim
      · rw [ht2] at h
        cases l2 with
        | message cr src msg presigs =>
          simp only [EnumeratedNetwork.transitionEvent] at h
          obtain ⟨-, -, -, -, he⟩ := h
          simp only [AbstractViewChangeVote.NodeEarlySendOk] at he
          rw [ht2] at he
          obtain ⟨-, -, hes, -⟩ := he
          simp only [AbstractViewChangeVote.proxy,
            AbstractViewChangeVote.summarize,
            AbstractProtocol2ViewChange.state2] at hes
          obtain ⟨j, hj, hjs, hjv⟩ := existsSent_some _ (of_decide_eq_true hes)
          have := hvf j ⟨hj, hjs⟩
          rw [Option.isNone_iff_eq_none] at this
          rw [this] at hjv
          exact absurd hjv (by simp)
        | interrupt => simp at h
        | timeout t => simp at h
    · rw [next_other args dest ctx l hb id hidd] at his ⊢
      exact hvf id ⟨hid, his⟩

theorem el_nextBase_send_leader {P M Nonce : Type}
    (pc : Codec.Bytes M → AbstractEphemeralLog.PrivateCall P)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes M) (st : AbstractEphemeralLog.State P)
    (tr : AbstractEphemeralLog.Transition P Nonce)
    (h : (AbstractEphemeralLog.nextBase (pc codec) crypto codec st
      tr).send.isSome = true ∧
      (AbstractEphemeralLog.nextBase (pc codec) crypto codec st
          tr).send.get!.2.isSome = true) :
    st.extra.send.isSome = true ∨ AbstractEphemeralLog.LeaderOk st := by
  by_cases hs : st.extra.send.isSome = true
  · exact Or.inl hs
  right
  simp only [AbstractEphemeralLog.nextBase_old] at h
  split_ifs at h
  · exact absurd h.1 hs
  simp only [AbstractEphemeralLog.nextExtra] at h
  by_cases hh : AbstractEphemeralLog.HonestSendTransitionOk st tr
  · unfold AbstractEphemeralLog.HonestSendTransitionOk at hh
    split at hh
    · exact hh.2.2.2.1
    · exact hh.elim
  by_cases hm :
      AbstractEphemeralLog.MaliciousSendTransitionOk (pc codec) crypto st tr
  ·
    exfalso
    have h2 := h.2
    simp only [AbstractEphemeralLog.nextSend, hs, hh, hm, Bool.false_eq_true,
      ↓reduceIte] at h2
    split at h2
    · simp at h2
    · have hn : st.extra.send = none := by simpa using hs
      rw [hn] at h2
      exact absurd h2 (by decide)
  · have hns : AbstractEphemeralLog.nextSend (pc codec) crypto st tr =
        st.extra.send := by simp [AbstractEphemeralLog.nextSend, hs, hh, hm]
    rw [hns] at h
    exact absurd h.1 hs

theorem sendProofImpliesLeader_all {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (h1 : InvarAt args.st) :
    SendProofImpliesLeader (next args) := by
  intro ⟨hs', hp'⟩
  have hpar := (extra_params_step args).1
  have hlen := next_nodes_length args
  have hl1 := AbstractProtocol2ViewChange.nodes1_spec args.st.nodes
  rw [hpar, hlen, next_nodes_isSome]
  by_cases hs : args.st.extra.first.send.isSome = true
  · have := eb_send_step args hs
    rw [this] at hs' hp'
    exact h1.2.2.2.1 ⟨hs', hp'⟩
  · rcases next_extra_cases args with h | h <;> rw [h] at hs' hp'
    · exact absurd hs' hs
    · rcases el_nextBase_send_leader _ _ _ _ _ ⟨hs', hp'⟩ with h0 | ⟨node, hn⟩
      · exact absurd h0 hs
      · obtain ⟨hl, hls⟩ := hn.guard
        simp only [AbstractProtocol2ViewChange.state1, nodes1_getElem!,
          Option.isSome_map, ← hl1] at hl hls
        exact ⟨hl, hls⟩

theorem vc_nextDeadline_bounds {Private : Type} (stable pstable' : Bool)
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

theorem majorityViewChangeSent_nodes2 (nodes : List (Option Node)) :
    MajorityViewChangeSent nodes ↔ AbstractViewChangeVote.MajoritySent
        (AbstractProtocol2ViewChange.nodes2 nodes) := by
  unfold MajorityViewChangeSent AbstractViewChangeVote.MajoritySent
  rw [seqHonest_nodes2, nodesViewChangeSent_nodes2]

theorem ite_pos' {α : Type} {c : Prop} {inst : Decidable c} {a b : α} (h : c) :
    @ite _ c inst a b = a := by
  rw [ite_eq_left h]

theorem ite_neg' {α : Type} {c : Prop} {inst : Decidable c}
    {a b : α} (h : ¬ c) : @ite _ c inst a b = b := by
  rw [ite_eq_right h]

theorem getElem!_set_ne' {T : Type} [Inhabited T] (l : List T)
    (i j : Nat) (x : T) (h : i ≠ j) : (l.set j x)[i]! = l[i]! := by
  by_cases hil : i < l.length
  · rw [getElem!_pos _ i (by rw [List.length_set]; exact hil),
      getElem!_pos l i hil, List.getElem_set_ne (Ne.symm h)]
  · rw [getElem!_neg _ i (by rw [List.length_set]; exact hil),
        getElem!_neg l i hil]

theorem getElem!_set_self' {T : Type} [Inhabited T] (l : List T)
    (j : Nat) (x : T) (h : j < l.length) : (l.set j x)[j]! = x := by
  rw [getElem!_pos _ j (by rw [List.length_set]; exact h),
      List.getElem_set_self]

theorem next_vc_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (dest : Nat) (ctx : LogViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l) (n : Node)
    (hn : args.st.nodes[dest]! = some n) :
    let vx := cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
     (Nonce := Nonce)
    let rtr := restrictedTransition args
    let tr2 := AbstractProtocol2ViewChange.transition2 args.codec
      vx.ctx0 args.st rtr
    let codec2 := AbstractProtocol2ViewChange.codec2 args.codec
    let st2 := AbstractProtocol2ViewChange.state2 args.st
    ∃ c2 l2, tr2.base = .local_ dest c2 l2 ∧
      AbstractProtocol2ViewChange.nodes2 (next args).nodes =
        AbstractViewChangeVote.nextNodes (args.pcall0.second codec2) args.crypto
          codec2 st2 tr2 ∧
      (next args).extra.second = AbstractViewChangeVote.nextExtra
        (args.pcall0.second codec2) args.crypto codec2
          (AbstractViewChangeVote.proxy (args.pcall0.second codec2) st2
            (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest c2 l2)) n.second)
        (AbstractViewChangeVote.summarize
          (AbstractViewChangeVote.nextNodes (args.pcall0.second codec2)
              args.crypto codec2 st2 tr2))
        tr2 := by
  intro vx rtr tr2 codec2 st2
  obtain ⟨c2, l2, ht2, hd⟩ := next_dest args dest ctx l hb n hn
  have hl2 := AbstractProtocol2ViewChange.nodes2_spec args.st.nodes
  have hlt : dest < args.st.nodes.length := by
    by_contra hc; rw [getElem!_neg args.st.nodes dest hc] at hn; cases hn
  have hs2 : st2.nodes = AbstractProtocol2ViewChange.nodes2 args.st.nodes := rfl
  have hst2 : st2.nodes[dest]! = some n.second := by
    rw [hs2, nodes2_getElem!, hn, Option.map_some]
  have hhon : dest < st2.nodes.length ∧ st2.nodes[dest]!.isSome = true := by
    rw [hst2, hs2, ← hl2]
    exact ⟨hlt, rfl⟩
  have hNN : AbstractViewChangeVote.nextNodes (args.pcall0.second codec2)
      args.crypto codec2 st2 tr2 = st2.nodes.set dest
        (some (AbstractViewChangeVote.nextNodeLocal (args.pcall0.second codec2)
        args.crypto codec2
          (AbstractViewChangeVote.proxy (args.pcall0.second codec2) st2
          (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest c2 l2))
            n.second) tr2)) := by
    simp only [AbstractViewChangeVote.nextNodes_old]
    rw [ht2]
    simp only [hhon, and_self, ↓reduceIte, hst2, Option.get!_some,
        Option.isSome_some]
  refine ⟨c2, l2, ht2, ?_, ?_⟩
  · have hlen := next_nodes_length args
    rw [hNN]
    apply list_ext_getElem!
    · rw [← AbstractProtocol2ViewChange.nodes2_spec, hlen,
          List.length_set, hs2, ← hl2]
    · intro i
      rw [nodes2_getElem!]
      by_cases hi : i = dest
      · subst hi
        rw [hd, getElem!_set_self' _ _ _ hhon.1]
        rfl
      · rw
          [next_other args dest ctx l hb i hi, getElem!_set_ne' _ _ _ _ hi, hs2,
          nodes2_getElem!]
  · rw [next_local args dest ctx l hb]
    show AbstractViewChangeVote.nextBaseHelper (args.pcall0.second codec2)
        args.crypto codec2 st2 tr2 = _
    simp only [AbstractViewChangeVote.nextBaseHelper_old]
    rw [ht2]
    simp only [hhon, hst2, Option.get!_some]
    rw [hNN, ite_pos' ⟨trivial, rfl⟩]

theorem viewDeadlineBounds_step {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)

    (h1 : InvarAt args.st)
    (h2 : QueryValidity args)
    (h3 : match args.tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h4 : match args.tr.base with
      | .local_ dest _ _ => dest < args.st.nodes.length ∧
          args.st.nodes[dest]!.isSome = true
      | .global _ => False) :

    ViewDeadlineBounds (next args) := by
  cases hb : args.tr.base with
  | global g => rw [hb] at h3; exact h3.elim
  | local_ dest ctx l =>
    rw [hb] at h4
    obtain ⟨hlt, hs⟩ := h4
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨c2, l2, ht2, hN2, hE2⟩ := next_vc_local args dest ctx l hb n hn
    have htime := next_time_local args dest ctx l hb
    have hdelay : (next args).delay =
        args.st.delay := by rw [next_local args dest ctx l hb]
    have hmono := (viewChange_sent_monotonic_aux args).2.2
    obtain ⟨hdb, -⟩ := h1.2.2.2.2
    have hm' : MajorityViewChangeSent (next args).nodes ↔
        AbstractViewChangeVote.MajoritySent (AbstractViewChangeVote.nextNodes
          (args.pcall0.second (AbstractProtocol2ViewChange.codec2 args.codec))
            args.crypto
          (AbstractProtocol2ViewChange.codec2 args.codec)
            (AbstractProtocol2ViewChange.state2 args.st)
          (AbstractProtocol2ViewChange.transition2 args.codec
            (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
                (Nonce := Nonce)).ctx0 args.st
            (restrictedTransition args))) := by
      rw [majorityViewChangeSent_nodes2, hN2]
    have hm := majorityViewChangeSent_nodes2 args.st.nodes
    unfold ViewDeadlineBounds
    rw [hE2, htime, hdelay]
    simp only [AbstractViewChangeVote.nextExtra, AbstractViewChangeVote.proxy,
      AbstractViewChangeVote.summarize, AbstractProtocol2ViewChange.state2]
    have hmm : decide (AbstractViewChangeVote.MajoritySent
          (AbstractProtocol2ViewChange.nodes2 args.st.nodes)) = true →
        decide
          (AbstractViewChangeVote.MajoritySent (AbstractViewChangeVote.nextNodes
          (args.pcall0.second (AbstractProtocol2ViewChange.codec2 args.codec))
            args.crypto
          (AbstractProtocol2ViewChange.codec2 args.codec)
            (AbstractProtocol2ViewChange.state2 args.st)
          (AbstractProtocol2ViewChange.transition2 args.codec
            (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
                (Nonce := Nonce)).ctx0 args.st
            (restrictedTransition args)))) = true := by
      intro h
      rw [decide_eq_true_eq] at h ⊢
      exact hm'.mp (hmono (hm.mpr h))
    refine ⟨fun h => (vc_nextDeadline_bounds _ _ _ _ _ _ _ _ _ _ hdb hmm).1 h,
      fun h => (vc_nextDeadline_bounds _ _ _ _ _ _ _ _ _ _ hdb hmm).2 ?_⟩
    rw [decide_eq_false_iff_not]
    exact fun h' => h (hm'.mpr h')

theorem next_delay {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) :
    (next args).delay = args.st.delay := by
  cases hb : args.tr.base with
  | global g =>
    have hr := restrictedTransition_global args g hb
    simp only [next, ProofBuilder.next, hr]
    cases g <;> simp only <;> split <;> rfl
  | local_ dest ctx l => rw [next_local args dest ctx l hb]

theorem el_nextBase_sentry {P M Nonce : Type}
    (pc : Codec.Bytes M → AbstractEphemeralLog.PrivateCall P)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes M) (st : AbstractEphemeralLog.State P)
    (tr : AbstractEphemeralLog.Transition P Nonce) :
    (AbstractEphemeralLog.nextBase (pc codec) crypto codec st tr) = st.extra ∨
    (AbstractEphemeralLog.nextBase (pc codec) crypto codec st tr).sentry = (if
          (AbstractEphemeralLog.nextBase (pc codec) crypto codec st
          tr).send.isSome then
        some st.extra.params.entry else none) := by
  simp only [AbstractEphemeralLog.nextBase_old]
  have e :
      (AbstractEphemeralLog.nextExtra (pc codec) crypto codec st tr).sentry =
      (if (AbstractEphemeralLog.nextExtra (pc codec) crypto codec st
          tr).send.isSome then
        some st.extra.params.entry else none) := rfl
  split_ifs <;> first | exact Or.inl rfl | exact Or.inr (by rw [e]; simp [*])

theorem extra_eb {M1 M2 P1 P2 Nonce : Type} (args : NextArgs M1 M2 P1 P2 Nonce)
    (tr : AbstractNetwork.Transition Context Nonce (ExtraTransition P1 P2)) :
    (((cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).extra' args.crypto args.codec args.pcall0) args.st
        tr).first = AbstractEphemeralLog.nextBase
        (args.pcall0.first (AbstractProtocol2ViewChange.codec1 args.codec))
        args.crypto (AbstractProtocol2ViewChange.codec1 args.codec)
          (AbstractProtocol2ViewChange.state1 args.st)
        (AbstractProtocol2ViewChange.transition1 args.codec
          (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
              (Nonce := Nonce)).ctx0 args.st tr) := rfl

theorem extra_vc {M1 M2 P1 P2 Nonce : Type} (args : NextArgs M1 M2 P1 P2 Nonce)
    (tr : AbstractNetwork.Transition Context Nonce (ExtraTransition P1 P2)) :
    (((cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).extra' args.crypto args.codec args.pcall0) args.st
        tr).second = AbstractViewChangeVote.nextBase
        (args.pcall0.second (AbstractProtocol2ViewChange.codec2 args.codec))
        args.crypto (AbstractProtocol2ViewChange.codec2 args.codec)
          (AbstractProtocol2ViewChange.state2 args.st)
        (AbstractProtocol2ViewChange.transition2 args.codec
          (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
              (Nonce := Nonce)).ctx0 args.st tr) := rfl

theorem params_sentry_all {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (h1 : InvarAt args.st) :
    ParamsViewsAgree (next args) ∧ SentryIsSend (next args) := by
  obtain ⟨hpe, hpv⟩ := extra_params_step args
  refine ⟨?_, ?_⟩
  · unfold ParamsViewsAgree; rw [hpe, hpv]; exact h1.1
  · unfold SentryIsSend
    rcases next_extra_cases args with h | h <;> rw [h]
    · exact h1.2.1
    · rcases el_nextBase_sentry args.pcall0.first args.crypto
        (AbstractProtocol2ViewChange.codec1 args.codec)
          (AbstractProtocol2ViewChange.state1 args.st)
        (AbstractProtocol2ViewChange.transition1 args.codec
          (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
              (Nonce := Nonce)).ctx0 args.st
          (restrictedTransition args)) with h' | h'
      · rw [extra_eb, h']
        exact h1.2.1
      · rw [extra_eb, h', el_nextBase_params]

theorem next_global_extra {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (g : EnumeratedNetwork.GlobalTransition) (hb : args.tr.base = .global g) :
    (next args).extra.first.send = args.st.extra.first.send ∧
    (next args).extra.second = args.st.extra.second := by
  have hr := restrictedTransition_global args g hb
  rcases (next_global_step args g hb).2.2 with h | h <;> rw [h]
  · exact ⟨rfl, rfl⟩
  have h1 := tr1_global args.codec
    (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2) (Nonce := Nonce)).ctx0
      args.st _ g hr
  have h2 := tr2_global args.codec
    (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2) (Nonce := Nonce)).ctx0
      args.st _ g hr
  constructor
  · rw [extra_eb]
    simp only [AbstractEphemeralLog.nextBase_old,
        AbstractEphemeralLog.nextExtra]
    rw [h1]
    simp only [↓reduceIte]
    have hh : ¬ AbstractEphemeralLog.HonestSendTransitionOk
        (AbstractProtocol2ViewChange.state1 args.st)
        (AbstractProtocol2ViewChange.transition1 args.codec
          (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
              (Nonce := Nonce)).ctx0 args.st
          (restrictedTransition args)) := by
      unfold AbstractEphemeralLog.HonestSendTransitionOk; rw [h1]; simp
    have hm : ¬ AbstractEphemeralLog.MaliciousSendTransitionOk
        (args.pcall0.first (AbstractProtocol2ViewChange.codec1 args.codec))
          args.crypto
        (AbstractProtocol2ViewChange.state1 args.st)
        (AbstractProtocol2ViewChange.transition1 args.codec
          (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
              (Nonce := Nonce)).ctx0 args.st
          (restrictedTransition args)) := by
      unfold AbstractEphemeralLog.MaliciousSendTransitionOk; rw [h1]; simp
    simp only [AbstractEphemeralLog.nextSend]
    by_cases hs :
        (AbstractProtocol2ViewChange.state1 args.st).extra.send.isSome = true
    · rw [ite_pos' hs]; rfl
    · rw [ite_neg' hs, ite_neg' hh, ite_neg' hm]; rfl
  · rw [extra_vc]
    simp only [AbstractViewChangeVote.nextBase,
        AbstractViewChangeVote.nextBaseHelper_old]
    rw [h2]
    rfl

theorem invar_step {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)

    (h1 : InvarAt args.st)
    (h2 : QueryValidity args) :

    InvarAt (next args) := by
  obtain ⟨hpv, hss⟩ := params_sentry_all args h1
  have hsl := sendProofImpliesLeader_all args h1
  have hd := next_delay args
  cases hb : args.tr.base with
  | global g =>
    obtain ⟨hn, ht, -⟩ := next_global_step args g hb
    obtain ⟨-, hvc⟩ := next_global_extra args g hb
    have hpar := (extra_params_step args).2
    refine ⟨hpv, hss, ?_, hsl, ?_⟩
    · intro hno id hid
      have hno0 : NoNodesTimedOut args.st := by
        intro j hj
        apply hno j
        simp only [NodeTimedOut] at hj ⊢
        rw [hn, hpar]
        obtain ⟨a, b, c, d⟩ := hj
        exact ⟨a, b, c, lt_of_lt_of_le d ht⟩
      rw [hn] at hid ⊢
      exact h1.2.2.1 hno0 id hid
    · obtain ⟨hdb, hdm⟩ := h1.2.2.2.2
      unfold ViewDeadlineBounds
      rw [hvc, hn, hd]
      refine ⟨fun h => le_trans (hdb h) ?_, hdm⟩
      unfold Time at *
      omega
  | local_ dest ctx l =>
    by_cases hv : dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true
    · have h3 :
          match args.tr.base with | .local_ _ _ _ =>
                                     True | .global _ => False := by
        rw [hb]; trivial
      have h4 : match args.tr.base with
          | .local_ dest _ _ => dest < args.st.nodes.length ∧
                                 args.st.nodes[dest]!.isSome = true
          | .global _ => False := by
        rw [hb]; exact hv
      exact ⟨hpv, hss, votesFollowTimeouts_step args h1 h2 h3 h4, hsl,
        viewDeadlineBounds_step args h1 h2 h3 h4⟩
    · obtain ⟨heb, hvc, hn⟩ :=
        byzantine_destination_stable args (by rw [hb]; trivial)
        (by rw [hb]; exact hv)
      have ht := next_time_local args dest ctx l hb
      unfold InvarAt ParamsViewsAgree SentryIsSend VotesFollowTimeouts
        NoNodesTimedOut NodeTimedOut SendProofImpliesLeader ViewDeadlineBounds
      simp only [heb, hvc, hn, ht, hd]
      exact h1

theorem queryValidity_local {M1 M2 P1 P2 Nonce : Type}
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
      (restrictedTransition args).base =
        .local_ dest (LogViewImplementation.context args.codec evt q ctx)
          l := by
  intro evt
  simp only [QueryValidity, ProofBuilder.QueryValidity] at h
  obtain ⟨hiff, hq⟩ := h
  rw [hb] at hiff hq
  obtain ⟨q, hqs⟩ := Option.isSome_iff_exists.mp (hiff.mp hv)
  have hqv := hq q hqs
  simp only [cVertex, AbstractProtocol2ViewChange.spec,
    AbstractProtocol2ViewChange.QueryOk,
    AbstractEphemeralLog.spec, AbstractViewChangeVote.spec] at hqv
  refine ⟨q, hqs, ?_, ?_, ?_⟩
  · simpa [evt, hb] using hqv.1
  · simpa [evt, hb] using hqv.2
  · simp [restrictedTransition, ProofBuilder.restrictTransition, hb, hqs, evt]

theorem pcertsOf_insert (s : Finset (ValueCertificate ×
    ViewValue)) (x : ValueCertificate × ViewValue) : pcertsOf (insert x s) =
      insert x (pcertsOf s) := by
  ext y
  simp [pcertsOf]

noncomputable def abstractStateOf {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) :
    AbstractLogView.State (Private P1 P2) :=
  ProofBuilder.semiInterpretStateExtra args.codec interpretExtra
    interpretNode args.st

noncomputable def abstractTransitionOf {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) :
    AbstractLogView.Transition (Private P1 P2) Nonce :=
  { base := args.tr.base,
    abs := interpretTransition args.pcall0 args.cparams args.crypto args.codec
      args.st args.tr args.qy }

def ViewContextStep {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) : Prop :=
  AbstractLogView.HonestContextStep
    (interpretPrivateCall args.pcall0 args.codec)
    (abstractStateOf args) (abstractTransitionOf args)

theorem viewContextStep_local {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) (h : ViewContextStep args)
    (dest : Nat) (ctx : LogViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : args.tr.base = .local_ dest ctx l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true) :
    AbstractLogView.ValidContextNodesBase (abstractStateOf args).nodes
      ctx.unseal_ ∧
    AbstractLogView.ValidContextExtra (abstractStateOf args).extra ctx.unseal_ ∧
    AbstractLogView.ValidContextNodes
      (interpretPrivateCall args.pcall0 args.codec)
      (abstractStateOf args).extra.priv (abstractStateOf args).nodes ctx.unseal_
      ctx.checkEarlierPrepareCertificate
      (abstractStateOf args).extra.params.view ∧
    AbstractLogView.ValidContextInterrupt (abstractTransitionOf args) := by
  have hb' : (abstractTransitionOf args).base = .local_ dest ctx l := hb
  unfold ViewContextStep AbstractLogView.HonestContextStep
    AbstractLogView.ContextStep at h
  rw [hb'] at h
  have hn : ∃ node, HonestNode (abstractStateOf args).nodes dest node := by
    refine honestNode_iff_guard.2 ⟨?_, ?_⟩
    · simp only [abstractStateOf, ProofBuilder.semiInterpretStateExtra,
        ProofBuilder.semiInterpretNodes_spec]; exact hv.1
    · simp only [abstractStateOf, ProofBuilder.semiInterpretStateExtra,
        semiInterpretNodes_getElem!, Option.isSome_map]; exact hv.2
  obtain ⟨hN, hE, hI⟩ := h hn
  refine ⟨?_, hE, hN, hI⟩
  rw [AbstractLogView.validContextNodesBase_iff]
  intro id hid hvp
  exact ((AbstractLogView.validContextNodes_iff _ _ _ _ _ _).1 hN id hid).1 hvp

noncomputable def abstractNextExtra {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) :
    AbstractLogView.ExtraState (Private P1 P2) :=
  AbstractLogView.nextExtra ((interpretPrivateCall args.pcall0) args.codec)
    args.crypto args.codec (abstractStateOf args) (abstractTransitionOf args)

theorem abstractNextExtra_pcerts {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce) : (abstractNextExtra args).pcerts =
      match args.tr.base, EnumeratedNetwork.transitionEvent args.crypto args.tr.base with
      | .local_ dest ctx (.message _ _ _ _), .message msg sigs =>
        let qcertx := AbstractLogView.checkCertificate
          (interpretPrivateCall args.pcall0 args.codec).pcertx
            ctx.checkEarlierPrepareCertificate
          args.st.extra.second.params.view
        let priv := interpretPrivate args.st
        let pcert' := (interpretPrivateCall args.pcall0 args.codec).pcert'
          priv dest msg sigs ctx.checkEarlierPrepareCertificate
            (LogViewAPI.checkViewProof ctx.unseal_)
        if pcert'.isSome ∧ (qcertx priv pcert'.get!).isSome then
          pcertsOf args.st.extra.second.pcerts ∪
              {(pcert'.get!, (qcertx priv pcert'.get!).get!)}
        else
          pcertsOf args.st.extra.second.pcerts
      | _, _ => pcertsOf args.st.extra.second.pcerts := by
  simp only [abstractNextExtra, AbstractLogView.nextExtra]
  rfl

theorem transition2_honest {M1 M2 P1 P2 Nonce : Type}
    (codec : Codec.Bytes (JoinToView.U2 M1 M2))
    (ctx0 : Context) (st : State P1 P2)
    (tr : AbstractNetwork.Transition Context Nonce (ExtraTransition P1 P2))
    (dest : Nat) (c : Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ dest c l)
    (hv : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) :
    (AbstractProtocol2ViewChange.transition2 codec ctx0 st tr).base =
      AbstractProtocol2ViewChange.lockstep2 codec (.local_ dest c l) := by
  simp only [AbstractProtocol2ViewChange.transition2,
      AbstractProtocol2ViewChange.wrapTransition, hb]
  rw [ite_pos' hv]

theorem vc_nextExtra_pcerts {P M Nonce : Type}
    (pcall : AbstractViewChangeVote.PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (st : AbstractViewChangeVote.StateProxy P)
    (xz : AbstractViewChangeVote.Summary)
    (tr : AbstractViewChangeVote.Transition P Nonce) :
    (AbstractViewChangeVote.nextExtra pcall crypto codec st xz tr).pcerts =
      AbstractViewChangeVote.updatePrepareCertificates pcall crypto st tr := rfl

theorem next_vc_pcerts {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)
    (dest : Nat) (c : Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hr : (restrictedTransition args).base = .local_ dest c l)
    (hv : dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true)
    (hb : ∃ ctx, args.tr.base = .local_ dest ctx l) :
    let codec2 := AbstractProtocol2ViewChange.codec2 args.codec
    let pcall := args.pcall0.second codec2
    (next args).extra.second.pcerts =
      match l with
      | .message _ src msg presigs =>
        if (match args.codec.dec
            msg with | some (.viewChange _) => True | _ => False) then
          let sigs := EnumeratedNetwork.signMessages args.crypto presigs src
          let ovote := pcall.vote msg sigs
          if ovote.isSome ∧ ovote.get!.pcert.isSome ∧
              pcall.Pcert' args.st.extra.second.priv dest msg sigs
                c.second.checkPrepareCertificate c.second.checkViewProof then
            if (c.second.checkPrepareCertificate ovote.get!.pcert.get!
                ()).isSome then
              args.st.extra.second.pcerts ∪ {(ovote.get!.pcert.get!,
                (c.second.checkPrepareCertificate
                                              ovote.get!.pcert.get! ()).get!)}
            else args.st.extra.second.pcerts
          else args.st.extra.second.pcerts
        else args.st.extra.second.pcerts
      | _ => args.st.extra.second.pcerts := by
  intro codec2 pcall
  obtain ⟨ctx, hb⟩ := hb
  rw [next_local args dest ctx l hb, extra_vc]
  have ht2 := transition2_honest args.codec
    (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2) (Nonce := Nonce)).ctx0
      args.st _ dest c l hr hv
  have hhon : dest < (AbstractProtocol2ViewChange.state2 args.st).nodes.length ∧
      (AbstractProtocol2ViewChange.state2 args.st).nodes[dest]!.isSome =
        true := by
    have hl2 := AbstractProtocol2ViewChange.nodes2_spec args.st.nodes
    simp only [AbstractProtocol2ViewChange.state2, nodes2_getElem!,
        Option.isSome_map, ← hl2]
    exact hv
  simp only [AbstractViewChangeVote.nextBase,
      AbstractViewChangeVote.nextBaseHelper_old]
  cases l with
  | interrupt =>
    have ht2' : (AbstractProtocol2ViewChange.transition2 args.codec
        (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
            (Nonce := Nonce)).ctx0 args.st
        (restrictedTransition args)).base =
          .local_ dest c.second .interrupt := by rw [ht2]; rfl
    rw [ht2']
    simp only
    rw [ite_pos' hhon, vc_nextExtra_pcerts]
    simp only [AbstractViewChangeVote.updatePrepareCertificates]
    rw [ht2']
    rfl
  | timeout t =>
    have ht2' : (AbstractProtocol2ViewChange.transition2 args.codec
        (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
            (Nonce := Nonce)).ctx0 args.st
        (restrictedTransition args)).base =
          .local_ dest c.second (.timeout t) := by rw [ht2]; rfl
    rw [ht2']
    simp only
    rw [ite_pos' hhon, vc_nextExtra_pcerts]
    simp only [AbstractViewChangeVote.updatePrepareCertificates]
    rw [ht2']
    rfl
  | message cr src msg presigs =>
    cases hdec : args.codec.dec msg with
    | none =>
      have ht2' : (AbstractProtocol2ViewChange.transition2 args.codec
          (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
              (Nonce := Nonce)).ctx0 args.st
          (restrictedTransition args)).base =
            .local_ dest c.second .interrupt := by
        rw [ht2]; simp [AbstractProtocol2ViewChange.lockstep2, hdec]
      rw [ht2']
      simp only
      rw [ite_pos' hhon, vc_nextExtra_pcerts]
      simp only [AbstractViewChangeVote.updatePrepareCertificates]
      rw [ht2']
      simp only [EnumeratedNetwork.transitionEvent, hdec]
      rfl
    | some m =>
      cases m with
      | first b =>
        have ht2' : (AbstractProtocol2ViewChange.transition2 args.codec
            (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
                (Nonce := Nonce)).ctx0 args.st
            (restrictedTransition args)).base =
              .local_ dest c.second .interrupt := by
          rw [ht2]; simp [AbstractProtocol2ViewChange.lockstep2, hdec]
        rw [ht2']
        simp only
        rw [ite_pos' hhon, vc_nextExtra_pcerts]
        simp only [AbstractViewChangeVote.updatePrepareCertificates]
        rw [ht2']
        simp only [EnumeratedNetwork.transitionEvent, hdec]
        rfl
      | second v =>
        have ht2' : (AbstractProtocol2ViewChange.transition2 args.codec
            (cVertex (M1 := M1) (M2 := M2) (P1 := P1) (P2 := P2)
                (Nonce := Nonce)).ctx0 args.st
            (restrictedTransition args)).base =
              .local_ dest c.second (.message cr src msg presigs) := by
          rw [ht2]; simp [AbstractProtocol2ViewChange.lockstep2, hdec]
        rw [ht2']
        simp only
        rw [ite_pos' hhon, vc_nextExtra_pcerts]
        simp only [AbstractViewChangeVote.updatePrepareCertificates]
        rw [ht2']
        simp only [EnumeratedNetwork.transitionEvent, AbstractViewChangeVote.proxy,
            ↓reduceIte, hdec]
        split_ifs <;> rfl

theorem vc_pcerts_field {M1 M2 P1 P2 Nonce : Type}
    (args : NextArgs M1 M2 P1 P2 Nonce)

    (h1 : QueryValidity args)
    (h2 : match args.tr.base with
      | .local_ dest _ _ => dest < args.st.nodes.length ∧
          args.st.nodes[dest]!.isSome = true
      | .global _ => True) :

    pcertsOf (next args).extra.second.pcerts =
        (abstractNextExtra args).pcerts := by
  rw [abstractNextExtra_pcerts]
  cases hb : args.tr.base with
  | global g => rw [(next_global_extra args g hb).2]
  | local_ dest ctx l =>
    rw [hb] at h2
    obtain ⟨q, -, hEL, hVC, hr⟩ := queryValidity_local args dest ctx l hb h2 h1
    rw [next_vc_pcerts args dest _ l hr h2 ⟨ctx, hb⟩]
    cases l with
    | interrupt => rfl
    | timeout t => rfl
    | message cr src msg presigs =>
      simp only [EnumeratedNetwork.transitionEvent]
      have hloc := hEL.1
      have hview := hVC.1
      simp only [AbstractEphemeralLog.CheckPrepareCertificateLocalizes,
        AbstractProtocol2ViewChange.state1,
        AbstractProtocol2ViewChange.state2] at hloc hview
      have hcc : checkPrepareCertificate args.st.extra.second.params.view
          args.st.extra.first.priv
          (args.pcall0.first (SumCodec2View.codec1 args.codec)).certx
          ctx.checkEarlierPrepareCertificate =
          LogViewImplementation.checkCertificate q.second.getView
            q.first.checkPrepareCertificate
            ctx.checkEarlierPrepareCertificate := by
        funext cert; ext u : 2
        simp only [checkPrepareCertificate,
            LogViewImplementation.checkCertificate, hview]
        split_ifs
        · exact (hloc cert).symm
        · rfl
      simp only [LogViewImplementation.context,
        LogViewImplementation.viewChangeContext,
        interpretPrivateCall, applyCodec, AbstractLogView.checkCertificate,
          interpretPrivate]
      have hq : ∀ cert, (if cert.view = args.st.extra.second.params.view then
          (args.pcall0.first (SumCodec2View.codec1 args.codec)).certx
              args.st.extra.first.priv cert
          else ctx.checkEarlierPrepareCertificate cert ()) =
          LogViewImplementation.checkCertificate q.second.getView
            q.first.checkPrepareCertificate
            ctx.checkEarlierPrepareCertificate cert () := by
        intro cert
        rw [← hcc]
        simp only [checkPrepareCertificate]
        split_ifs <;> rfl
      have hc2 : SumCodec2View.codec2 args.codec =
          AbstractProtocol2ViewChange.codec2 args.codec := rfl
      simp only [hcc, hq, hc2]
      cases hd : args.codec.dec msg with
      | none => simp
      | some m => (cases m <;> simp); split_ifs <;> simp_all [pcertsOf_insert]

end LogViewRestriction
