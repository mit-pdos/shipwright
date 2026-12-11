import Framework.Link.Implementation
import Lib4.SlotMultiview.State

open Runtime (NodeID)
open ProtocolDefinitions (ViewValue)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace SlotMultiviewRestriction

theorem setOf_singleton (k : Nat) : JoinProgram.setOf_ [k] = {k} := by
  simp [JoinProgram.setOf_, Dafny.Seq.set_]

private theorem treeOverNatContext0_iter {PP M PC NN : Type}
    {S : ProofBuilder.Sig PP PC M} {vx : ProofBuilder.Vertex S NN} :
    (ProofBuilder.treeOverNatContext0 vx).iter = [] := rfl

theorem epochTr_shape {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (e : Nat)
    (h1 : QueryMatchesDest st tr qy) :
    (epochTr pcall0 cparams crypto codec st tr qy e).abs = tr.abs e ∧
    (match tr.base with
     | .global g => (epochTr pcall0 cparams crypto codec st tr qy e).base =
         .global g
     | .local_ _ _ _ => True) ∧
    (match tr.base with
     | .local_ _ _ _ =>
       (epochTr pcall0 cparams crypto codec st tr qy e).base =
         epochBaseAt pcall0 cparams crypto codec tr qy e
     | .global _ => True) := by
  refine ⟨rfl, ?_, ?_⟩
  · rcases tr with ⟨base, abs⟩
    cases base with
    | global g => rfl
    | local_ _ _ _ => trivial
  · rcases tr with ⟨base, abs⟩
    cases base with
    | global g => trivial
    | local_ dest ctx l =>
      simp only [epochTr, epochBaseAt, simRtr, ProofBuilder.restrictTransition,
        ProofBuilder.wrapTransition, JoinNetwork.transitionAt,
          JoinNetwork.baseTransitionAt]
      have hq : qy.isSome = true ↔
          (dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) := h1
      by_cases hd : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
      · obtain ⟨q, rfl⟩ : ∃ q, qy = some q :=
            Option.isSome_iff_exists.1 (hq.2 hd)
        have hd2 : st.nodes[dest].isSome = true := by
          have := hd.2; rwa [getElem!_pos st.nodes dest hd.1] at this
        cases l with
        | interrupt =>
          simp only [hd.1, hd2, ↓reduceDIte, ↓reduceIte]
          cases hi : ctx.interrupt () <;>
            simp [SlotMultiviewImplementation.context, hi, JoinProgram.setOf_,
              Dafny.Seq.set_, epochCtxAt, EnumeratedNetwork.transitionEvent]
        | timeout time => simp [hd.1, hd2, ↓reduceDIte, ↓reduceIte, epochCtxAt,
                                SlotMultiviewImplementation.context]
        | message created src msg presigs =>
          simp only [hd.1, hd2, ↓reduceDIte, ↓reduceIte]
          simp only [SlotMultiviewImplementation.context, epochCtxAt,
              EnumeratedNetwork.transitionEvent]
          split <;> simp_all
      · have hn : qy = none := by
          cases qy
          · rfl
          · exact absurd (hq.1 rfl) hd
        subst hn
        simp only [simVertex, ProofBuilder.treeOverNatVertex,
            ite_self, dite_eq_ite]
        cases l <;> dsimp only <;> (try rw [treeOverNatContext0_iter]) <;>
          simp only [ProofBuilder.treeOverNatContext0, epochCtxAt,
          Option.isSome_none,
          Bool.false_eq_true, false_and, ↓reduceIte, ite_self, List.not_mem_nil]
        generalize codec.dec _ = o
        cases o <;> rfl

theorem round_next_params {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (stk : AbstractEphemeralBroadcast.State P)
    (trk : AbstractEphemeralBroadcast.Transition P Nonce) :
    (AbstractEphemeralBroadcast.nextBase (pcall0 codec) crypto codec
      stk trk).params = stk.extra.params := by
  rw [AbstractEphemeralBroadcast.nextBase_old]
  split
  · rfl
  · split
    · rfl
    · unfold AbstractEphemeralBroadcast.nextExtra
      split <;> rfl

theorem simRtr_base {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (tr : Transition P Nonce) (qy : Option Query) :
    (match tr.base with
     | .global g => (simRtr pcall0 cparams crypto codec tr qy).base = .global g
     | .local_ dest _ l => ∃ c,
         (simRtr pcall0 cparams crypto codec tr qy).base =
         .local_ dest c l) := by
  rcases tr with ⟨base, abs⟩
  cases base with
  | global g => rfl
  | local_ dest ctx l => exact ⟨_, rfl⟩

theorem vertex_extra_is_epochExtraNext {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce)
    (qy : Option Query) (e : Nat) (h : Dafny.IMap.Mem st.extra e) :
    ((simVertex (M := M) (P := P) (Nonce := Nonce)).extra' crypto codec pcall0)
        st (simRtr pcall0 cparams crypto codec tr qy) e =
      some (epochExtraNext pcall0 cparams crypto codec st tr qy e h) := by
  simp only [simVertex, ProofBuilder.treeOverNatVertex]
  rw [ProofBuilderImplementation.treeOverNatVertexExtra_at _ _ _ _ _ _ e h]
  simp only [ProofBuilder.treeOverNatVertexExtraKey, epochExtraNext,
    epochTr, epochSt,
    AbstractEphemeralBroadcast.spec, ProofBuilder.treeOverNatContext0]
  congr 1
  split <;> split <;> simp_all

theorem step_extra {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    (∀ e, Dafny.IMap.Mem st'.extra e ↔ Dafny.IMap.Mem st.extra e) ∧
    (FrozenTick pcall0 cparams crypto codec st tr → st' = st) ∧
    (¬ FrozenTick pcall0 cparams crypto codec st tr →
      ∀ (e : Nat) (h : Dafny.IMap.Mem st.extra e), st'.extra e =
          some (epochExtraNext pcall0 cparams crypto codec st tr qy e h)) := by
  simp only [simNext]
  generalize hst' : ProofBuilder.next _ _ _ _ _ = st'
  have hmem : ∀ e, Dafny.IMap.Mem
      (((simVertex (M := M) (P := P) (Nonce := Nonce)).extra'
          crypto codec pcall0)
      st (simRtr pcall0 cparams crypto codec tr qy)) e ↔
        Dafny.IMap.Mem st.extra e := by
    intro e
    simp only [simVertex, ProofBuilder.treeOverNatVertex]
    exact ProofBuilderImplementation.treeOverNatVertexExtra_mem _
        _ _ _ _ _ e
  have hb := simRtr_base pcall0 cparams crypto codec tr qy
  rcases tr with ⟨base, abs⟩
  cases base with
  | global g =>
    simp only at hb
    cases g with
    | noop =>
      have hst : st' =
          st := by rw [← hst']; exact
                    ProofBuilderImplementation.abstract_next_noop _ _ _ _ _ hb
      have hn : ¬ FrozenTick pcall0 cparams crypto codec st
          (⟨.global .noop, abs⟩ : Transition P Nonce) :=
          fun h => by simp [FrozenTick] at h
      refine ⟨fun e => by rw [hst], fun _ => hst, fun _ e h => ?_⟩
      rw [hst, Dafny.IMap.get_eq st.extra e h]
      simp only [epochExtraNext, epochTr]
      rfl
    | stabilize =>
      have hx : st'.extra = _ :=
        hst' ▸ ProofBuilderImplementation.abstract_next_global_extra _ _ _ _ _ _
        hb (by simp) (by simp)
      have hn : ¬ FrozenTick pcall0 cparams crypto codec st
          (⟨.global .stabilize, abs⟩ : Transition P Nonce) :=
          fun h => by simp [FrozenTick] at h
      refine
          ⟨fun e => by rw [hx]; exact hmem e, fun h => absurd h hn,
                        fun _ e h => ?_⟩
      rw [hx]; exact vertex_extra_is_epochExtraNext pcall0 cparams crypto
          codec st _ qy e h
    | tick =>
      by_cases ht : (simVertex (P := P) (M := M) (Nonce := Nonce)).Tickp st
      · have hx : st'.extra = _ :=
          hst' ▸ ProofBuilderImplementation.abstract_next_global_extra _ _ _ _ _
          _ hb (by simp) (fun _ => ht)
        have hn : ¬ FrozenTick pcall0 cparams crypto codec st
            (⟨.global .tick, abs⟩ : Transition P Nonce) := fun h => h.2 ht
        refine
            ⟨fun e => by rw [hx]; exact hmem e, fun h => absurd h hn,
                          fun _ e h => ?_⟩
        rw [hx]; exact vertex_extra_is_epochExtraNext pcall0 cparams crypto
            codec st _ qy e h
      · have hst : st' = st := by
          rw [← hst']
          unfold ProofBuilder.next
          rw [hb]
          simp [ht]
        have hf : FrozenTick pcall0 cparams crypto codec st
            (⟨.global .tick, abs⟩ : Transition P Nonce) := ⟨trivial, ht⟩
        exact ⟨fun e => by rw [hst], fun _ => hst, fun h => absurd hf h⟩
  | local_ dest ctx l =>
    obtain ⟨c, hc⟩ := hb
    have hst := ProofBuilderImplementation.abstract_next_local
      (simVertex (P := P) (M := M) (Nonce := Nonce)).Tickp
      ((simVertex (P := P) (M := M) (Nonce := Nonce)).extra'
          crypto codec pcall0)
      ((simVertex (P := P) (M := M) (Nonce := Nonce)).node' crypto codec pcall0)
        st _ dest c l hc
    have hn : ¬ FrozenTick pcall0 cparams crypto codec st
        (⟨.local_ dest ctx l, abs⟩ : Transition P Nonce) :=
        fun h => by simp [FrozenTick] at h
    refine ⟨fun e => ?_, fun h => absurd h hn, fun _ e h => ?_⟩
    · rw [← hst', hst]; exact hmem e
    · rw [← hst', hst]; exact vertex_extra_is_epochExtraNext pcall0 cparams
          crypto codec st _ qy e h

theorem step_nodes_shape {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    st'.stable = (st.stable ||
        (match tr.base with | .global .stabilize => true | _ => false)) ∧
    st'.nodes.length = st.nodes.length ∧
    (∀ id : NodeID, id < st.nodes.length → st'.nodes[id]!.isSome =
        st.nodes[id]!.isSome) ∧
    ((match tr.base with | .global _ => True | .local_ _ _ _ => False) →
        st'.nodes = st.nodes) := by
  simp only [simNext]
  have hb := simRtr_base pcall0 cparams crypto codec tr qy
  rcases tr with ⟨base, abs⟩
  cases base with
  | global g =>
    simp only at hb
    unfold ProofBuilder.next
    rw [hb]
    cases g <;> split_ifs <;> simp_all
  | local_ dest ctx l =>
    obtain ⟨c, hc⟩ := hb
    rw [ProofBuilderImplementation.abstract_next_local
      (simVertex (P := P) (M := M) (Nonce := Nonce)).Tickp
      ((simVertex (P := P) (M := M) (Nonce := Nonce)).extra'
          crypto codec pcall0)
      ((simVertex (P := P) (M := M) (Nonce := Nonce)).node' crypto codec pcall0)
        st _ dest c l hc]
    refine ⟨by simp, ProofBuilder.nextNodes_spec _ _ _, fun id hid => ?_,
                fun h => h.elim⟩
    have hid' : id < (ProofBuilder.nextNodes
        ((simVertex (P := P) (M := M) (Nonce := Nonce)).node'
            crypto codec pcall0)
        st
        (simRtr pcall0 cparams crypto codec ⟨.local_ dest ctx l, abs⟩
            qy)).length := by
      rw [ProofBuilder.nextNodes_spec]; exact hid
    simp only
    rw [getElem!_pos _ id hid', getElem!_pos st.nodes id hid,
      ProofBuilderImplementation.nextNodes_at _ _ _ id hid' hid]
    cases st.nodes[id] <;> rfl

theorem vertex_node_is_epochNodeNext {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce)
    (qy : Option Query) (id : NodeID) (node : Node) (e : Nat)
    (h : Dafny.IMap.Mem st.extra e) (hn : Dafny.IMap.Mem node e) :
    ((simVertex (M := M) (P := P) (Nonce := Nonce)).node' crypto codec pcall0)
        st (simRtr pcall0 cparams crypto codec tr qy) id node e =
      some (epochNodeNext pcall0 cparams crypto codec st tr qy id
          (Dafny.IMap.get node e hn) e h) := by
  simp only [simVertex, ProofBuilder.treeOverNatVertex]
  rw [ProofBuilderImplementation.treeOverNatVertexNode_at _ _ _ _ _ _
      _ _ e h hn]
  simp only [ProofBuilder.treeOverNatVertexNodeKey, epochNodeNext,
    epochTr, epochSt,
    AbstractEphemeralBroadcast.spec, ProofBuilder.treeOverNatContext0]
  congr 1
  split <;> split <;> simp_all

theorem stepNode_key {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (e : Nat)
    (h1 : match tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h2 : HonestAt st id) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    st'.nodes.length = st.nodes.length ∧
    st'.nodes[id]!.isSome = true ∧
    (Dafny.IMap.Mem st'.nodes[id]!.get! e ↔
      Dafny.IMap.Mem st.extra e ∧ Dafny.IMap.Mem st.nodes[id]!.get! e) ∧
    (∀ (he : Dafny.IMap.Mem st.extra e)
      (hn : Dafny.IMap.Mem st.nodes[id]!.get! e), (st'.nodes[id]!.get! e).get! =
        epochNodeNext pcall0 cparams crypto codec st tr qy id
          (Dafny.IMap.get st.nodes[id]!.get! e hn) e he) := by
  simp only [simNext]
  have hb := simRtr_base pcall0 cparams crypto codec tr qy
  rcases tr with ⟨base, abs⟩
  cases base with
  | global g => exact h1.elim
  | local_ dest ctx l =>
    obtain ⟨c, hc⟩ := hb
    rw [ProofBuilderImplementation.abstract_next_local
      (simVertex (P := P) (M := M) (Nonce := Nonce)).Tickp
      ((simVertex (P := P) (M := M) (Nonce := Nonce)).extra'
          crypto codec pcall0)
      ((simVertex (P := P) (M := M) (Nonce := Nonce)).node' crypto codec pcall0)
        st _ dest c l hc]
    obtain ⟨hid, hs⟩ := h2
    have hid' : id < (ProofBuilder.nextNodes
        ((simVertex (P := P) (M := M) (Nonce := Nonce)).node'
            crypto codec pcall0)
        st
        (simRtr pcall0 cparams crypto codec ⟨.local_ dest ctx l, abs⟩
            qy)).length := by
      rw [ProofBuilder.nextNodes_spec]; exact hid
    obtain ⟨n, hn⟩ : ∃ n, st.nodes[id] = some n := by
      rw [getElem!_pos st.nodes id hid] at hs
      exact Option.isSome_iff_exists.1 hs
    have hnode :
        st.nodes[id]!.get! = n := by rw [getElem!_pos st.nodes id hid, hn]; rfl
    have hnext : (ProofBuilder.nextNodes
        ((simVertex (P := P) (M := M) (Nonce := Nonce)).node'
            crypto codec pcall0)
        st
        (simRtr pcall0 cparams crypto codec
            ⟨.local_ dest ctx l, abs⟩ qy))[id]! =
        some (((simVertex (P := P) (M := M) (Nonce := Nonce)).node' crypto
          codec pcall0) st
          (simRtr pcall0 cparams crypto codec ⟨.local_ dest ctx l, abs⟩ qy) id
            n) := by
      rw [getElem!_pos _ id hid', ProofBuilderImplementation.nextNodes_at _
          _ _ id hid' hid]
      simp only [hn]
    simp only
    rw [hnext, hnode]
    refine ⟨ProofBuilder.nextNodes_spec _ _ _, rfl, ?_, fun he hn' => ?_⟩
    · simp only [Option.get!_some, simVertex, ProofBuilder.treeOverNatVertex]
      exact ProofBuilderImplementation.treeOverNatVertexNode_mem _ _ _
          _ _ _ _ _ e
    · simp only [Option.get!_some]
      rw [vertex_node_is_epochNodeNext pcall0 cparams crypto codec st _
          qy id n e he hn']
      rfl

theorem leaders_step {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    interpretParams st' = interpretParams st ∧
    ∀ k : Nat, LeaderOk st' k ↔ LeaderOk st k := by
  intro st'
  obtain ⟨hmem, hfr, hstep⟩ := step_extra pcall0 cparams crypto codec st tr qy
  obtain ⟨_, hlen, hsome, _⟩ :=
      step_nodes_shape pcall0 cparams crypto codec st tr qy
  have h0 : Dafny.IMap.Mem st.extra 0 := h1.1 0
  have hP : interpretParams st' = interpretParams st := by
    by_cases hf : FrozenTick pcall0 cparams crypto codec st tr
    · rw [show st' = st from hfr hf]
    · have h0' : Dafny.IMap.Mem st'.extra 0 := (hmem 0).2 h0
      have hx := hstep hf 0 h0
      have hg : Dafny.IMap.get st'.extra 0 h0' =
          epochExtraNext pcall0 cparams crypto codec st tr qy 0 h0 := by
        have := Dafny.IMap.get_eq st'.extra 0 h0'
        rw [hx] at this; exact (Option.some.inj this).symm
      have hpar :
          (epochExtraNext pcall0 cparams crypto codec st tr qy 0 h0).params =
          (Dafny.IMap.get st.extra 0 h0).params := by
        simp only [epochExtraNext]
        split
        · rfl
        · exact round_next_params pcall0 crypto _ _ _
      simp only [interpretParams, h0, h0', dite_true, hg, hpar]
  refine ⟨hP, fun k => ?_⟩
  simp only [LeaderOk]
  rw [hP, hlen]
  constructor
  · rintro ⟨hl, hs⟩; exact ⟨hl, by rw [← hsome _ hl]; exact hs⟩
  · rintro ⟨hl, hs⟩; exact ⟨hl, by rw [hsome _ hl]; exact hs⟩

theorem ast_facts {M P : Type} (codec : Codec.Bytes (Message M))
    (st : State P) :
    let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtra
      interpretNode st
    ast.stable = st.stable ∧
    ast.time = st.time ∧
    ast.delay = st.delay ∧
    ast.extra = interpretExtraAt st ∧
    ast.nodes.length = st.nodes.length ∧
    (∀ i : Nat, i < st.nodes.length → ast.nodes[i]! =
        (if st.nodes[i]!.isSome =
            true then some (interpretNodeAt st.nodes[i]!.get!) else none)) := by
  refine ⟨rfl, rfl, rfl, rfl, by simp [ProofBuilder.semiInterpretStateExtra,
    ProofBuilder.semiInterpretNodes], fun i hi => ?_⟩
  have hi' :
      i < (ProofBuilder.semiInterpretNodes interpretNode codec st).length := by
    simpa [ProofBuilder.semiInterpretNodes] using hi
  simp only [ProofBuilder.semiInterpretStateExtra]
  rw [getElem!_pos _ i hi', getElem!_pos _ i hi]
  simp only [ProofBuilder.semiInterpretNodes, Dafny.Seq.getElem_gen,
      Fin.getElem_fin]
  cases st.nodes[i] <;> rfl

theorem epoch_nodes {P : Type} (st : State P) (e : Nat) (h1 : InvarAt st) :
    ∃ h : Dafny.IMap.Mem st.extra e,
      (epochSt st e h).nodes.length = st.nodes.length ∧
      ∀ i : Nat, i < st.nodes.length →
        if st.nodes[i]!.isSome = true then
          ∃ hn : Dafny.IMap.Mem st.nodes[i]!.get! e,
            (epochSt st e h).nodes[i]! =
              some (Dafny.IMap.get st.nodes[i]!.get! e hn)
        else
          (epochSt st e h).nodes[i]! = none := by
  refine ⟨h1.1 e, by simp [epochSt, ProofBuilder.nodesOverNat], fun i hi => ?_⟩
  have hi' : i < (ProofBuilder.nodesOverNat st.nodes e).length := by
    simpa [ProofBuilder.nodesOverNat] using hi
  have hin := h1.2.1 i e
  simp only [epochSt]
  rw [getElem!_pos (ProofBuilder.nodesOverNat st.nodes e) i hi']
  simp only [ProofBuilder.nodesOverNat, Dafny.Seq.getElem_gen, Fin.getElem_fin]
  rw [getElem!_pos st.nodes i hi] at hin ⊢
  cases hn : st.nodes[i] with
  | none => simp
  | some m =>
    have hm : Dafny.IMap.Mem m e := by simpa [hn] using hin ⟨hi, by simp [hn]⟩
    simp [hm]

theorem leader_match {P : Type} (st : State P) (e : Nat) (h1 : InvarAt st) :
    ∃ h : Dafny.IMap.Mem st.extra e,
      AbstractEphemeralBroadcast.leader (Dafny.IMap.get st.extra e h).params
          (epochSt st e h).nodes.length =
        AbstractSlotMultiview.leader (interpretParams st) st.nodes.length e ∧
      (let l := AbstractEphemeralBroadcast.leader
          (Dafny.IMap.get st.extra e h).params (epochSt st e h).nodes.length
       (l < (epochSt st e h).nodes.length ∧
         (epochSt st e h).nodes[l]!.isSome = true) ↔ LeaderOk st e) := by
  obtain ⟨h, hlen, hnodes⟩ := epoch_nodes st e h1
  obtain ⟨h0, hp⟩ := h1.2.2 e h
  have hL :
      AbstractEphemeralBroadcast.leader (Dafny.IMap.get st.extra e h).params
      (epochSt st e h).nodes.length =
      AbstractSlotMultiview.leader (interpretParams st) st.nodes.length e := by
    simp only [AbstractEphemeralBroadcast.leader, AbstractSlotMultiview.leader,
      interpretParams, hp, hlen, h0, dite_true]
  refine ⟨h, hL, ?_⟩
  simp only [LeaderOk]
  rw [hL, hlen]
  constructor
  · rintro ⟨hl, hs⟩
    refine ⟨hl, ?_⟩
    have := hnodes _ hl
    split at this
    · assumption
    · rw [this] at hs; simp at hs
  · rintro ⟨hl, hs⟩
    refine ⟨hl, ?_⟩
    have := hnodes _ hl
    simp only [hs, ↓reduceIte] at this
    obtain ⟨_, hx⟩ := this
    rw [hx]; rfl

theorem commit_seqMatch_sub_honest
    (nodes : List (Option AbstractEphemeralBroadcast.Node))
    (v : Option ViewValue) (hv : v.isSome = true) : Partition.sub_
      (SpecLibrary.seqMatch (AbstractEphemeralBroadcast.nodesCommitSends nodes)
      v) (AbstractEphemeralBroadcast.seqHonest nodes) = true := by
  rw [Partition.sub_iff]
  refine ⟨by simp [SpecLibrary.seqMatch,
              AbstractEphemeralBroadcast.nodesCommitSends,
    AbstractEphemeralBroadcast.seqHonest, EnumeratedNetwork.honestNodes],
              fun i h h' hi => ?_⟩
  simp [SpecLibrary.seqMatch, AbstractEphemeralBroadcast.nodesCommitSends] at hi
  simp only [AbstractEphemeralBroadcast.seqHonest, EnumeratedNetwork.honestNodes,
      List.getElem_map]
  split at hi
  · rename_i hc; exact hc
  · subst hi; simp at hv

theorem nodesCommitSends_unique
    (nodes : List (Option AbstractEphemeralBroadcast.Node))
    (j : NodeID) (h1 : j < nodes.length) (h2 : (SpecLibrary.honestMajorities
      (Partition.count (AbstractEphemeralBroadcast.seqHonest nodes))
      (AbstractEphemeralBroadcast.nodesCommitSends nodes))[j]! = true)
    (h3 : (AbstractEphemeralBroadcast.nodesCommitSends nodes)[j]!.isSome =
        true) : AbstractEphemeralBroadcast.computeCommitSend nodes =
      (AbstractEphemeralBroadcast.nodesCommitSends nodes)[j]! := by
  unfold NodeID at *
  set hpart := AbstractEphemeralBroadcast.seqHonest nodes with hhpart
  set sends := AbstractEphemeralBroadcast.nodesCommitSends nodes with hsends
  set hm := SpecLibrary.honestMajorities (Partition.count hpart) sends with hhm
  have hlen : sends.length = nodes.length := by
    simp [hsends, AbstractEphemeralBroadcast.nodesCommitSends]
  have hmlen : hm.length =
      nodes.length := by simp [hhm, SpecLibrary.honestMajorities, hlen]
  have hkj : SeqUtil.find hm ≤ j :=
      SeqUtil.find_le_of_getElem! hm j (by omega) h2
  set k := SeqUtil.find hm with hk
  have hkl : k < nodes.length := by omega
  have hmk : hm[k]! = true := by
    rw [getElem!_pos hm k (by omega)]; exact (SeqUtil.find_spec hm).2 (by omega)
  have unpack : ∀ i, i < nodes.length → hm[i]! = true →
      sends[i]!.isSome = true ∧ Quorum.majority (Partition.count hpart)
          (Partition.count (SpecLibrary.seqMatch sends sends[i]!)) = true := by
    intro i hi hmi
    rw [getElem!_pos hm i (by omega)] at hmi
    rw [getElem!_pos sends i (by omega)]
    simpa [hhm, SpecLibrary.honestMajorities] using hmi
  obtain ⟨hsk, mk⟩ := unpack k hkl hmk
  obtain ⟨-, mj⟩ := unpack j h1 h2
  obtain ⟨i, hi, hij, hik⟩ :=
    Partition.majorities_intersect _ _ _ (commit_seqMatch_sub_honest nodes _ h3)
    (commit_seqMatch_sub_honest nodes _ hsk) mj mk
  have match_at : ∀ v, (SpecLibrary.seqMatch sends v)[i]! = true →
      sends[i]! = v := by
    intro v hv
    have hil : i < sends.length := by simpa [SpecLibrary.seqMatch] using hi
    rw [getElem!_pos _ i (by simpa [SpecLibrary.seqMatch] using hil)] at hv
    rw [getElem!_pos sends i hil]
    simpa [SpecLibrary.seqMatch] using hv
  have hjk : sends[j]! = sends[k]! :=
      (match_at _ hij).symm.trans (match_at _ hik)
  rw [hjk]
  have hsk' := hsk
  rw [getElem!_pos sends k (by omega)] at hsk' ⊢
  simp only [hsends, AbstractEphemeralBroadcast.nodesCommitSends,
      Dafny.Seq.getElem_gen] at hsk' ⊢
  simp only [AbstractEphemeralBroadcast.computeCommitSend_eq, ← hhpart,
      ← hsends, ← hhm, ← hk]
  split at hsk'
  next hc =>
    simp only [Fin.getElem_fin] at hc ⊢
    rw [getElem!_pos nodes k hkl]
    simp [hkl, hc]
  · simp at hsk'

theorem nodesCommitSends_at
    (nodes : List (Option AbstractEphemeralBroadcast.Node)) (i : Nat)
    (hi : i < nodes.length) :
    (AbstractEphemeralBroadcast.nodesCommitSends nodes)[i]! =
      if nodes[i]!.isSome = true then nodes[i]!.get!.cvote else none := by
  rw [getElem!_pos _ i
    (by simpa [AbstractEphemeralBroadcast.nodesCommitSends] using hi),
    getElem!_pos nodes i hi]
  simp only [AbstractEphemeralBroadcast.nodesCommitSends, Dafny.Seq.getElem_gen,
      Fin.getElem_fin]

theorem nodesCommitSends_persist
    (nodes nodes' : List (Option AbstractEphemeralBroadcast.Node))
    (h1 : nodes'.length = nodes.length)
    (h2 : ∀ i : Nat, i < nodes.length → nodes'[i]!.isSome = nodes[i]!.isSome)
    (h3 : ∀ i : Nat, i < nodes.length ∧ nodes[i]!.isSome = true ∧
      nodes[i]!.get!.cvote.isSome = true →
        nodes'[i]!.get!.cvote = nodes[i]!.get!.cvote)
    (i : Nat) (hi : i < nodes.length)
    (hs : (AbstractEphemeralBroadcast.nodesCommitSends nodes)[i]!.isSome =
        true) : (AbstractEphemeralBroadcast.nodesCommitSends nodes')[i]! =
      (AbstractEphemeralBroadcast.nodesCommitSends nodes)[i]! := by
  rw [nodesCommitSends_at nodes i hi] at hs ⊢
  rw [nodesCommitSends_at nodes' i (by omega)]
  split at hs
  next hc =>
    have hp := h3 i ⟨hi, hc, hs⟩
    rw [h2 i hi, hp]
  · simp at hs

theorem computeCommitSend_monotone
    (nodes nodes' : List (Option AbstractEphemeralBroadcast.Node))
    (h1 : nodes'.length = nodes.length)
    (h2 : ∀ i : Nat, i < nodes.length → nodes'[i]!.isSome = nodes[i]!.isSome)
    (h3 : ∀ i : Nat, i < nodes.length ∧ nodes[i]!.isSome = true ∧
      nodes[i]!.get!.cvote.isSome = true →
        nodes'[i]!.get!.cvote = nodes[i]!.get!.cvote) :
    (AbstractEphemeralBroadcast.computeCommitSend nodes).isSome = true →
      AbstractEphemeralBroadcast.computeCommitSend nodes' =
        AbstractEphemeralBroadcast.computeCommitSend nodes := by
  intro hc
  have hhon : AbstractEphemeralBroadcast.seqHonest nodes' =
      AbstractEphemeralBroadcast.seqHonest nodes := by
    apply List.ext_getElem
    · simp [AbstractEphemeralBroadcast.seqHonest, EnumeratedNetwork.honestNodes, h1]
    · intro i hi hi'
      have hil : i < nodes.length := by
        simpa [AbstractEphemeralBroadcast.seqHonest, EnumeratedNetwork.honestNodes]
          using hi'
      have := h2 i hil
      rw [getElem!_pos nodes' i (by omega), getElem!_pos nodes i hil] at this
      simpa [AbstractEphemeralBroadcast.seqHonest, EnumeratedNetwork.honestNodes]
          using this
  set honest :=
      Partition.count (AbstractEphemeralBroadcast.seqHonest nodes) with hhonest
  set sends := AbstractEphemeralBroadcast.nodesCommitSends nodes with hsends
  set sends' := AbstractEphemeralBroadcast.nodesCommitSends nodes' with hsends'
  set hm := SpecLibrary.honestMajorities honest sends with hhm
  set id := SeqUtil.find hm with hid
  have hcs : AbstractEphemeralBroadcast.computeCommitSend nodes =
      if id < nodes.length ∧ nodes[id]!.isSome then nodes[id]!.get!.cvote else none :=
    AbstractEphemeralBroadcast.computeCommitSend_eq nodes
  rw [hcs] at hc ⊢
  split at hc
  next hcond =>
    simp only [hcond, and_self, ↓reduceIte]
    have hidl := hcond.1
    have hsid : sends[id]! = nodes[id]!.get!.cvote := by
      rw [hsends, nodesCommitSends_at nodes id hidl]
      simp only [hcond.2, ↓reduceIte]
    have hlen : sends.length = nodes.length := by
      simp [hsends, AbstractEphemeralBroadcast.nodesCommitSends]
    have hmlen : hm.length =
        nodes.length := by simp [hhm, SpecLibrary.honestMajorities, hlen]
    have hmid : hm[id]! = true := by
      rw [getElem!_pos hm id (by omega)]; exact
          (SeqUtil.find_spec hm).2 (by omega)
    have hmaj : Quorum.majority honest
        (Partition.count (SpecLibrary.seqMatch sends sends[id]!)) = true := by
      rw [getElem!_pos hm id (by omega)] at hmid
      rw [getElem!_pos sends id (by omega)]
      simp only [hhm, SpecLibrary.honestMajorities, Dafny.Seq.getElem_gen,
        Fin.getElem_fin, Bool.and_eq_true] at hmid
      exact hmid.2
    have hpers := nodesCommitSends_persist nodes nodes' h1 h2 h3
    have hsid' : sends'[id]! = sends[id]! :=
        hpers id hidl (by rw [hsid]; exact hc)
    have hsub : Partition.sub_ (SpecLibrary.seqMatch sends sends[id]!)
        (SpecLibrary.seqMatch sends' sends'[id]!) = true := by
      rw [Partition.sub_iff]
      refine ⟨by simp [SpecLibrary.seqMatch, hsends, hsends',
        AbstractEphemeralBroadcast.nodesCommitSends, h1], fun i h h' hi => ?_⟩
      have hil :
          i < nodes.length := by simpa [SpecLibrary.seqMatch, hlen] using h
      simp only [SpecLibrary.seqMatch, Dafny.Seq.getElem_gen, Fin.getElem_fin,
        decide_eq_true_eq] at hi ⊢
      rw [← getElem!_pos sends i (by omega)] at hi
      rw [← getElem!_pos sends' i (by simpa [hsends',
                                       AbstractEphemeralBroadcast.nodesCommitSends,
        h1] using hil), hsid', hpers i hil (by rw [hi, hsid]; exact hc), hi]
    have hmaj' : Quorum.majority honest
        (Partition.count (SpecLibrary.seqMatch sends' sends'[id]!)) = true := by
      have hle := Partition.less_eq _ _ hsub
      simp only [Quorum.majority, decide_eq_true_eq] at hmaj ⊢
      omega
    have hm' : (SpecLibrary.honestMajorities
        (Partition.count (AbstractEphemeralBroadcast.seqHonest nodes'))
          sends')[id]! = true := by
      rw [hhon, ← hhonest]
      have hl' : id < sends'.length := by
        simp [hsends', AbstractEphemeralBroadcast.nodesCommitSends, h1]; omega
      rw [getElem!_pos _ id (by simpa [SpecLibrary.honestMajorities] using hl')]
      simp only [SpecLibrary.honestMajorities, Dafny.Seq.getElem_gen,
        Fin.getElem_fin, Bool.and_eq_true]
      rw [← getElem!_pos sends' id hl', hsid', hsid]
      refine ⟨hc, ?_⟩
      rw [← hsid, ← hsid']; exact hmaj'
    have := nodesCommitSends_unique nodes' id (by rw [h1]; exact hidl) hm'
      (by rw [hsid', hsid]; exact hc)
    rw [this, hsid', hsid]
  · simp at hc

theorem computeCommitSend_same
    (nodes nodes' : List (Option AbstractEphemeralBroadcast.Node))
    (h1 : nodes'.length = nodes.length)
    (h2 : ∀ i : Nat, i < nodes.length → nodes'[i]!.isSome = nodes[i]!.isSome)
    (h3 : ∀ i : Nat, i < nodes.length ∧ nodes[i]!.isSome = true →
      nodes'[i]!.get!.cvote = nodes[i]!.get!.cvote) :
    AbstractEphemeralBroadcast.computeCommitSend nodes' =
      AbstractEphemeralBroadcast.computeCommitSend nodes := by
  by_cases hc :
      (AbstractEphemeralBroadcast.computeCommitSend nodes).isSome = true
  · exact computeCommitSend_monotone nodes nodes' h1 h2
        (fun i hi => h3 i ⟨hi.1, hi.2.1⟩) hc
  · by_cases hc' :
        (AbstractEphemeralBroadcast.computeCommitSend nodes').isSome = true
    · exact (computeCommitSend_monotone nodes' nodes h1.symm
        (fun i hi => (h2 i (by omega)).symm)
        (fun i hi =>
            (h3 i ⟨by omega, by rw [← h2 i (by omega)]; exact hi.2.1⟩).symm)
          hc').symm
    · simp only [Option.not_isSome_iff_eq_none] at hc hc'
      rw [hc, hc']

theorem nextExtra_local {P M Nonce : Type}
    (pcall : AbstractEphemeralBroadcast.PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (sp : AbstractEphemeralBroadcast.StateProxy P)
    (xz' : AbstractEphemeralBroadcast.Summary)
    (dest : NodeID) (ctx : EphemeralBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractEphemeralBroadcast.ExtraTransition P) :
    let trk : AbstractEphemeralBroadcast.Transition P Nonce :=
      ⟨.local_ dest ctx l, abs⟩
    let x' := AbstractEphemeralBroadcast.nextExtra pcall crypto codec sp xz' trk
    let u := ctx.unseal_
    let evt := EnumeratedNetwork.transitionEvent crypto trk.base
    let ctrl := ctx.interrupt ()
    let lret : Prop := AbstractEphemeralBroadcast.Retiring sp.time trk ∧
      sp.leaderok = true ∧
      dest = AbstractEphemeralBroadcast.leader sp.extra.params sp.size
    x'.params = sp.extra.params ∧
    AbstractEphemeralBroadcast.CheckCertificateMonotonic pcall.certx
      sp.extra.priv x'.priv ∧
    AbstractEphemeralBroadcast.CheckCertificateMonotonic pcall.ccertx
      sp.extra.priv x'.priv ∧
    (¬ lret ∧ sp.extra.send.isSome = true → x'.send = sp.extra.send) ∧
    (lret →
      if sp.extra.send.isSome = true ∧
          (sp.xz.voted = true ∨ abs.send = some (sp.extra.send.get!.1, none))
      then x'.send =
            some (sp.extra.send.get!.1, none) else x'.send.isNone = true) ∧
    (¬ lret ∧ sp.extra.send.isNone = true ∧ x'.send.isSome = true →
      (AbstractEphemeralBroadcast.HonestSendTransitionOk sp trk ∧
        (match ctrl with
         | .send val proof _ => x'.send = some (val, some proof)
         | _ => False)) ∨
      (AbstractEphemeralBroadcast.MaliciousSendTransitionOk pcall
        crypto sp trk ∧
        (match evt with
         | .message msg sigs =>
           x'.send = some
               ((u (pcall.pproof u sp.extra.priv dest msg sigs).get! ()).get!.1,
               none)
         | _ => False))) ∧
    (¬ lret ∧ AbstractEphemeralBroadcast.HonestSendTransitionOk sp trk →
      match ctrl with
      | .send val proof _ => x'.send = some (val, some proof)
      | _ => True) ∧
    (AbstractEphemeralBroadcast.Retiring sp.time trk → x'.deadline =
        (if ¬ lret ∧ abs.deadline.isSome = true ∧
            (if sp.extra.deadline.isSome = true then
               abs.deadline = sp.extra.deadline ∨
               (sp.time ≤ abs.deadline.get! ∧ abs.deadline.get! ≤
                   sp.extra.deadline.get!)
             else AbstractEphemeralBroadcast.ValidAcquireDeadline abs.deadline
                   sp.time sp.delay)
         then abs.deadline else none)) := by
  intro trk x' u evt ctrl lret
  have hlr : ((decide (AbstractEphemeralBroadcast.Retiring sp.time trk) &&
      sp.leaderok && decide
        (dest = AbstractEphemeralBroadcast.leader sp.extra.params sp.size)) =
        true) ↔ lret := by
    simp [lret, Bool.and_eq_true]; tauto
  simp only [trk] at hlr
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show AbstractEphemeralBroadcast.CheckCertificateMonotonic _ _
        (if _ then _ else _)
    by_cases hm : AbstractEphemeralBroadcast.CheckCertificateMonotonic
        pcall.certx sp.extra.priv abs.priv ∧
          AbstractEphemeralBroadcast.CheckCertificateMonotonic
          pcall.ccertx sp.extra.priv
        abs.priv
    · rw [ite_eq_left hm]; exact hm.1
    · rw [ite_eq_right hm]; intro c hc; rfl
  · show AbstractEphemeralBroadcast.CheckCertificateMonotonic _ _
        (if _ then _ else _)
    by_cases hm : AbstractEphemeralBroadcast.CheckCertificateMonotonic
        pcall.certx sp.extra.priv abs.priv ∧
          AbstractEphemeralBroadcast.CheckCertificateMonotonic
          pcall.ccertx sp.extra.priv
        abs.priv
    · rw [ite_eq_left hm]; exact hm.2
    · rw [ite_eq_right hm]; intro c hc; rfl
  · rintro ⟨hl, hs⟩
    simp only [x', AbstractEphemeralBroadcast.nextExtra, trk]
    have : ¬ ((decide (AbstractEphemeralBroadcast.Retiring sp.time trk) &&
      sp.leaderok && decide
        (dest = AbstractEphemeralBroadcast.leader sp.extra.params sp.size)) =
        true) :=
      fun h => hl (hlr.1 h)
    simp only [trk] at this
    simp only [this, Bool.false_eq_true, ↓reduceIte,
        AbstractEphemeralBroadcast.nextSend, hs]
  · intro hl
    simp only [x', AbstractEphemeralBroadcast.nextExtra, trk]
    simp only [hlr.2 hl, ↓reduceIte]
    split
    · rfl
    · rfl
  · rintro ⟨hl, hs, hs'⟩
    simp only [x', AbstractEphemeralBroadcast.nextExtra, trk] at hs' ⊢
    have : ¬ ((decide (AbstractEphemeralBroadcast.Retiring sp.time trk) &&
      sp.leaderok && decide
        (dest = AbstractEphemeralBroadcast.leader sp.extra.params sp.size)) =
        true) :=
      fun h => hl (hlr.1 h)
    simp only [trk] at this
    simp only [this, Bool.false_eq_true, ↓reduceIte,
        AbstractEphemeralBroadcast.nextSend] at hs' ⊢
    simp only [Option.isNone_iff_eq_none] at hs
    simp only [hs, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hs' ⊢
    by_cases hho : AbstractEphemeralBroadcast.HonestSendTransitionOk sp
        { base := EnumeratedNetwork.Transition.local_ dest ctx l, abs := abs }
    · left
      refine ⟨hho, ?_⟩
      simp only [hho, ↓reduceIte] at hs' ⊢
      have hc := hho.2.2.2.2
      revert hs' hc
      simp only [ctrl]
      generalize ctx.interrupt () = ci
      rcases ci with _ | ⟨val, proof, _⟩ | _ <;> simp
    · right
      simp only [hho, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]
          at hs' ⊢
      by_cases hmo :
          AbstractEphemeralBroadcast.MaliciousSendTransitionOk pcall crypto sp
          { base := EnumeratedNetwork.Transition.local_ dest ctx l, abs := abs }
      · refine ⟨hmo, ?_⟩
        simp only [hmo, ↓reduceIte] at hs' ⊢
        revert hs'
        simp only [evt, trk, u]
        rcases EnumeratedNetwork.transitionEvent crypto
            (EnumeratedNetwork.Transition.local_ dest ctx l) with
          _ | ⟨msg, sigs⟩ | _ <;> simp
      · simp only [hmo, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]
            at hs'
  · rintro ⟨hl, hho⟩
    simp only [x', AbstractEphemeralBroadcast.nextExtra, trk]
    have : ¬ ((decide (AbstractEphemeralBroadcast.Retiring sp.time trk) &&
      sp.leaderok && decide
        (dest = AbstractEphemeralBroadcast.leader sp.extra.params sp.size)) =
        true) :=
      fun h => hl (hlr.1 h)
    simp only [trk] at this hho
    have hs : sp.extra.send = none := Option.isNone_iff_eq_none.1 hho.2.2.2.1
    simp only [this, Bool.false_eq_true, ↓reduceIte,
      AbstractEphemeralBroadcast.nextSend, hs, Option.isSome_none, hho]
    simp only [ctrl]
    have hc := hho.2.2.2.2
    revert hc
    generalize ctx.interrupt () = ci
    rcases ci with _ | ⟨val, proof, _⟩ | _ <;> simp
  · intro hT
    simp only [x', AbstractEphemeralBroadcast.nextExtra, trk]
    simp only [trk] at hT
    simp only [hlr]
    simp only [hT, ↓reduceIte]

theorem round_extra_step {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (stk : AbstractEphemeralBroadcast.State P)
    (trk : AbstractEphemeralBroadcast.Transition P Nonce)
    (h1 : match trk.base with
      | .local_ dest _ _ => dest < stk.nodes.length ∧
          stk.nodes[dest]!.isSome = true
      | .global _ => False) :
    match trk.base with
    | .local_ dest ctx _ =>
      let x' := AbstractEphemeralBroadcast.nextBase (pcall0 codec)
          crypto codec stk trk
      let pcall := pcall0 codec
      let u := ctx.unseal_
      let n := stk.nodes[dest]!.get!
      let sp := AbstractEphemeralBroadcast.proxy u pcall crypto stk n
      let evt := EnumeratedNetwork.transitionEvent crypto trk.base
      let ctrl := ctx.interrupt ()
      let lret : Prop := AbstractEphemeralBroadcast.Retiring stk.time trk ∧
        sp.leaderok = true ∧
        dest = AbstractEphemeralBroadcast.leader stk.extra.params
          stk.nodes.length
      x'.params = stk.extra.params ∧
      AbstractEphemeralBroadcast.CheckCertificateMonotonic pcall.certx
          stk.extra.priv x'.priv ∧
      AbstractEphemeralBroadcast.CheckCertificateMonotonic pcall.ccertx
          stk.extra.priv x'.priv ∧
      (¬ lret ∧ stk.extra.send.isSome = true → x'.send = stk.extra.send) ∧
      (lret →
        if stk.extra.send.isSome = true ∧ (sp.xz.voted = true ∨ trk.abs.send =
                some (stk.extra.send.get!.1, none))
        then x'.send =
              some (stk.extra.send.get!.1, none) else x'.send.isNone = true) ∧
      (¬ lret ∧ stk.extra.send.isNone = true ∧ x'.send.isSome = true →
        (AbstractEphemeralBroadcast.HonestSendTransitionOk sp trk ∧
          (match ctrl with
           | .send val proof _ => x'.send = some (val, some proof)
           | _ => False)) ∨
        (AbstractEphemeralBroadcast.MaliciousSendTransitionOk pcall
          crypto sp trk ∧
          (match evt with
           | .message msg sigs =>
             x'.send = some
                 ((u (pcall.pproof u stk.extra.priv dest msg sigs).get!
                 ()).get!.1, none)
           | _ => False))) ∧
      (¬ lret ∧ AbstractEphemeralBroadcast.HonestSendTransitionOk sp trk →
        match ctrl with
        | .send val proof _ => x'.send = some (val, some proof)
        | _ => True) ∧
      (AbstractEphemeralBroadcast.Retiring stk.time trk → x'.deadline =
          (if ¬ lret ∧ trk.abs.deadline.isSome = true ∧
              (if stk.extra.deadline.isSome = true then
                 trk.abs.deadline = stk.extra.deadline ∨
                 (stk.time ≤ trk.abs.deadline.get! ∧
                   trk.abs.deadline.get! ≤ stk.extra.deadline.get!)
               else AbstractEphemeralBroadcast.ValidAcquireDeadline
                     trk.abs.deadline stk.time stk.delay)
           then trk.abs.deadline else none))
    | .global _ => True := by
  rcases trk with ⟨base, abs⟩
  cases base with
  | global g => trivial
  | local_ dest ctx l =>
    have hif : ¬ ¬ (dest < stk.nodes.length ∧ stk.nodes[dest]!.isSome = true) :=
        not_not.2 h1
    have hx : AbstractEphemeralBroadcast.nextBase (pcall0 codec) crypto codec
        stk ⟨.local_ dest ctx l, abs⟩ =
        AbstractEphemeralBroadcast.nextExtra (pcall0 codec) crypto codec
          (AbstractEphemeralBroadcast.proxy ctx.unseal_
            (pcall0 codec) crypto stk stk.nodes[dest]!.get!)
          (AbstractEphemeralBroadcast.summarize
            (AbstractEphemeralBroadcast.nextNodes (pcall0 codec)
            crypto codec stk ⟨.local_ dest ctx l, abs⟩) ctx.unseal_)
              ⟨.local_ dest ctx l, abs⟩ := by
      simp only [AbstractEphemeralBroadcast.nextBase_old, hif, ↓reduceIte]
    dsimp only
    rw [hx]
    obtain ⟨a1, a2, a3, a7, a8, a9, a10, a12⟩ :=
      nextExtra_local (pcall0 codec) crypto codec
        (AbstractEphemeralBroadcast.proxy ctx.unseal_ (pcall0 codec) crypto stk
            stk.nodes[dest]!.get!)
        (AbstractEphemeralBroadcast.summarize
          (AbstractEphemeralBroadcast.nextNodes (pcall0 codec)
          crypto codec stk ⟨.local_ dest ctx l, abs⟩)
            ctx.unseal_) dest ctx l abs
    exact ⟨a1, a2, a3, a7, a8, a9, a10, a12⟩

theorem crt_viewProof {P M Nonce : Type}
    (pcall : AbstractEphemeralBroadcast.PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (sp : AbstractEphemeralBroadcast.StateProxy P)
    (dest : NodeID) (ctx : EphemeralBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractEphemeralBroadcast.ExtraTransition P)
    (csend : Option ViewValue) (size : NodeID)
    (h : AbstractEphemeralBroadcast.CommitReceiveTransitionOk codec ctx.unseal_
      pcall csend size sp.extra.priv sp.node dest
        (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l))) :
    (AbstractEphemeralBroadcast.nextNodeViewProof pcall crypto codec sp
      { base := .local_ dest ctx l, abs := abs }).isSome = true := by
  simp only [AbstractEphemeralBroadcast.nextNodeViewProof]
  generalize EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l) = ev at h ⊢
  cases ev with
  | message msg sigs =>
    obtain ⟨hd, -, -, -, hcv, -⟩ := h
    simp only [AbstractEphemeralBroadcast.CheckViewProof] at hcv
    simp only [AbstractEphemeralBroadcast.nextMessageViewProof, ↓reduceIte]
    rcases hv : sp.node.vproof with _ | v
    · obtain ⟨h1, h2⟩ := hcv (by simp [hv])
      simp [hd, h1, h2]
    · simp
  | _ => simp [AbstractEphemeralBroadcast.CommitReceiveTransitionOk] at h

theorem ite_some_of_is_some {α : Type} {c : Prop} [Decidable c]
    (a : α) (o : Option α)
    (ho : o = none) (h : (if c then some a else o).isSome = true) :
    (if c then some a else o) = some a := by
  by_cases hc : c
  · simp [hc]
  · simp [hc, ho] at h

theorem nextNodeRule_retiring {P M Nonce : Type}
    (pcall : AbstractEphemeralBroadcast.PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (sp : AbstractEphemeralBroadcast.StateProxy P)
    (dest : NodeID) (ctx : EphemeralBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractEphemeralBroadcast.ExtraTransition P)
    (hr : AbstractEphemeralBroadcast.Retiring sp.time
      ({ base := .local_ dest ctx l, abs := abs } :
          AbstractEphemeralBroadcast.Transition P Nonce)) :
    let r := AbstractEphemeralBroadcast.nextNodeRule pcall crypto codec sp
      ({ base := .local_ dest ctx l, abs := abs } :
          AbstractEphemeralBroadcast.Transition P Nonce)
    r.vproof = none ∧ r.pcert = none ∧ r.ccert = none ∧ r.precv = none ∧
      r.cvote = sp.node.cvote ∧
    r.retired = (sp.node.retired || sp.node.cvote.isSome ||
      (sp.leaderok && decide
        (dest = AbstractEphemeralBroadcast.leader sp.extra.params sp.size) &&
        sp.extra.send.isSome) || abs.retired) := by
  intro r
  simp only [r, AbstractEphemeralBroadcast.nextNodeRule]
  rw [ite_eq_left hr]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem nextNodeRule_shape {P M Nonce : Type}
    (pcall : AbstractEphemeralBroadcast.PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (sp : AbstractEphemeralBroadcast.StateProxy P)
    (dest : NodeID) (ctx : EphemeralBroadcastAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractEphemeralBroadcast.ExtraTransition P)
    (hnr : ¬ AbstractEphemeralBroadcast.Retiring sp.time
      ({ base := .local_ dest ctx l, abs := abs } :
          AbstractEphemeralBroadcast.Transition P Nonce)) :
    let trk : AbstractEphemeralBroadcast.Transition P Nonce :=
      { base := .local_ dest ctx l, abs := abs }
    let r := AbstractEphemeralBroadcast.nextNodeRule pcall crypto codec sp trk
    let evt := EnumeratedNetwork.transitionEvent crypto trk.base
    let u := ctx.unseal_
    let vproof' := AbstractEphemeralBroadcast.nextNodeViewProof pcall
      crypto codec sp trk
    let crt := AbstractEphemeralBroadcast.CommitReceiveTransitionOk codec u
      pcall sp.xz.csend sp.size sp.extra.priv sp.node dest evt
    let br2 : Prop :=
      (match evt with | .message msg _ => (codec.dec msg).isSome =
                       true | _ => False) ∧
      abs.prepare.isSome = true ∧ sp.extra.send.isSome = true ∧
      sp.node.pcert.isNone = true ∧ vproof'.isSome = true
    r.vproof = vproof' ∧ r.retired = sp.node.retired ∧
    r.precv = (if sp.node.precv.isSome = true then sp.node.precv
      else if abs.precv.isSome = true ∧
          ((u abs.precv.get!.2 ()).isSome = true ∧
            (u abs.precv.get!.2 ()).get!.1 = abs.precv.get!.1) then abs.precv
      else sp.node.precv) ∧
    (crt → r.pcert = sp.node.pcert ∧ r.cvote = sp.node.cvote ∧
      ∃ cert, r.ccert = (if sp.extra.send.isSome = true then
        some (cert, sp.extra.send.get!.1) else none)) ∧
    (¬ crt ∧ br2 →
      let pval := sp.extra.send.get!.1
      let pcrt := { abs.prepare.get! with view := sp.extra.params.view }
      r.pcert = (if pcall.certx sp.extra.priv pcrt = some pval then
          some (pcrt, pval) else sp.node.pcert) ∧
      r.cvote = (if r.pcert.isSome = true ∧ (!ctx.checkTimedOut ()) = true then
        some r.pcert.get!.2 else sp.node.cvote) ∧
      r.ccert = sp.node.ccert) ∧
    (¬ crt ∧ ¬ br2 → r.pcert = sp.node.pcert ∧ r.cvote = sp.node.cvote ∧
      r.ccert = sp.node.ccert) := by
  dsimp only
  simp only [AbstractEphemeralBroadcast.nextNodeRule]
  rw [ite_eq_right hnr]
  generalize AbstractEphemeralBroadcast.nextNodeViewProof pcall crypto codec sp
    { base := .local_ dest ctx l, abs := abs } = v'
  generalize EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l) = ev
  refine ⟨?_, ?_, ?_, fun hcrt => ?_, fun ⟨hcrt, hbr⟩ => ?_,
      fun ⟨hcrt, hbr⟩ => ?_⟩
  · repeat' split
    all_goals rfl
  · repeat' split
    all_goals rfl
  · repeat' split
    all_goals rfl
  · rw [ite_eq_left hcrt]
    cases ev with
    | message msg sigs =>
      have hph := hcrt.2.2.1
      revert hph
      rcases hp : pcall.phase (EphemeralBroadcastAPI.checkViewProof ctx.unseal_)
        sp.extra.priv dest msg sigs with ⟨pc, val⟩ | _
      · intro _
        dsimp only
        rw [hp]
        exact ⟨rfl, rfl, ⟨{ pc with view := sp.extra.params.view }, rfl⟩⟩
      · intro h; exact absurd h id
    | _ => exact absurd hcrt id
  · rw [ite_eq_right hcrt]
    cases ev with
    | message msg sigs =>
      dsimp only at hbr ⊢
      rw [ite_eq_left hbr]
      exact ⟨rfl, rfl, rfl⟩
    | _ => exact absurd hbr.1 id
  · rw [ite_eq_right hcrt]
    cases ev with
    | message msg sigs =>
      dsimp only at hbr ⊢
      rw [ite_eq_right hbr]
      exact ⟨rfl, rfl, rfl⟩
    | _ =>
      dsimp only
      rw [ite_eq_right (fun h => h.1)]
      exact ⟨rfl, rfl, rfl⟩

theorem round_node_step {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (stk : AbstractEphemeralBroadcast.State P)
    (trk : AbstractEphemeralBroadcast.Transition P Nonce)
    (n : AbstractEphemeralBroadcast.Node)
    (h1 : match trk.base with | .local_ _ _ _ => True | .global _ => False) :
    (match trk.base with
     | .local_ _ ctx _ =>
       let pcall := pcall0 codec
       let u := ctx.unseal_
       let sp := AbstractEphemeralBroadcast.proxy u pcall crypto stk n
       let n' :=
           AbstractEphemeralBroadcast.nextNodeLocal pcall crypto codec sp trk
       (AbstractEphemeralBroadcast.Retiring stk.time trk →
         n'.vproof.isNone = true ∧
         n'.precv.isNone = true) ∧
       (¬ AbstractEphemeralBroadcast.Retiring stk.time trk →
         n'.vproof = AbstractEphemeralBroadcast.nextNodeViewProof pcall crypto
             codec sp trk ∧
         (n.precv.isSome = true → n'.precv = n.precv) ∧
         (n'.precv.isSome = true ∧ n.precv.isNone = true →
           (u n'.precv.get!.2 ()).isSome = true ∧
             (u n'.precv.get!.2 ()).get!.1 = n'.precv.get!.1))
     | .global _ => True) ∧
    (match trk.base with
     | .local_ dest ctx _ =>
       let pcall := pcall0 codec
       let u := ctx.unseal_
       let sp := AbstractEphemeralBroadcast.proxy u pcall crypto stk n
       let n' :=
           AbstractEphemeralBroadcast.nextNodeLocal pcall crypto codec sp trk
       AbstractEphemeralBroadcast.Retiring stk.time trk →
         n'.pcert.isNone = true ∧ n'.ccert.isNone = true ∧
         n'.cvote = n.cvote ∧
         (n'.retired = true ↔ n.retired = true ∨ n.cvote.isSome = true ∨
           (sp.leaderok = true ∧
             dest = AbstractEphemeralBroadcast.leader stk.extra.params
               stk.nodes.length ∧
             stk.extra.send.isSome = true) ∨
           trk.abs.retired = true)
     | .global _ => True) ∧
    (match trk.base with
     | .local_ dest ctx _ =>
       let pcall := pcall0 codec
       let u := ctx.unseal_
       let sp := AbstractEphemeralBroadcast.proxy u pcall crypto stk n
       let n' :=
           AbstractEphemeralBroadcast.nextNodeLocal pcall crypto codec sp trk
       let evt := EnumeratedNetwork.transitionEvent crypto trk.base
       let crt := AbstractEphemeralBroadcast.CommitReceiveTransitionOk codec u
         pcall sp.xz.csend sp.size stk.extra.priv n dest evt
       ¬ AbstractEphemeralBroadcast.Retiring stk.time trk →
           n'.retired = n.retired ∧ n'.cvote =
           (if n.pcert.isNone = true ∧ n'.pcert.isSome = true ∧
           (!ctx.checkTimedOut ()) = true
           then some n'.pcert.get!.2 else n.cvote) ∧
         (n.pcert.isSome = true → n'.pcert = n.pcert) ∧
         (n'.pcert.isSome = true ∧ n.pcert.isNone = true →
           (match evt with | .message _ _ => True | _ => False) ∧
             stk.extra.send.isSome = true ∧
           n'.vproof.isSome = true ∧
           n'.pcert.get!.2 = stk.extra.send.get!.1) ∧
         (¬ (match evt with | .message _ _ => True | _ => False) → n'.pcert =
             n.pcert ∧ ¬ crt) ∧
         (crt → n.ccert.isNone = true ∧
             (match evt with | .message _ _ => True | _ => False) ∧
           sp.xz.csend.isSome = true ∧ n'.vproof.isSome = true) ∧
         (crt ∧ stk.extra.send.isSome = true →
           n'.ccert.isSome = true ∧ n'.ccert.get!.2 = stk.extra.send.get!.1) ∧
         (¬ crt → n'.ccert = n.ccert)
     | .global _ => True) := by
  rcases trk with ⟨base, abs⟩
  cases base with
  | global g => exact absurd h1 id
  | local_ dest ctx l =>
    dsimp only
    have hS := fun hnr => nextNodeRule_shape (pcall0 codec) crypto codec
      (AbstractEphemeralBroadcast.proxy ctx.unseal_ (pcall0 codec) crypto stk n)
        dest ctx l abs hnr
    have hR := fun hr => nextNodeRule_retiring (pcall0 codec) crypto codec
      (AbstractEphemeralBroadcast.proxy ctx.unseal_ (pcall0 codec) crypto stk n)
        dest ctx l abs hr
    have hcv := crt_viewProof (pcall0 codec) crypto codec
      (AbstractEphemeralBroadcast.proxy ctx.unseal_ (pcall0 codec) crypto stk n)
        dest ctx l abs
      (AbstractEphemeralBroadcast.proxy ctx.unseal_ (pcall0 codec) crypto
          stk n).xz.csend
      (AbstractEphemeralBroadcast.proxy ctx.unseal_ (pcall0 codec)
          crypto stk n).size
    have hpre :
        (AbstractEphemeralBroadcast.nextNodeLocal (pcall0 codec) crypto codec
        (AbstractEphemeralBroadcast.proxy ctx.unseal_
            (pcall0 codec) crypto stk n)
        ⟨.local_ dest ctx l, abs⟩).precv =
          (AbstractEphemeralBroadcast.nextNodeRule (pcall0 codec)
        crypto codec
          (AbstractEphemeralBroadcast.proxy ctx.unseal_
            (pcall0 codec) crypto stk n)
        ⟨.local_ dest ctx l, abs⟩).precv := rfl
    have hnb :
        AbstractEphemeralBroadcast.nextNodeLocal (pcall0 codec) crypto codec
          (AbstractEphemeralBroadcast.proxy ctx.unseal_
              (pcall0 codec) crypto stk n)
          ⟨.local_ dest ctx l, abs⟩ =
            AbstractEphemeralBroadcast.nextNodeRule (pcall0 codec)
          crypto codec
            (AbstractEphemeralBroadcast.proxy ctx.unseal_
              (pcall0 codec) crypto stk n)
          ⟨.local_ dest ctx l, abs⟩ := rfl
    generalize AbstractEphemeralBroadcast.nextNodeLocal
      (pcall0 codec) crypto codec
      (AbstractEphemeralBroadcast.proxy ctx.unseal_ (pcall0 codec) crypto stk n)
      { base := .local_ dest ctx l, abs := abs } = n' at hpre hnb ⊢
    refine ⟨⟨fun hr => ?_, fun hnr => ?_⟩, fun hr => ?_, fun hnr => ?_⟩
    · obtain ⟨r1, -, -, r4, -⟩ := hR hr
      exact ⟨by rw [hnb, r1]; rfl, by rw [hpre, r4]; rfl⟩
    · obtain ⟨s1, -, s3, -⟩ := hS hnr
      refine ⟨by rw [hnb, s1], ?_, ?_⟩
      · intro hp; rw [hpre, s3]; simp [AbstractEphemeralBroadcast.proxy_old, hp]
      · rw [hpre, s3]
        rintro ⟨hs, hn⟩
        simp only [AbstractEphemeralBroadcast.proxy_old] at hs ⊢
        rw [Option.isNone_iff_eq_none] at hn
        simp only [hn, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            at hs ⊢
        split
        · rename_i h; exact h.2
        · rename_i h; rw [ite_eq_right h] at hs; simp at hs
    · rw [hnb]
      obtain ⟨-, r2, r3, -, r5, r6⟩ := hR hr
      refine ⟨by rw [r2]; rfl, by rw [r3]; rfl, r5, ?_⟩
      rw [r6]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          or_assoc, and_assoc]
      rfl
    · rw [hnb]
      have hsh := hS hnr
      dsimp only at hsh
      obtain ⟨hv, hret, -, hc, hb, hr⟩ := hsh
      generalize AbstractEphemeralBroadcast.nextNodeRule
        (pcall0 codec) crypto codec
        (AbstractEphemeralBroadcast.proxy ctx.unseal_
            (pcall0 codec) crypto stk n)
        { base := .local_ dest ctx l, abs := abs } = r at hv hret hc hb hr ⊢
      generalize AbstractEphemeralBroadcast.nextNodeViewProof
        (pcall0 codec) crypto codec
        (AbstractEphemeralBroadcast.proxy ctx.unseal_
            (pcall0 codec) crypto stk n)
        { base := .local_ dest ctx l, abs := abs } = v' at hcv hv hb hr ⊢
      generalize EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l) =
          ev at hcv hc hb hr ⊢
      simp only [AbstractEphemeralBroadcast.proxy_old,
        AbstractEphemeralBroadcast.summarize] at hcv hc hb hr hret ⊢
      have hcm : AbstractEphemeralBroadcast.CommitReceiveTransitionOk codec
          ctx.unseal_ (pcall0 codec)
          (AbstractEphemeralBroadcast.computeCommitSend stk.nodes)
            stk.nodes.length stk.extra.priv n
          dest ev →
            (match (generalizing := false)
              ev with | .message _ _ => True | _ => False) ∧
          (AbstractEphemeralBroadcast.computeCommitSend stk.nodes).isSome =
            true ∧
          n.ccert.isNone = true := by
        intro h
        cases ev with
        | message msg sigs => exact ⟨trivial, h.2.1, h.2.2.2.2.2⟩
        | _ => exact absurd h id
      by_cases hcrt :
          AbstractEphemeralBroadcast.CommitReceiveTransitionOk codec ctx.unseal_
          (pcall0 codec)
            (AbstractEphemeralBroadcast.computeCommitSend stk.nodes)
          stk.nodes.length stk.extra.priv n dest ev
      · obtain ⟨hp, hcv', hcc⟩ := hc hcrt
        obtain ⟨cert, hcc⟩ := hcc
        obtain ⟨h1', h2', h3'⟩ := hcm hcrt
        refine
          ⟨hret, ?_, fun _ => hp, fun ⟨hs, hn⟩ => ?_, fun hm => absurd h1' hm,
          fun _ => ⟨h3', h1', h2', by rw [hv]; exact hcv hcrt⟩,
            fun ⟨_, hse⟩ => ?_,
          fun h => absurd hcrt h⟩
        · rw [hcv', hp]
          split
          · rename_i h; rw [Option.isNone_iff_eq_none] at h; simp [h.1] at h
          · rfl
        · rw [hp] at hs; rw [Option.isNone_iff_eq_none] at hn; simp [hn] at hs
        · rw [hcc]; simp [hse]
      · by_cases hbr : (match (generalizing := false) ev with
            | .message msg _ => (codec.dec msg).isSome = true | _ => False) ∧
            abs.prepare.isSome = true ∧ stk.extra.send.isSome = true ∧
            n.pcert.isNone = true ∧ v'.isSome = true
        · obtain ⟨hpc, hcvt, hcc⟩ := hb ⟨hcrt, hbr⟩
          have hn0 : n.pcert = none := Option.isNone_iff_eq_none.1 hbr.2.2.2.1
          have hnm : ¬ (match (generalizing := false)
              ev with | .message _ _ => True | _ => False) → False := by
            intro hm; have := hbr.1; revert this hm; cases ev <;> simp
          refine ⟨hret, ?_, fun h => by rw [hn0] at h; simp at h, fun ⟨hs, _⟩ =>
                                                                ?_,
            fun hm => absurd (hnm hm) id, fun h => absurd h hcrt, fun h =>
                                                                absurd h.1 hcrt,
            fun _ => hcc⟩
          · rw [hcvt]; simp [hn0]
          · rw [hpc] at hs ⊢
            rw [ite_some_of_is_some _ _ hn0 hs]
            simp only [Option.get!_some]
            refine
                ⟨?_, hbr.2.2.1, by rw [hv]; exact hbr.2.2.2.2, by simp⟩
            have := hbr.1
            revert this
            cases ev <;> simp
        · obtain ⟨hp, hcvt, hcc⟩ := hr ⟨hcrt, hbr⟩
          refine
            ⟨hret, ?_, fun _ => hp, fun ⟨hs, hn⟩ => ?_, fun hm => ⟨hp, hcrt⟩,
            fun h => absurd h hcrt, fun h => absurd h.1 hcrt, fun _ => hcc⟩
          · rw [hcvt, hp]
            split
            · rename_i h; rw [Option.isNone_iff_eq_none] at h; simp [h.1] at h
            · rfl
          · rw [hp] at hs; rw [Option.isNone_iff_eq_none] at hn; simp [hn] at hs

theorem round_viewProof_step {M P Nonce : Type}
    (pcall : AbstractEphemeralBroadcast.PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (sp : AbstractEphemeralBroadcast.StateProxy P)
    (trk : AbstractEphemeralBroadcast.Transition P Nonce)
    (h1 : match trk.base with | .local_ _ _ _ => True | .global _ => False) :
    match trk.base with
    | .local_ dest ctx l =>
      let v' :=
          AbstractEphemeralBroadcast.nextNodeViewProof pcall crypto codec sp trk
      let evt := EnumeratedNetwork.transitionEvent crypto trk.base
      let u := ctx.unseal_
      let ctrl := ctx.interrupt ()
      (sp.node.vproof.isSome = true → v' = sp.node.vproof) ∧
      ((match l with | .timeout _ => True | _ => False) → v' = sp.node.vproof) ∧
      (v'.isSome = true ∧ sp.node.vproof.isNone = true →
        ((match l with | .message _ _ _ _ => True | _ => False) ∧
          (u v'.get!.1 ()).isSome = true ∧
            v'.get!.2.1 = (u v'.get!.1 ()).get!.1) ∨
        ((match l with | .interrupt => True | _ => False) ∧
          (match ctrl with
           | .send val proof ocert => v' = some (proof, val, ocert)
           | _ => False)) ∨
        ((match l with | .interrupt => True | _ => False) ∧
          (match ctrl with | .wake _ => True | _ => False))) ∧
      (v'.isSome = true ∧ sp.node.vproof.isNone = true ∧
          (match l with | .message _ _ _ _ => True | _ => False) →
        match evt with
        | .message msg sigs =>
          let vp := pcall.vproof u sp.extra.priv dest msg sigs
          let pp := pcall.pproof u sp.extra.priv dest msg sigs
          (vp.isSome = true ∧ (u vp.get! ()).isSome = true) ∨
          (pp.isSome = true ∧ (u pp.get! ()).isSome = true)
        | _ => True)
    | .global _ => True := by
  rcases trk with ⟨base, abs⟩
  cases base with
  | global g => exact absurd h1 id
  | local_ dest ctx l =>
    dsimp only
    simp only [AbstractEphemeralBroadcast.nextNodeViewProof]
    rcases sp with ⟨ex, ⟨nv, npc, ncc, npr⟩, lok, stb, dly, tm, sz, xz⟩
    cases l with
    | message created src msg presigs =>
      simp only [EnumeratedNetwork.transitionEvent,
          AbstractEphemeralBroadcast.nextMessageViewProof]
      rcases nv with _ | nv
      · simp only [Option.isNone_none, and_true, Option.isSome_none,
          Bool.false_eq_true, false_implies, true_and, and_self, ↓reduceIte]
        clear h1
        generalize pcall.vproof ctx.unseal_ ex.priv dest msg
          (EnumeratedNetwork.signMessages crypto presigs src) = vp
        generalize pcall.pproof ctx.unseal_ ex.priv dest msg
          (EnumeratedNetwork.signMessages crypto presigs src) = pp
        split_ifs <;> simp_all
      · simp only [Option.isNone_some, Bool.false_eq_true, and_false,
          false_and, ↓reduceIte,
          Option.isSome_some, implies_true, true_and, and_true,
            false_implies, and_self]
    | timeout t =>
      rcases nv with _ | nv <;>
        simp [EnumeratedNetwork.transitionEvent,
                          AbstractEphemeralBroadcast.InterruptWakeTransitionOk]
    | interrupt =>
      simp only [EnumeratedNetwork.transitionEvent,
          AbstractEphemeralBroadcast.InterruptWakeTransitionOk]
      obtain ⟨ci, hci⟩ : ∃ ci, ctx.interrupt () = ci := ⟨_, rfl⟩
      simp only [hci]
      rcases nv with _ | nv <;> rcases ci with pf | ⟨val, proof, oc⟩ | _ <;>
        by_cases hd : dest < sz <;> simp [hd]

theorem leaderHonest_ast {M P : Type} (codec : Codec.Bytes (Message M))
    (st : State P) (e : Nat) :
    AbstractSlotMultiview.LeaderHonest (aState codec st) e ↔ LeaderOk st e := by
  have hlen : (aState codec st).nodes.length = st.nodes.length :=
      semi_nodes_length codec st
  rw [AbstractSlotMultiview.leaderHonest_iff]
  simp only [LeaderOk]
  have hp : (aState codec st).extra.params = interpretParams st := rfl
  rw [hp, hlen]
  constructor
  · rintro ⟨hl, hs⟩
    refine ⟨hl, ?_⟩
    have hb := semi_nodes_bang codec st
      (AbstractSlotMultiview.leader (interpretParams st)
      st.nodes.length e)
    simp only [aState, ProofBuilder.semiInterpretStateExtra] at hs
    rw [hb] at hs
    rcases hm : st.nodes[AbstractSlotMultiview.leader (interpretParams st)
      st.nodes.length e]!
      with _ | m
    · simp [hm] at hs
    · rfl
  · rintro ⟨hl, hs⟩
    refine ⟨hl, ?_⟩
    have hb := semi_nodes_bang codec st
      (AbstractSlotMultiview.leader (interpretParams st)
      st.nodes.length e)
    simp only [aState, ProofBuilder.semiInterpretStateExtra]
    rw [hb]
    rcases hm : st.nodes[AbstractSlotMultiview.leader (interpretParams st)
      st.nodes.length e]!
      with _ | m
    · simp [hm] at hs
    · rfl

theorem i_map_get_of_eq {K V : Type} (m : K → Option V) (k : K) (v : V)
    (hk : Dafny.IMap.Mem m k)
    (h : m k = some v) : Dafny.IMap.get m k hk = v := by
  simp [Dafny.IMap.get, h]

theorem step_invar {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : QueryMatchesDest st tr qy) :
    InvarAt (simNext pcall0 cparams crypto codec st tr qy) := by
  obtain ⟨hmem, hfrz, hnfrz⟩ := step_extra pcall0 cparams crypto codec st tr qy
  obtain ⟨-, hlen, hsome, hglob⟩ :=
      step_nodes_shape pcall0 cparams crypto codec st tr qy
  have hpar : ∀ (e : Nat) (h : Dafny.IMap.Mem st.extra e)
      (h' : Dafny.IMap.Mem (simNext pcall0 cparams crypto codec st tr qy).extra
          e),
      (Dafny.IMap.get (simNext pcall0 cparams crypto codec st tr qy).extra e
        h').params = (Dafny.IMap.get st.extra e h).params := by
    intro e h h'
    by_cases hf : FrozenTick pcall0 cparams crypto codec st tr
    · have hst := hfrz hf
      rw [i_map_get_of_eq _ _ (Dafny.IMap.get st.extra e h) h'
        (by rw [hst]; exact Dafny.IMap.get_eq _ _ _)]
    · rw [i_map_get_of_eq _ _ _ h' (hnfrz hf e h)]
      unfold epochExtraNext
      dsimp only
      split
      · rfl
      · exact round_next_params pcall0 crypto _ _ _
  refine ⟨fun e => (hmem e).2 (h1.1 e), ?_, ?_⟩
  ·
    intro id e ⟨hid, hs⟩
    rcases tr with ⟨base, abs⟩
    cases base with
    | global g =>
      have hg := hglob trivial
      revert hid hs
      rw [hg]
      intro hid hs
      exact h1.2.1 id e ⟨hid, hs⟩
    | local_ dest ctx l =>
      have hh : HonestAt st id :=
          ⟨hlen ▸ hid, by rw [← hsome id (hlen ▸ hid)]; exact hs⟩
      obtain ⟨-, -, hk, -⟩ :=
        stepNode_key pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        qy id e trivial hh
      exact hk.2 ⟨h1.1 e, h1.2.1 id e hh⟩
  ·
    intro e h'
    have h := (hmem e).1 h'
    have h0 := h1.1 0
    have h0' := (hmem 0).2 h0
    obtain ⟨_, hp⟩ := h1.2.2 e h
    refine ⟨h0', ?_⟩
    rw [hpar e h h', hpar 0 h0 h0', hp]

end SlotMultiviewRestriction
