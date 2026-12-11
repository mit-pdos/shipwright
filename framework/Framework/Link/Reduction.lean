import Framework.Link.Abstract
import Framework.HonestNodeProof
import Framework.Link.ParamsProof

open Runtime (NodeID Event)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ProofBuilder

theorem honestNodes_eq_map {T : Type} (nodes : List (Option T)) :
    honestNodes nodes = nodes.map Option.isSome := by
  apply List.ext_getElem <;> simp [honestNodes, EnumeratedNetwork.honestNodes]

theorem network_honestNodes_eq_map {T : Type} (nodes : List (Option T)) :
    EnumeratedNetwork.honestNodes nodes = nodes.map Option.isSome := by
  apply List.ext_getElem <;> simp [EnumeratedNetwork.honestNodes]

theorem interpretNodes_map_isSome {Parameters CNode Node Message : Type}
    (refn : Codec.Bytes Message → List (Option Parameters) →
      EnumeratedNetwork.State CNode → NodeID → CNode → Node)
    (codec : Codec.Bytes Message) (params : List (Option Parameters))
    (st : EnumeratedNetwork.State CNode) :
    (interpretNodes refn codec params st).map Option.isSome =
      st.nodes.map Option.isSome := by
  apply List.ext_getElem
  · simp [interpretNodes]
  · intro i h1 h2
    simp only [interpretNodes, List.getElem_map, Dafny.Seq.getElem_gen]
    split <;> simp_all

theorem nextState_map_isSome {Node Context Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (handle : EnumeratedNetwork.Handler Node Context Nonce) (st : EnumeratedNetwork.State Node)
    (tr : EnumeratedNetwork.Transition Context Nonce) :
    (EnumeratedNetwork.nextState crypto addr handle st tr).nodes.map Option.isSome =
      st.nodes.map Option.isSome := by
  unfold EnumeratedNetwork.nextState
  split
  · split <;> rfl
  next h =>
    split
    · split <;> rfl
    next hok =>
      obtain ⟨h1, h2, -⟩ := of_not_not hok
      simp only [List.map_set, Option.isSome_some]
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        rw [List.getElem_set]
        split
        · subst_vars
          simp only [List.getElem_map]
          rw [getElem!_pos st.nodes _ h1] at h2
          exact h2.symm
        · rfl

theorem schedHandle_fields {Argument Nonce : Type} (sched : EnumeratedNetwork.Schedule)
    (tr : EnumeratedNetwork.Transition Argument Nonce) :
    (EnumeratedNetwork.schedHandle sched tr).stable = sched.stable ∧
    (EnumeratedNetwork.schedHandle sched tr).delay = sched.delay ∧
    (EnumeratedNetwork.schedHandle sched tr).time = sched.time := by
  unfold EnumeratedNetwork.schedHandle
  split
  · simp
  · split
    · split <;> simp
    · simp
  · simp

theorem schedTransmit_fields {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (sched : EnumeratedNetwork.Schedule)
    (transmits : Finset EnumeratedNetwork.Transmission) (src : Nat) :
    (EnumeratedNetwork.schedTransmit crypto addr sched transmits src).stable = sched.stable ∧
    (EnumeratedNetwork.schedTransmit crypto addr sched transmits src).delay = sched.delay ∧
    (EnumeratedNetwork.schedTransmit crypto addr sched transmits src).time = sched.time := by
  unfold EnumeratedNetwork.schedTransmit
  split <;> simp

theorem nextState_next_sched
    {CNode ExtraState ExtraTransition Node Context Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (tickOk : AbstractState ExtraState Node → Prop)
    (nextExtra : AbstractState ExtraState Node →
      AbstractNetwork.Transition Context Nonce ExtraTransition → ExtraState)
    (nextNode : AbstractState ExtraState Node →
      AbstractNetwork.Transition Context Nonce ExtraTransition →
        NodeID → Node → Node)
    (handle : EnumeratedNetwork.Handler CNode Context Nonce) (st : EnumeratedNetwork.State CNode)
    (tr : EnumeratedNetwork.Transition Context Nonce)
    (ast : AbstractState ExtraState Node) (abs : ExtraTransition)
    (hs : ast.stable = st.sched.stable) (hd : ast.delay = st.sched.delay)
    (ht : ast.time = st.sched.time)
    (htick : EnumeratedNetwork.TickOk st.sched st.nodes.length → tickOk ast) :
    (EnumeratedNetwork.nextState crypto addr handle st tr).sched.stable =
        (next tickOk nextExtra nextNode ast
          { base := NetworkAbstraction.filterTransition st tr, abs :=
              abs }).stable ∧
    (EnumeratedNetwork.nextState crypto addr handle st tr).sched.delay =
        (next tickOk nextExtra nextNode ast
          { base := NetworkAbstraction.filterTransition st tr,
              abs := abs }).delay ∧
    (EnumeratedNetwork.nextState crypto addr handle st tr).sched.time =
        (next tickOk nextExtra nextNode ast
          { base := NetworkAbstraction.filterTransition st tr, abs :=
              abs }).time := by
  rcases tr with ⟨g⟩ | ⟨dest, ctx, l⟩
  · rcases g with _ | _ | _
    · simp [EnumeratedNetwork.nextState, NetworkAbstraction.filterTransition,
        EnumeratedNetwork.TransitionOk, next, hd, ht]
    · by_cases hT : EnumeratedNetwork.TickOk st.sched st.nodes.length
      · simp [EnumeratedNetwork.nextState, NetworkAbstraction.filterTransition,
          EnumeratedNetwork.TransitionOk, next, hs, hd, ht, hT, htick hT]
      · simp [EnumeratedNetwork.nextState, NetworkAbstraction.filterTransition,
          EnumeratedNetwork.TransitionOk, next, hs, hd, ht, hT]
    · simp [EnumeratedNetwork.nextState, NetworkAbstraction.filterTransition,
        EnumeratedNetwork.TransitionOk, next, hs, hd, ht]
  · have hf : NetworkAbstraction.filterTransition st (.local_ dest ctx l) =
        .local_ dest ctx l := by simp [NetworkAbstraction.filterTransition]
    rw [hf]
    simp only [next, hs, hd, ht]
    have h1 := schedHandle_fields st.sched
      (EnumeratedNetwork.Transition.local_ dest ctx l : EnumeratedNetwork.Transition Context Nonce)
    unfold EnumeratedNetwork.nextState
    split
    · split
      · simp_all
      · simp_all
      · simp_all
    · simp only
      have h2 := schedTransmit_fields crypto
      simp only [h1, h2]

      simp

theorem nextState_filterTransition {Node Context Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members) (handle : EnumeratedNetwork.Handler Node Context Nonce)
    (st : EnumeratedNetwork.State Node) (tr : EnumeratedNetwork.Transition Context Nonce) :
    EnumeratedNetwork.nextState crypto addr handle st
      (NetworkAbstraction.filterTransition st tr) =
      EnumeratedNetwork.nextState crypto addr handle st tr := by
  unfold NetworkAbstraction.filterTransition
  split
  next h =>
    obtain ⟨hT, rfl⟩ := h
    simp [EnumeratedNetwork.nextState, EnumeratedNetwork.TransitionOk, hT]
  · rfl

theorem abstractState_eq_of {Extra Node : Type} (a b : AbstractState Extra Node)
    (hs : a.stable = b.stable) (hd : a.delay = b.delay) (ht : a.time = b.time)
    (he : a.extra = b.extra) (hn : a.nodes = b.nodes) : a = b := by
  cases a; cases b; simp_all

theorem crossInvarAt_interpretStateExtra
    {Parameters CNode ExtraState Node Message Nonce Query : Type}
    (crypto : Cryptosystem Nonce)
    (tickOk : AbstractState ExtraState Node → Prop)
    (qok : AbstractState ExtraState Node → NodeID → Event → Query → Prop)
    (iface : Interface CNode Message Query) (codec : Codec.Bytes Message)
    (params : List (Option Parameters))
    (refst : Codec.Bytes Message → List (Option Parameters) →
        EnumeratedNetwork.State CNode → ExtraState)
    (refn : Codec.Bytes Message → List (Option Parameters) →
      EnumeratedNetwork.State CNode → NodeID → CNode → Node) (st : EnumeratedNetwork.State CNode)
    (htick : EnumeratedNetwork.TickOk st.sched st.nodes.length →
      tickOk (interpretStateExtra codec params refst refn st))
    (hiface : AbstractNetwork.InterfaceOk iface crypto codec qok st
      (interpretStateExtra codec params refst refn st)) :
    CrossInvarAt crypto tickOk qok iface codec st
      (interpretStateExtra codec params refst refn st) := by
  have hmap := interpretNodes_map_isSome refn codec params st
  refine ⟨?_, ?_, rfl, rfl, rfl, htick, hiface⟩
  · simpa [interpretStateExtra] using (congrArg List.length hmap).symm
  · simp only [interpretStateExtra, honestNodes_eq_map, hmap]

theorem honestNodes_initNodes {PP N : Type} (init : Runtime.Initializer PP N)
    (params : List (Option PP)) :
    EnumeratedNetwork.honestNodes (EnumeratedNetwork.initNodes init params) =
      EnumeratedNetwork.honestNodes params := by
  apply List.ext_getElem
  · simp [EnumeratedNetwork.honestNodes, EnumeratedNetwork.initNodes]
  · intro i h1 h2
    have hi : i < params.length := by simpa [EnumeratedNetwork.honestNodes] using h2
    simp only [EnumeratedNetwork.honestNodes, EnumeratedNetwork.initNodes, Dafny.Seq.gen,
      List.getElem_map, List.getElem_ofFn, Fin.getElem_fin]
    cases params[i] <;> rfl

theorem honestNodes_interpretStateExtra_init
    {Parameters CNode ExtraState Node Message : Type}
    (init : Runtime.Initializer Parameters CNode)
    (codec : Codec.Bytes Message) (params : List (Option Parameters))
    (refst : Codec.Bytes Message → List (Option Parameters) →
        EnumeratedNetwork.State CNode → ExtraState)
    (refn : Codec.Bytes Message → List (Option Parameters) →
      EnumeratedNetwork.State CNode → NodeID → CNode → Node)
    {st : EnumeratedNetwork.State CNode} (h : st.nodes = EnumeratedNetwork.initNodes init params) :
    honestNodes (interpretStateExtra codec params refst refn st).nodes =
      honestNodes params := by
  have hmap := interpretNodes_map_isSome refn codec params st
  have hI := honestNodes_initNodes init params
  simp only [interpretStateExtra, honestNodes_eq_map, hmap]
  rw [← network_honestNodes_eq_map, h, hI]
  exact (network_honestNodes_eq_map params).trans
      (honestNodes_eq_map params).symm

theorem reduction {Parameters CNode Message Nonce Prefix PC : Type}
    {S : Sig Parameters PC Message}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members) (codec : Codec.Bytes Message)
    (params : List (Option Parameters))
    (rte : Route Parameters CNode S.ExtraState S.ExtraTransition S.Node Message
      S.Context Nonce S.Task Prefix)
    (prog : NetworkAbstraction.Program Parameters CNode Message S.Context)
    (iface : Interface CNode Message S.Query) (vx : Vertex S Nonce) (pcall : PC)
    (cs : S.ContextStep Nonce)
    (h : ReducedConditions crypto addr codec params rte prog iface vx pcall cs) :
    SoundnessConditions crypto addr codec params rte prog iface vx pcall cs ∧
    QueryEquivalence crypto codec vx.Eqvqy iface ∧
    QueryValidCompatible vx.Eqvqy (vx.Qyp crypto codec pcall) ∧
      Equivalence_.Relation vx.Eqvqy := by
  obtain ⟨hwf, hrel, hqvc, hphv, hst, hstn, htr, htrn, htask⟩ := h
  have hProgHandle : NetworkAbstraction.ProgramHandleValid
      (ProgramCodec.program prog codec).handle crypto codec vx.Eqvctx := by
    intro node input ctx honest signed time
    obtain ⟨a, b, c, d, -⟩ := hphv node input ctx honest signed time
    exact ⟨a, b, c, d⟩
  have hQE : QueryEquivalence crypto codec vx.Eqvqy iface := by
    intro node evt honest signed time
    exact (hphv node
      { sys := EnumeratedNetwork.procedures crypto honest signed time, env := ∅, ctx :=
          vx.ctx0, evt := evt }
      vx.ctx0 honest signed time).2.2.2.2
  have hLocal : ∀ st tr, rte.Invar codec params st →
      ContextStepAt cs crypto codec pcall
        (interpretStateExtra codec params rte.refst rte.refn st)
        { base := NetworkAbstraction.filterTransition st tr,
          abs := rte.reftr crypto codec params st tr } →
      rte.Invar codec params
        (EnumeratedNetwork.nextState crypto addr (prog.handle codec) st tr) ∧
      interpretStateExtra codec params rte.refst rte.refn
          (EnumeratedNetwork.nextState crypto addr (prog.handle codec) st tr) =
        next vx.Tickp (vx.extra' crypto codec pcall)
          (vx.node' crypto codec pcall)
          (interpretStateExtra codec params rte.refst rte.refn st)
          { base := NetworkAbstraction.filterTransition st tr,
            abs := rte.reftr crypto codec params st tr } := by
    intro st tr hinv hcond
    obtain ⟨hinv', hex, hnodes⟩ := htr st tr ⟨hinv, hcond⟩
    refine ⟨hinv', ?_⟩
    obtain ⟨hs, hd, ht⟩ :=
      nextState_next_sched crypto addr vx.Tickp (vx.extra' crypto codec pcall)
        (vx.node' crypto codec pcall)
      (prog.handle codec) st tr
        (interpretStateExtra codec params rte.refst rte.refn st)
      (rte.reftr crypto codec params st tr) rfl rfl rfl
        (fun hT => (hst st).1 ⟨hinv, hT⟩)
    exact abstractState_eq_of _ _ hs hd ht hex hnodes
  refine ⟨?_, hQE, hqvc, hrel⟩
  refine ⟨⟨hwf, ?_, fun st tr hc => hLocal st tr hc.2 hc.1, ?_⟩, ?_, ?_,
    hProgHandle⟩
  ·
    intro st hinit
    have h1 := (hst st).2 hinit
    exact ⟨h1.1, hinit.1.1,
      honestNodes_interpretStateExtra_init prog.init codec params rte.refst
        rte.refn hinit.2,
      h1.2⟩
  ·
    rintro atask st tr ⟨hcond, hinv⟩
    rcases atask with _ | _ | t
    · by_cases hS : tr = .global .stabilize
      · subst hS
        left
        simp [abstractSpec, Fair, NetworkAbstraction.innerRefinement,
          NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
          NetworkAbstraction.interpretTransition,
            NetworkAbstraction.filterTransition]
      · right; right
        simp
          [SimpleNetwork.spec, SimpleNetwork.Fair, abstractRefinement, measure_,
          NetworkAbstraction.innerRefinement,
          NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond]
    · by_cases hT : tr = .global .tick ∧ EnumeratedNetwork.TickOk st.sched st.nodes.length
      · obtain ⟨rfl, hT⟩ := hT
        left
        simp [abstractSpec, Fair, NetworkAbstraction.innerRefinement,
          NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond,
          NetworkAbstraction.interpretTransition,
            NetworkAbstraction.filterTransition, hT]
        exact (hst st).1 ⟨hinv, hT⟩
      · right; right
        simp
          [SimpleNetwork.spec, SimpleNetwork.Fair, abstractRefinement, measure_,
          NetworkAbstraction.innerRefinement,
          NetworkAbstraction.innerSemirefinement, SimpleInductive.withCond]
        intro hm hT'
        apply hT
        refine ⟨?_, hT'⟩
        split at hm
        · rfl
        · exact hm.elim
    · exact htask t st tr ⟨hinv, hcond⟩
  ·
    rintro st ⟨hI, -⟩
    apply crossInvarAt_interpretStateExtra
    · exact fun hT => (hst st).1 ⟨((hst st).2 hI).1, hT⟩
    · rintro id evt ⟨hid, hsome⟩
      exact hstn st id evt ⟨hI, hid, hsome⟩
  ·
    rintro st tr ⟨hinv, hx, hcond⟩
    obtain ⟨hinv', habs⟩ := hLocal st tr hinv hcond
    show CrossInvarAt crypto vx.Tickp (vx.Qyp crypto codec pcall) iface codec
      (EnumeratedNetwork.nextState crypto addr (prog.handle codec) st
          (NetworkAbstraction.filterTransition st tr))
      (next vx.Tickp (vx.extra' crypto codec pcall)
        (vx.node' crypto codec pcall)
        (interpretStateExtra codec params rte.refst rte.refn st)
        { base := NetworkAbstraction.filterTransition st tr,
          abs := rte.reftr crypto codec params st tr })
    rw [nextState_filterTransition, ← habs]
    apply crossInvarAt_interpretStateExtra
    · exact fun hT => (hst _).1 ⟨hinv', hT⟩
    · rintro id evt ⟨hid, hsome⟩
      have hmap := nextState_map_isSome crypto addr (prog.handle codec) st tr
      have hlen :
          (EnumeratedNetwork.nextState crypto addr (prog.handle codec) st tr).nodes.length =
          st.nodes.length := by
        simpa using congrArg List.length hmap
      have hid0 : id < st.nodes.length := hlen ▸ hid
      have hsome0 : st.nodes[id]!.isSome = true := by
        have h1 := congrArg (fun l : List Bool => l[id]?) hmap
        rw [List.getElem!_eq_getElem?_getD] at hsome ⊢
        simp only [List.getElem?_map] at h1
        rw [List.getElem?_eq_getElem hid] at hsome h1
        rw [List.getElem?_eq_getElem hid0] at h1 ⊢
        simp only [Option.getD_some, Option.map_some, Option.some.injEq]
            at hsome h1 ⊢
        rw [← h1]
        exact hsome
      have hq := hx.2.2.2.2.2.2 id evt ⟨hid0, hsome0⟩
      have hres := htrn st tr id evt ⟨hinv, hid0, hsome0, hcond⟩ hq
      have hhon : EnumeratedNetwork.honestNodes
            (EnumeratedNetwork.nextState crypto addr (prog.handle codec) st tr).nodes =
            EnumeratedNetwork.honestNodes st.nodes := by
        rw [network_honestNodes_eq_map, network_honestNodes_eq_map, hmap]
      obtain ⟨n', hn⟩ := Option.isSome_iff_exists.mp hsome
      have hget :
          (EnumeratedNetwork.nextState crypto addr (prog.handle codec) st tr).nodes[id]!.get
            hsome = n' := by
        simp [hn]
      rw [hn] at hres
      show (vx.Qyp crypto codec pcall) _ id evt _
      rw [hget]
      simp only [hhon]
      exact hres

end ProofBuilder
