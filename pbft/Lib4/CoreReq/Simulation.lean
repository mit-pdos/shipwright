import Framework.Link.Abstract
import Framework.Pbftaux.Spec.JoinNetwork2

open Runtime (NodeID Event Time)
open EnumeratedNetwork (Cryptosystem Buffer LazySignature)
open Classical

namespace ProofBuilderSim

variable {N N' : Type}

def mapSt (σ : N' → N) (st : EnumeratedNetwork.State N') :
    EnumeratedNetwork.State N :=
  { sched := st.sched, nodes := st.nodes.map (Option.map σ) }

@[simp] theorem mapSt_sched (σ : N' → N) (st : EnumeratedNetwork.State N') :
    (mapSt σ st).sched = st.sched := rfl

@[simp] theorem mapSt_nodes (σ : N' → N) (st : EnumeratedNetwork.State N') :
    (mapSt σ st).nodes = st.nodes.map (Option.map σ) := rfl

theorem mapSt_length (σ : N' → N) (st : EnumeratedNetwork.State N') :
    (mapSt σ st).nodes.length = st.nodes.length := by simp

theorem honestNodes_map (σ : N' → N) (nodes : List (Option N')) :
    EnumeratedNetwork.honestNodes (nodes.map (Option.map σ)) =
      EnumeratedNetwork.honestNodes nodes := by
  simp only [EnumeratedNetwork.honestNodes, List.map_map]
  congr 1
  funext o
  cases o <;> rfl

theorem getElem!_map (σ : N' → N) (nodes : List (Option N')) (i : Nat) :
    (nodes.map (Option.map σ))[i]! = (nodes[i]!).map σ := by
  by_cases hi : i < nodes.length
  · rw [getElem!_pos (nodes.map (Option.map σ)) i (by simpa using hi),
      getElem!_pos nodes i hi]
    simp
  · rw [getElem!_neg (nodes.map (Option.map σ)) i (by simpa using hi),
      getElem!_neg nodes i hi]
    rfl

theorem get_map (σ : N' → N) (o : Option N') (h : o.isSome = true)
    (h' : (o.map σ).isSome = true) : (o.map σ).get h' = σ (o.get h) := by
  cases o with
  | none => simp at h
  | some n => rfl

theorem transitionOk_mapSt {C NN : Type} (σ : N' → N)
    (st : EnumeratedNetwork.State N') (tr : EnumeratedNetwork.Transition C NN) :
    EnumeratedNetwork.TransitionOk (mapSt σ st) tr ↔
      EnumeratedNetwork.TransitionOk st tr := by
  cases tr with
  | global g => simp [EnumeratedNetwork.TransitionOk]
  | local_ dest ctx l =>
    simp only [EnumeratedNetwork.TransitionOk, mapSt_nodes, List.length_map,
      getElem!_map, mapSt_sched, Option.isSome_map]

theorem filterTransition_mapSt {C NN : Type} (σ : N' → N)
    (st : EnumeratedNetwork.State N') (tr : EnumeratedNetwork.Transition C NN) :
    NetworkAbstraction.filterTransition (mapSt σ st) tr =
      NetworkAbstraction.filterTransition st tr := by
  simp [NetworkAbstraction.filterTransition]

theorem localInput_mapSt {C NN : Type} (crypto : Cryptosystem NN) (σ : N' → N)
    (st : EnumeratedNetwork.State N') (dest : Nat) (ctx : C)
    (l : EnumeratedNetwork.LocalTransition NN) :
    JoinNetwork2Implementation.localInput crypto (mapSt σ st) dest ctx l =
      JoinNetwork2Implementation.localInput crypto st dest ctx l := by
  unfold JoinNetwork2Implementation.localInput
  rw [mapSt_nodes, honestNodes_map]
  rfl

def HandlerSim {C NN : Type} (σ : N' → N)
    (h : EnumeratedNetwork.Handler N C NN) (h' : EnumeratedNetwork.Handler N' C NN) :
    Prop :=
  ∀ n input, (h' n input).2 = (h (σ n) input).2 ∧
    σ (h' n input).1 = (h (σ n) input).1

theorem nextState_mapSt {C NN : Type} (crypto : Cryptosystem NN)
    (addr : EnumeratedNetwork.Addresses crypto.members) (σ : N' → N)
    (h : EnumeratedNetwork.Handler N C NN) (h' : EnumeratedNetwork.Handler N' C NN)
    (hs : HandlerSim σ h h') (st : EnumeratedNetwork.State N')
    (tr : EnumeratedNetwork.Transition C NN) :
    mapSt σ (EnumeratedNetwork.nextState crypto addr h' st tr) =
      EnumeratedNetwork.nextState crypto addr h (mapSt σ st) tr := by
  by_cases hok : EnumeratedNetwork.TransitionOk st tr
  · have hok' := (transitionOk_mapSt σ st tr).2 hok
    cases tr with
    | global g =>
      unfold EnumeratedNetwork.nextState
      simp only [hok, hok', not_true_eq_false, ↓reduceDIte]
      cases g <;> rfl
    | local_ dest ctx l =>
      have hs1 : (st.nodes[dest]!).isSome = true := hok.2.1
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hs1
      have hn' : (mapSt σ st).nodes[dest]! = some (σ n) := by
        rw [mapSt_nodes, getElem!_map, hn]; rfl
      rw [JoinNetwork2Implementation.nextState_local_ok crypto addr h' st dest ctx l
          hok n hn,
        JoinNetwork2Implementation.nextState_local_ok crypto addr h (mapSt σ st) dest
          ctx l hok' (σ n) hn', localInput_mapSt]
      obtain ⟨h2, h1⟩ := hs n (JoinNetwork2Implementation.localInput crypto st dest ctx l)
      simp only [mapSt, h2, List.map_set, Option.map_some, h1]
  · have hok' : ¬ EnumeratedNetwork.TransitionOk (mapSt σ st) tr :=
      fun h => hok ((transitionOk_mapSt σ st tr).1 h)
    unfold EnumeratedNetwork.nextState
    simp only [hok, hok', not_false_eq_true, ↓reduceDIte]
    cases tr with
    | global g => rfl
    | local_ dest ctx l => cases l <;> rfl

theorem init_mapSt {PP : Type} (σ : N' → N) (init : Runtime.Initializer PP N)
    (init' : Runtime.Initializer PP N') (hi : ∀ p, σ (init' p) = init p)
    (params : List (Option PP)) (st : EnumeratedNetwork.State N')
    (h : EnumeratedNetwork.Init init' params st) :
    EnumeratedNetwork.Init init params (mapSt σ st) := by
  refine ⟨h.1, ?_⟩
  simp only [mapSt_nodes, h.2]
  apply List.ext_getElem
  · simp [EnumeratedNetwork.initNodes]
  · intro i h1 h2
    simp only [EnumeratedNetwork.initNodes, List.getElem_map, Dafny.Seq.getElem_gen,
      Fin.getElem_fin]
    split <;> simp_all

theorem fair_mapSt {C NN : Type} (σ : N' → N) (task : EnumeratedNetwork.Task)
    (st : EnumeratedNetwork.State N') (tr : EnumeratedNetwork.Transition C NN) :
    SimpleNetwork.Fair task (mapSt σ st) tr ↔ SimpleNetwork.Fair task st tr := by
  cases task <;> simp [SimpleNetwork.Fair]

section Pull

variable {PP PC ES ET AN M C NN T Pfx : Type}

def pull (σ : N' → N) (r : ProofBuilder.Route PP N ES ET AN M C NN T Pfx) :
    ProofBuilder.Route PP N' ES ET AN M C NN T Pfx :=
  { pfx0 := r.pfx0,
    Less := r.Less,
    refst := fun c p st => r.refst c p (mapSt σ st),
    refn := fun c p st i n => r.refn c p (mapSt σ st) i (σ n),
    reftr := fun cr c p st tr => r.reftr cr c p (mapSt σ st) tr,
    measure := fun cr c p t st => r.measure cr c p t (mapSt σ st),
    Invar := fun c p st => r.Invar c p (mapSt σ st) }

theorem interpret_pull (σ : N' → N)
    (r : ProofBuilder.Route PP N ES ET AN M C NN T Pfx) (codec : Codec.Bytes M)
    (params : List (Option PP)) (st : EnumeratedNetwork.State N') :
    ProofBuilder.interpretStateExtra codec params (pull σ r).refst (pull σ r).refn st =
      ProofBuilder.interpretStateExtra codec params r.refst r.refn (mapSt σ st) := by
  simp only [ProofBuilder.interpretStateExtra, pull, mapSt_sched]
  congr 1
  apply List.ext_getElem
  · simp [ProofBuilder.interpretNodes]
  · intro i h1 h2
    have hi : i < st.nodes.length := by simpa [ProofBuilder.interpretNodes] using h1
    simp only [ProofBuilder.interpretNodes, Dafny.Seq.getElem_gen, mapSt_nodes,
      List.getElem_map, Fin.getElem_fin]
    cases st.nodes[i] <;> rfl

theorem isSome_map_get (σ : N' → N) (nodes : List (Option N')) (id : Nat)
    (h : (nodes[id]!).isSome = true) :
    ((nodes.map (Option.map σ))[id]!).isSome = true := by
  rw [getElem!_map, Option.isSome_map]; exact h

theorem get_map_get (σ : N' → N) (nodes : List (Option N')) (id : Nat)
    (h : (nodes[id]!).isSome = true) (h' : ((nodes.map (Option.map σ))[id]!).isSome = true) :
    ((nodes.map (Option.map σ))[id]!).get h' = σ ((nodes[id]!).get h) := by
  have : ∀ (o : Option N) (ho : o.isSome = true), o = (nodes[id]!).map σ →
      o.get ho = σ ((nodes[id]!).get h) := by
    intro o ho e; subst e; exact get_map σ _ _ _
  exact this _ _ (getElem!_map σ nodes id)

theorem reduced_pull {S : ProofBuilder.Sig PP PC M} (crypto : Cryptosystem NN)
    (addr : EnumeratedNetwork.Addresses crypto.members) (codec : Codec.Bytes M)
    (params : List (Option PP)) (σ : N' → N)
    (rte : ProofBuilder.Route PP N S.ExtraState S.ExtraTransition S.Node M
      S.Context NN S.Task Pfx)
    (prog : NetworkAbstraction.Program PP N M S.Context)
    (prog' : NetworkAbstraction.Program PP N' M S.Context)
    (iface : ProofBuilder.Interface N M S.Query)
    (iface' : ProofBuilder.Interface N' M S.Query)
    (vx : ProofBuilder.Vertex S NN) (pcall : PC) (cs : S.ContextStep NN)
    (hinit : ∀ p, σ (prog'.init p) = prog.init p)
    (hstep : HandlerSim (NN := NN) σ (prog.handle codec) (prog'.handle codec))
    (hq : ∀ n input, iface' codec n input = iface codec (σ n) input)
    (hvalid : ProofBuilder.ProgramHandleValid prog' iface' crypto codec vx.Eqvctx
      vx.Eqvqy)
    (h : ProofBuilder.ReducedConditions crypto addr codec params rte prog iface vx
      pcall cs) :
    ProofBuilder.ReducedConditions crypto addr codec params (pull σ rte) prog' iface'
      vx pcall cs := by
  obtain ⟨hwf, hrel, hqc, _, hS, hSN, hT, hTN, hK⟩ := h
  have hnext := fun st tr => nextState_mapSt crypto addr σ (prog.handle codec)
    (prog'.handle codec) hstep st tr
  refine ⟨hwf, hrel, hqc, hvalid, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro st
    have := hS (mapSt σ st)
    simp only [ProofBuilder.ReducedConditionsStateAt, interpret_pull] at this ⊢
    simp only [pull]
    refine ⟨fun hi => this.1 ⟨hi.1, by simpa using hi.2⟩, fun hi => ?_⟩
    exact this.2 (init_mapSt σ prog.init prog'.init hinit params st hi)
  ·
    intro st id evt
    have := hSN (mapSt σ st) id evt
    simp only [ProofBuilder.ReducedConditionsStateNodeAt, interpret_pull,
      mapSt_sched, mapSt_nodes, honestNodes_map] at this ⊢
    intro hh
    have h1 := this ⟨init_mapSt σ prog.init prog'.init hinit params st hh.1,
      by rw [List.length_map]; exact hh.2.1, isSome_map_get σ st.nodes id hh.2.2⟩
    rw [hq, ← get_map_get σ st.nodes id hh.2.2 (isSome_map_get σ st.nodes id hh.2.2)]
    exact h1
  ·
    intro st tr
    have := hT (mapSt σ st) tr
    simp only [ProofBuilder.ReducedConditionsTransitionAt, interpret_pull,
      filterTransition_mapSt] at this ⊢
    simp only [pull, hnext]
    exact this
  ·
    intro st tr id evt
    have := hTN (mapSt σ st) tr id evt
    have e := hnext st tr
    simp only [ProofBuilder.ReducedConditionsTransitionNodeAt, interpret_pull,
      filterTransition_mapSt, mapSt_sched, mapSt_nodes, honestNodes_map] at this ⊢
    simp only [pull, e]
    intro hh hq0
    rw [hq] at hq0
    have h1 := this ⟨hh.1, by rw [List.length_map]; exact hh.2.1,
      isSome_map_get σ st.nodes id hh.2.2.1, hh.2.2.2⟩
      (by rw [get_map_get σ st.nodes id hh.2.2.1]; exact hq0)
    have e' := congrArg (fun s => s.nodes[id]!) e
    have e'' := congrArg (fun s => s.sched) e
    simp only [mapSt_nodes, getElem!_map, mapSt_sched] at e' e''
    rw [← e', ← e''] at h1
    revert h1
    cases (EnumeratedNetwork.nextState crypto addr (prog'.handle codec) st tr).nodes[id]!
      with
    | none => simp
    | some n' =>
      intro h1
      simp only [Option.map_some] at h1
      simp only [hq]
      exact h1
  ·
    intro atask st tr
    have := hK atask (mapSt σ st) tr
    simp only [ProofBuilder.ReducedConditionsTaskAt, interpret_pull,
      filterTransition_mapSt] at this ⊢
    simp only [pull, hnext]
    intro hh
    rcases this hh with h1 | h1 | ⟨h1, h2, h3⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨fun hf => h1 ((fair_mapSt σ _ st tr).2 hf), h2, h3⟩)

end Pull

end ProofBuilderSim
