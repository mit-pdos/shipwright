import Async.Link.Abstract
import Framework.HonestNodeProof
import Async.Link.ParamsProof
import Framework.Link.Reduction

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem)
open Classical

namespace Async.ProofBuilder

export _root_.ProofBuilder (honestNodes_eq_map network_honestNodes_eq_map
  honestNodes_initNodes)

theorem interpretNodes_map_isSome {Parameters CNode Node Message : Type}
    (refn : Codec.Bytes Message → List (Option Parameters) →
      Network.State CNode → NodeID → CNode → Node)
    (codec : Codec.Bytes Message) (params : List (Option Parameters))
    (st : Network.State CNode) :
    (interpretNodes refn codec params st).map Option.isSome =
      st.nodes.map Option.isSome := by
  apply List.ext_getElem
  · simp [interpretNodes]
  · intro i h1 h2
    simp only [interpretNodes, List.getElem_map, Dafny.Seq.getElem_gen]
    split <;> simp_all

theorem nextState_map_isSome {Node Context Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : Network.Addresses crypto.members)
    (handle : Network.Handler Node Context Nonce) (st : Network.State Node)
    (tr : Network.Transition Context Nonce) :
    (Network.nextState crypto addr handle st tr).nodes.map Option.isSome =
      st.nodes.map Option.isSome := by
  unfold Network.nextState
  split
  · split <;> rfl
  next h =>
    split
    · split; rfl
    next hok =>
      obtain ⟨h1, h2⟩ := of_not_not hok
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

theorem abstractState_eq_of {Extra Node : Type} (a b : AbstractState Extra Node)
    (he : a.extra = b.extra) (hn : a.nodes = b.nodes) : a = b := by
  cases a; cases b; simp_all

theorem crossInvarAt_interpretStateExtra
    {Parameters CNode ExtraState Node Message Nonce Query : Type}
    (crypto : Cryptosystem Nonce)
    (qok : AbstractState ExtraState Node → NodeID → Event → Query → Prop)
    (iface : Interface CNode Message Query) (codec : Codec.Bytes Message)
    (params : List (Option Parameters))
    (refst : Codec.Bytes Message → List (Option Parameters) →
        Network.State CNode → ExtraState)
    (refn : Codec.Bytes Message → List (Option Parameters) →
      Network.State CNode → NodeID → CNode → Node) (st : Network.State CNode)
    (hiface : AbstractNetwork.InterfaceOk iface crypto codec qok st
      (interpretStateExtra codec params refst refn st)) :
    CrossInvarAt crypto qok iface codec st
      (interpretStateExtra codec params refst refn st) := by
  have hmap := interpretNodes_map_isSome refn codec params st
  refine ⟨?_, ?_, hiface⟩
  · simpa [interpretStateExtra] using (congrArg List.length hmap).symm
  · simp only [interpretStateExtra, honestNodes_eq_map, hmap]

theorem honestNodes_interpretStateExtra_init
    {Parameters CNode ExtraState Node Message : Type}
    (init : Runtime.Initializer Parameters CNode)
    (codec : Codec.Bytes Message) (params : List (Option Parameters))
    (refst : Codec.Bytes Message → List (Option Parameters) →
        Network.State CNode → ExtraState)
    (refn : Codec.Bytes Message → List (Option Parameters) →
      Network.State CNode → NodeID → CNode → Node)
    {st : Network.State CNode} (h : st.nodes = Network.initNodes init params) :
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
    (crypto : Cryptosystem Nonce) (addr : Network.Addresses crypto.members)
    (codec : Codec.Bytes Message) (params : List (Option Parameters))
    (rte : Route Parameters CNode S.ExtraState S.ExtraTransition S.Node Message
      S.Context Nonce S.Task Prefix)
    (prog : NetworkAbstraction.Program Parameters CNode Message S.Context)
    (iface : Interface CNode Message S.Query) (vx : Vertex S Nonce) (pcall : PC)
    (cs : S.ContextStep Nonce)
    (h : ReducedConditions crypto addr codec params rte prog
        iface vx pcall cs) :
    SoundnessConditions crypto addr codec params rte prog iface vx pcall cs ∧
    QueryEquivalence crypto codec vx.Eqvqy iface ∧
    QueryValidCompatible vx.Eqvqy (vx.Qyp crypto codec pcall) ∧
      Equivalence_.Relation vx.Eqvqy := by
  obtain ⟨hwf, hrel, hqvc, hphv, hst, hstn, htr, htrn, htask⟩ := h
  have hProgHandle : NetworkAbstraction.ProgramHandleValid
      (ProgramCodec.program prog codec).handle crypto codec
      vx.Eqvctx := by
    intro node input ctx honest signed shared
    obtain ⟨a, b, c, d, -⟩ := hphv node input ctx honest signed shared
    exact ⟨a, b, c, d⟩
  have hQE : QueryEquivalence crypto codec vx.Eqvqy iface := by
    intro node evt honest signed shared
    exact (hphv node
      { sys := Network.procedures crypto honest signed shared, env := ∅,
        ctx := vx.ctx0, evt := evt }
      vx.ctx0 honest signed shared).2.2.2.2
  have hLocal : ∀ st tr, rte.Invar codec params st →
      ContextStepAt cs crypto codec pcall
        (interpretStateExtra codec params rte.refst rte.refn st)
        { base := tr,
          abs := rte.reftr crypto codec params st tr } →
      rte.Invar codec params
        (Network.nextState crypto addr (prog.handle codec) st tr) ∧
      interpretStateExtra codec params rte.refst rte.refn
          (Network.nextState crypto addr (prog.handle codec) st tr) =
        next (vx.extra' crypto codec pcall) (vx.node' crypto codec pcall)
          (interpretStateExtra codec params rte.refst rte.refn st)
          { base := tr,
            abs := rte.reftr crypto codec params st tr } := by
    intro st tr hinv hcond
    obtain ⟨hinv', hex, hnodes⟩ := htr st tr ⟨hinv, hcond⟩
    exact ⟨hinv', abstractState_eq_of _ _ hex hnodes⟩
  refine ⟨?_, hQE, hqvc, hrel⟩
  refine ⟨⟨hwf, ?_, fun st tr hc => hLocal st tr hc.2 hc.1, ?_⟩, ?_, ?_,
    hProgHandle⟩
  ·
    intro st hinit
    have h1 := hst st hinit
    exact ⟨h1.1,
      honestNodes_interpretStateExtra_init prog.init codec params rte.refst
        rte.refn hinit.2,
      h1.2⟩
  ·
    rintro atask st tr ⟨hcond, hinv⟩
    rcases atask with ⟨t⟩
    exact htask t st tr ⟨hinv, hcond⟩
  ·
    rintro st ⟨hI, -⟩
    apply crossInvarAt_interpretStateExtra
    rintro id evt ⟨hid, hsome⟩
    exact hstn st id evt ⟨hI, hid, hsome⟩
  ·
    rintro st tr ⟨hinv, hx, hcond⟩
    obtain ⟨hinv', habs⟩ := hLocal st tr hinv hcond
    show CrossInvarAt crypto (vx.Qyp crypto codec pcall) iface codec
      (Network.nextState crypto addr (prog.handle codec) st tr)
      (next (vx.extra' crypto codec pcall) (vx.node' crypto codec pcall)
        (interpretStateExtra codec params rte.refst rte.refn st)
        { base := tr,
          abs := rte.reftr crypto codec params st tr })
    rw [← habs]
    apply crossInvarAt_interpretStateExtra
    · rintro id evt ⟨hid, hsome⟩
      have hmap := nextState_map_isSome crypto addr (prog.handle codec) st tr
      have hlen :
          (Network.nextState crypto addr (prog.handle codec) st
              tr).nodes.length =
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
      have hq := hx.2.2 id evt ⟨hid0, hsome0⟩
      have hres := htrn st tr id evt ⟨hinv, hid0, hsome0, hcond⟩ hq
      have hhon : Network.honestNodes
            (Network.nextState crypto addr (prog.handle codec) st tr).nodes =
            Network.honestNodes st.nodes := by
        rw [network_honestNodes_eq_map, network_honestNodes_eq_map, hmap]
      obtain ⟨n', hn⟩ := Option.isSome_iff_exists.mp hsome
      have hget :
          (Network.nextState crypto addr (prog.handle codec) st
            tr).nodes[id]!.get hsome = n' := by
        simp [hn]
      rw [hn] at hres
      show (vx.Qyp crypto codec pcall) _ id evt _
      rw [hget]
      simp only [hhon]
      exact hres

end Async.ProofBuilder
