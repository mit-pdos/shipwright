import ABC.Consensus.Edge.Liveness
import Async.Link.ParamsProof

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem)
open Classical

namespace Async.ConsensusRestriction

noncomputable def proof {Nonce : Type} :
    ProofBuilder.Edge Nonce Nat CSig ASig :=
  { ref := fun _ aparams crypto => refinement aparams crypto,
    cspec :=
      { ParamsOk := ProofBuilder.TreeFrom2ParamsOk
            (AbstractDissem.proofSpec (PC := AbstractDissem.PrivateCall)
              (Message := DissemImplementation.Message)
              (Nonce := Nonce)).ParamsOk
            (AbstractAC.proofSpec (PC := AbstractAC.PrivateCall)
              (Message := ACImplementation.Message) (Nonce := Nonce)).ParamsOk,
        vx := AbstractProtocol2Sum.spec AbstractDissem.spec AbstractAC.spec },
    aspec := AbstractConsensus.proofSpec,
    apcall := fun _ => {},
    prog := ConsensusImplementation.edge }

theorem computeParams0_mapParams
    (params : List (Option ConsensusAPI.Parameters)) :
    JoinNetwork2.computeParams0
        (ProofBuilder.mapParams ConsensusImplementation.pp params) =
      params.map (Option.map fun p => (ConsensusImplementation.pp p).1) := by
  apply List.ext_getElem
  · simp [JoinNetwork2.computeParams0, ProofBuilder.mapParams]
  · intro i h1 h2
    simp only [JoinNetwork2.computeParams0, ProofBuilder.mapParams,
      Dafny.Seq.getElem_gen, List.getElem_map, Fin.getElem_fin]
    have hi : i < params.length := by simpa using h2
    cases params[i]'hi <;> rfl

theorem param_refinement (params : List (Option ConsensusAPI.Parameters))
    (h : ProofBuilder.Params.Agree ConsensusAPI.Parameters.leader params) :
    ProofBuilder.TreeFrom2ParamsOk
      (ProofBuilder.Params.Agree DissemAPI.Parameters.leader)
      (ProofBuilder.Params.Agree (fun _ : ACAPI.Parameters => ()))
      (ProofBuilder.mapParams ConsensusImplementation.pp params) := by
  obtain ⟨pub, hpub⟩ := h
  refine ⟨⟨pub, fun i p hp => ?_⟩, ⟨(), fun _ _ _ => rfl⟩⟩
  rw [computeParams0_mapParams, honestNode_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact hpub i q hq

theorem side_conditions {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) :
    let vx := cvx (Nonce := Nonce)
    let avx := AbstractConsensus.spec (PC := AbstractConsensus.PrivateCall)
      (Message := Message) (Nonce := Nonce)
    ProofBuilder.QueryContextCompatible codec fn vx.Eqvqy vx.Eqvctx ∧
    ProofBuilder.QueryEquivalencePreserved codec vx.Eqvqy avx.Eqvqy
      (ConsensusImplementation.interface (M := Message)) ∧
    ProofBuilder.ContextEquivalencePreserved codec fn vx.Eqvqy vx.Eqvctx
      avx.Eqvctx ∧
    ProofBuilder.QueryValidCompatible avx.Eqvqy (avx.Qyp crypto codec {}) := by
  refine ⟨?_, ?_, ?_, ProofBuilder.queryValidCompatible_eq _⟩
  · intro evt ctx q q' h
    have h1 : q.first = q'.first := h.1
    refine ⟨rfl, ?_⟩
    show ({ submit := q.first.recorded } : ACAPI.Context) =
      { submit := q'.first.recorded }
    rw [h1]
  · intro evt q q' h
    have h2 : q.second = q'.second := h.2
    show ({ decided := q.second.confirmed } : ConsensusAPI.Query) =
      { decided := q'.second.confirmed }
    rw [h2]
  · intro evt q ctx ctx' h
    have h' : ctx = ctx' := h.2
    subst h'
    exact ⟨rfl, rfl⟩

theorem state_condition_at {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pc : PC)
    (params : List (Option ConsensusAPI.Parameters)) (st : State) :
    ProofBuilder.TransparentSemiReducedConditionsStateAt crypto codec
      interpretExtra interpretNode Invar (ProofBuilder.InitAt
        (ProofBuilder.mapParams ConsensusImplementation.pp params)
        ((cvx (Nonce := Nonce)).Init pc
          (ProofBuilder.mapParams ConsensusImplementation.pp params)))
      (ProofBuilder.PublicInit params
        ((AbstractConsensus.spec (PC := AbstractConsensus.PrivateCall)
          (Message := Message) (Nonce := Nonce)).Init {} params)) st := by
  rintro ⟨-, -, ⟨hpub1, hinit1⟩, ⟨-, hinit2⟩⟩
  have hi1 : AbstractDissem.Init (state1 st) := hinit1
  have hi2 : AbstractAC.InitNodes (nodes2 st) := hinit2
  refine ⟨⟨AbstractAC.inv_init _ _ hi2, AbstractDissem.inv_init _ hi1, ?_, ?_⟩,
    ?_, ?_, ?_⟩
  · intro i x hx v hv
    rw [hi2 i x.second (honestNode_second hx)] at hv
    cases hv
  · intro i x hx hn
    rw [hi1.1 i x.first (honestNode_first hx)] at hn
    cases hn
  · intro i p hp
    exact hpub1 i (ConsensusImplementation.pp p).1
      (by rw [computeParams0_mapParams]; exact honestNode_map.2 ⟨p, hp, rfl⟩)
  · intro id node hnode
    obtain ⟨x, hx, rfl⟩ := honestNode_of_abs hnode
    have h2 := hi2 id x.second (honestNode_second hx)
    unfold absNode
    rw [h2]
    rfl
  · exact hi1.2

theorem query_condition_at {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pc : PC) (st : State) (id : NodeID)
    (evt : Event) (qy : Query) :
    ProofBuilder.TransparentSemiReducedConditionsQueryAt crypto codec Invar
      ((cvx (Nonce := Nonce)).Qyp crypto codec pc)
      ((AbstractConsensus.spec (PC := AbstractConsensus.PrivateCall)
        (Message := Message) (Nonce := Nonce)).Qyp crypto codec {})
      interpretExtra interpretNode
      (ConsensusImplementation.interface (M := Message)) st id evt qy := by
  rintro ⟨-, -, h2⟩
  simp only [AbstractAC.spec, ProofBuilder.Vertex.build,
    AbstractAC.QueryValid] at h2
  rw [show (AbstractProtocol2Sum.state2 st).nodes = st.nodes.map
      (Option.map (·.second)) from nodes2_eq _, ifHonest_map] at h2
  show AbstractConsensus.QueryValid (interp codec st) id evt _
  unfold AbstractConsensus.QueryValid
  rw [interp_nodes, ifHonest_map]
  unfold ifHonest at h2 ⊢
  cases hx : st.nodes[id]? with
  | none => trivial
  | some o =>
    cases o with
    | none => trivial
    | some n =>
      simp only [hx] at h2 ⊢
      exact h2.1

theorem transition_condition_at {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pc : PC) (st : State)
    (tr : Transition Nonce) (qy : Option Query) :
    ProofBuilder.TransparentSemiReducedConditionsTransitionAt crypto codec
      (cvx (Nonce := Nonce)).ctx0 fn Invar interpretExtra interpretNode
      interpretTransition ((cvx (Nonce := Nonce)).extra' crypto codec pc)
      ((AbstractConsensus.spec (PC := AbstractConsensus.PrivateCall)
        (Message := Message) (Nonce := Nonce)).extra' crypto codec {})
      ((cvx (Nonce := Nonce)).node' crypto codec pc)
      ((cvx (Nonce := Nonce)).Qyp crypto codec pc) (fun _ _ => True) st tr
      qy := by
  rintro ⟨hI, hqv, -⟩
  exact ⟨invar_next crypto codec pc st tr qy hI hqv,
    extra_step crypto codec pc st tr qy hqv⟩

theorem transition_node_condition_at {Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message) (pc : PC)
    (st : State) (tr : Transition Nonce) (qy : Option Query) (id : NodeID) :
    ProofBuilder.TransparentSemiReducedConditionsTransitionNodeAt crypto codec
      (cvx (Nonce := Nonce)).ctx0 fn Invar interpretExtra interpretNode
      interpretTransition ((cvx (Nonce := Nonce)).extra' crypto codec pc)
      ((AbstractConsensus.spec (PC := AbstractConsensus.PrivateCall)
        (Message := Message) (Nonce := Nonce)).extra' crypto codec {})
      ((cvx (Nonce := Nonce)).node' crypto codec pc)
      ((AbstractConsensus.spec (PC := AbstractConsensus.PrivateCall)
        (Message := Message) (Nonce := Nonce)).node' crypto codec {})
      ((cvx (Nonce := Nonce)).Qyp crypto codec pc) (fun _ _ => True) st tr qy
      id := by
  intro h
  obtain ⟨hI, hqv, -, hs, -⟩ := h
  have hn : st.nodes[id]! = some (st.nodes[id]!.get hs) := by simp
  rcases tr with ⟨⟨g⟩ | ⟨dest, ctx, l⟩, abs⟩
  · rfl
  · generalize st.nodes[id]!.get hs = n at hn ⊢
    exact node_step crypto codec pc st ⟨.local_ dest ctx l, abs⟩ qy hI hqv id n
      (honestNode_iff_getElem!.2 hn) dest ctx l rfl

theorem task_condition_at {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pc : PC) (atask : AbstractConsensus.Task)
    (st : State) (tr : Transition Nonce) (qy : Option Query) :
    ProofBuilder.TransparentSemiReducedConditionsTransitionTaskAt crypto codec
      (cvx (Nonce := Nonce)).ctx0 fn Invar Orders.Nat_ interpretExtra
      interpretNode interpretTransition measure_
      ((cvx (Nonce := Nonce)).extra' crypto codec pc)
      ((cvx (Nonce := Nonce)).node' crypto codec pc)
      ((cvx (Nonce := Nonce)).Qyp crypto codec pc)
      ((cvx (Nonce := Nonce)).Fair crypto codec pc)
      ((AbstractConsensus.spec (PC := AbstractConsensus.PrivateCall)
        (Message := Message) (Nonce := Nonce)).Fair crypto codec {})
      (fun _ _ => True) atask st tr qy := by
  rintro ⟨hI, hqv, -⟩
  exact task_core crypto codec pc atask st tr qy hI hqv

theorem proof_ok {Nonce : Type} :
    ProofBuilder.EdgeOk (proof (Nonce := Nonce)) := by
  intro pcall crypto _ codec params _
  obtain ⟨hs1, hs2, hs3, hs4⟩ := side_conditions (Nonce := Nonce) crypto codec
  exact ⟨param_refinement params, Orders.nat_spec, ProofBuilder.relation_eq,
    hs1, hs2, hs3, hs4,
    fun st => state_condition_at crypto codec pcall params st,
    fun st id evt qy => query_condition_at crypto codec pcall st id evt qy,
    fun st tr qy => transition_condition_at crypto codec pcall st tr qy,
    fun st tr qy id =>
      transition_node_condition_at crypto codec pcall st tr qy id,
    fun atask st tr qy => task_condition_at crypto codec pcall atask st tr qy,
    fun _ _ _ _ => trivial⟩

end Async.ConsensusRestriction
