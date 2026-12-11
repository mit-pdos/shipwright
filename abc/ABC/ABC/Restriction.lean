import ABC.ABC.Edge.Liveness
import Async.Link.ParamsProof

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem)
open Classical

namespace Async.ABCRestriction

noncomputable def proof {Nonce : Type} :
    ProofBuilder.Edge Nonce Nat CSig ASig :=
  { ref := fun _ aparams crypto => refinement aparams crypto,
    cspec :=
      { ParamsOk := ProofBuilder.TreeFrom2ParamsOk
            (AbstractConsensus.proofSpec (PC := AbstractConsensus.PrivateCall)
              (Message := ConsensusImplementation.Message)
              (Nonce := Nonce)).ParamsOk
            (AbstractAC.proofSpec (PC := AbstractAC.PrivateCall)
              (Message := ACImplementation.Message) (Nonce := Nonce)).ParamsOk,
        vx := AbstractProtocol2Sum.spec AbstractConsensus.spec
          AbstractAC.spec },
    aspec := AbstractABC.proofSpec,
    apcall := fun _ => {},
    prog := ABCImplementation.edge }

theorem computeParams0_mapParams (params : List (Option ABCAPI.Parameters)) :
    JoinNetwork2.computeParams0
        (ProofBuilder.mapParams ABCImplementation.pp params) =
      params.map (Option.map fun p => (ABCImplementation.pp p).1) := by
  apply List.ext_getElem
  · simp [JoinNetwork2.computeParams0, ProofBuilder.mapParams]
  · intro i h1 h2
    simp only [JoinNetwork2.computeParams0, ProofBuilder.mapParams,
      Dafny.Seq.getElem_gen, List.getElem_map, Fin.getElem_fin]
    have hi : i < params.length := by simpa using h2
    cases params[i]'hi <;> rfl

theorem param_refinement (params : List (Option ABCAPI.Parameters))
    (h : ProofBuilder.Params.Agree ABCAPI.Parameters.leader params) :
    ProofBuilder.TreeFrom2ParamsOk
      (ProofBuilder.Params.Agree ConsensusAPI.Parameters.leader)
      (ProofBuilder.Params.Agree (fun _ : ACAPI.Parameters => ()))
      (ProofBuilder.mapParams ABCImplementation.pp params) := by
  obtain ⟨pub, hpub⟩ := h
  refine ⟨⟨pub, fun i p hp => ?_⟩, ⟨(), fun _ _ _ => rfl⟩⟩
  rw [computeParams0_mapParams, honestNode_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact hpub i q hq

theorem side_conditions {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) :
    let vx := cvx (Nonce := Nonce)
    let avx := AbstractABC.spec (PC := AbstractABC.PrivateCall)
      (Message := Message) (Nonce := Nonce)
    ProofBuilder.QueryContextCompatible codec fn vx.Eqvqy vx.Eqvctx ∧
    ProofBuilder.QueryEquivalencePreserved codec vx.Eqvqy avx.Eqvqy
      (ABCImplementation.interface (M := Message)) ∧
    ProofBuilder.ContextEquivalencePreserved codec fn vx.Eqvqy vx.Eqvctx
      avx.Eqvctx ∧
    ProofBuilder.QueryValidCompatible avx.Eqvqy (avx.Qyp crypto codec {}) := by
  refine ⟨?_, ?_, ?_, ProofBuilder.queryValidCompatible_eq _⟩
  · intro evt ctx q q' h
    have h1 : q.first = q'.first := h.1
    refine ⟨rfl, ?_⟩
    show ({ submit := q.first.decided } : ACAPI.Context) =
      { submit := q'.first.decided }
    rw [h1]
  · intro evt q q' h
    have h2 : q.second = q'.second := h.2
    show ({ decided := q.second.confirmed, detected := q.second.detected,
            checkCulprit := q.second.checkCulprit } : ABCAPI.Query) =
      { decided := q'.second.confirmed, detected := q'.second.detected,
        checkCulprit := q'.second.checkCulprit }
    rw [h2]
  · intro evt q ctx ctx' h
    have h' : ctx = ctx' := h.2
    subst h'
    exact ⟨rfl, rfl⟩

theorem state_condition_at {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pc : PC)
    (params : List (Option ABCAPI.Parameters)) (st : State) :
    ProofBuilder.TransparentSemiReducedConditionsStateAt crypto codec
      interpretExtra interpretNode Invar (ProofBuilder.InitAt
        (ProofBuilder.mapParams ABCImplementation.pp params)
        ((cvx (Nonce := Nonce)).Init pc
          (ProofBuilder.mapParams ABCImplementation.pp params)))
      (ProofBuilder.PublicInit params
        ((AbstractABC.spec (PC := AbstractABC.PrivateCall)
          (Message := Message) (Nonce := Nonce)).Init {} params)) st := by
  rintro ⟨-, -, ⟨hpub1, hinit1⟩, ⟨-, hinit2⟩⟩
  have hi1 : AbstractConsensus.Init (state1 st) := hinit1
  have hi2 : AbstractAC.InitNodes (nodes2 st) := hinit2
  refine ⟨⟨AbstractConsensus.inv_init _ hi1, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i x hx v hv
    rw [hi2 i x.second (honestNode_second hx)] at hv
    cases hv
  · intro i x hx hn
    rw [hi1.1 i x.first (honestNode_first hx)] at hn
    cases hn
  · intro i p hp
    exact hpub1 i (ABCImplementation.pp p).1
      (by rw [computeParams0_mapParams]; exact honestNode_map.2 ⟨p, hp, rfl⟩)
  · intro id node hnode
    obtain ⟨x, hx, rfl⟩ := honestNode_of_abs hnode
    have h1 := hi1.1 id x.first (honestNode_first hx)
    have h2 := hi2 id x.second (honestNode_second hx)
    unfold absNode
    rw [h1, h2]
    rfl
  · exact hi1.2

theorem query_condition_at {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pc : PC) (st : State) (id : NodeID)
    (evt : Event) (qy : Query) :
    ProofBuilder.TransparentSemiReducedConditionsQueryAt crypto codec Invar
      ((cvx (Nonce := Nonce)).Qyp crypto codec pc)
      ((AbstractABC.spec (PC := AbstractABC.PrivateCall)
        (Message := Message) (Nonce := Nonce)).Qyp crypto codec {})
      interpretExtra interpretNode
      (ABCImplementation.interface (M := Message)) st id evt qy := by
  rintro ⟨-, -, h2⟩
  simp only [AbstractAC.spec, ProofBuilder.Vertex.build,
    AbstractAC.QueryValid] at h2
  show AbstractABC.QueryValid (interp codec st) id evt _
  unfold AbstractABC.QueryValid
  cases hx : st.nodes[id]? with
  | none =>
    unfold ifHonest
    rw [interp_nodes, List.getElem?_map, hx]
    trivial
  | some o =>
    cases o with
    | none =>
      unfold ifHonest
      rw [interp_nodes, List.getElem?_map, hx]
      trivial
    | some n =>
      have hn : HonestNode st.nodes id n := hx
      have hn2 : HonestNode (nodes2 st) id n.second := honestNode_second hn
      rw [ifHonest_of_honestNode hn2] at h2
      rw [ifHonest_of_honestNode (honestNode_abs hn), acNodes_interp]
      obtain ⟨c1, c2, c3, c4, c5⟩ := h2
      refine ⟨c1, c2, c3, ?_, c5⟩
      intro k nk F hk hF
      obtain ⟨x, hx', rfl⟩ := honestNode_of_abs hk
      exact c4 k x.second F (honestNode_second hx') hF

theorem transition_condition_at {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pc : PC) (st : State)
    (tr : Transition Nonce) (qy : Option Query) :
    ProofBuilder.TransparentSemiReducedConditionsTransitionAt crypto codec
      (cvx (Nonce := Nonce)).ctx0 fn Invar interpretExtra interpretNode
      interpretTransition ((cvx (Nonce := Nonce)).extra' crypto codec pc)
      ((AbstractABC.spec (PC := AbstractABC.PrivateCall)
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
      ((AbstractABC.spec (PC := AbstractABC.PrivateCall)
        (Message := Message) (Nonce := Nonce)).extra' crypto codec {})
      ((cvx (Nonce := Nonce)).node' crypto codec pc)
      ((AbstractABC.spec (PC := AbstractABC.PrivateCall)
        (Message := Message) (Nonce := Nonce)).node' crypto codec {})
      ((cvx (Nonce := Nonce)).Qyp crypto codec pc) (fun _ _ => True) st tr qy
      id := by
  intro h
  obtain ⟨hI, hqv, -, hs, -⟩ := h
  have hn : st.nodes[id]! = some (st.nodes[id]!.get hs) := by simp
  rcases tr with ⟨⟨g⟩ | ⟨dest, ctx, l⟩, abs⟩
  · rfl
  · generalize st.nodes[id]!.get hs = n at hn ⊢
    exact node_step crypto codec pc st ⟨.local_ dest ctx l, abs⟩ qy hqv id n
      (honestNode_iff_getElem!.2 hn) dest ctx l rfl

theorem task_condition_at {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pc : PC) (atask : AbstractABC.Task)
    (st : State) (tr : Transition Nonce) (qy : Option Query) :
    ProofBuilder.TransparentSemiReducedConditionsTransitionTaskAt crypto codec
      (cvx (Nonce := Nonce)).ctx0 fn Invar Orders.Nat_ interpretExtra
      interpretNode interpretTransition measure_
      ((cvx (Nonce := Nonce)).extra' crypto codec pc)
      ((cvx (Nonce := Nonce)).node' crypto codec pc)
      ((cvx (Nonce := Nonce)).Qyp crypto codec pc)
      ((cvx (Nonce := Nonce)).Fair crypto codec pc)
      ((AbstractABC.spec (PC := AbstractABC.PrivateCall)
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

end Async.ABCRestriction
