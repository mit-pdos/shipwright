import ABC.ABC.Edge.Defs
import ABC.Behaviour
import Framework.HonestNodeProof

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem)
open Classical

namespace Async.ABCRestriction

theorem nodes1_eq {N1 N2 : Type} (nodes : List (Option (X2 N1 N2))) :
    AbstractProtocol2Sum.nodes1 nodes = nodes.map (Option.map (·.first)) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [AbstractProtocol2Sum.nodes1, Dafny.Seq.getElem_gen,
      List.getElem_map, Fin.getElem_fin]
    split <;> simp_all

theorem nodes2_eq {N1 N2 : Type} (nodes : List (Option (X2 N1 N2))) :
    AbstractProtocol2Sum.nodes2 nodes = nodes.map (Option.map (·.second)) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [AbstractProtocol2Sum.nodes2, Dafny.Seq.getElem_gen,
      List.getElem_map, Fin.getElem_fin]
    split <;> simp_all

theorem nodes1_getElem? {N1 N2 : Type} (nodes : List (Option (X2 N1 N2)))
    (i : Nat) : (AbstractProtocol2Sum.nodes1 nodes)[i]? =
      nodes[i]?.map (Option.map (·.first)) := by
  rw [nodes1_eq, List.getElem?_map]

theorem nodes2_getElem? {N1 N2 : Type} (nodes : List (Option (X2 N1 N2)))
    (i : Nat) : (AbstractProtocol2Sum.nodes2 nodes)[i]? =
      nodes[i]?.map (Option.map (·.second)) := by
  rw [nodes2_eq, List.getElem?_map]

theorem state1_nodes (st : State) :
    (state1 st).nodes = st.nodes.map (Option.map (·.first)) :=
  nodes1_eq _

theorem nodes2_def (st : State) :
    nodes2 st = st.nodes.map (Option.map (·.second)) :=
  nodes2_eq _

theorem interp_nodes (codec : Codec.Bytes Message) (st : State) :
    (interp codec st).nodes = st.nodes.map (Option.map absNode) := by
  apply List.ext_getElem
  · simp [ProofBuilder.semiInterpretStateExtra, ProofBuilder.semiInterpretNodes]
  · intro i h1 h2
    simp only [ProofBuilder.semiInterpretStateExtra,
      ProofBuilder.semiInterpretNodes, Dafny.Seq.getElem_gen,
      List.getElem_map, Fin.getElem_fin]
    split <;> simp_all [interpretNode]

theorem honestNode_first {st : State} {i : NodeID} {x : CSig.Node}
    (h : HonestNode st.nodes i x) : HonestNode (state1 st).nodes i x.first := by
  rw [state1_nodes, honestNode_map]
  exact ⟨x, h, rfl⟩

theorem honestNode_second {st : State} {i : NodeID} {x : CSig.Node}
    (h : HonestNode st.nodes i x) : HonestNode (nodes2 st) i x.second := by
  rw [nodes2_def, honestNode_map]
  exact ⟨x, h, rfl⟩

theorem honestNode_abs {codec : Codec.Bytes Message} {st : State}
    {i : NodeID} {x : CSig.Node} (h : HonestNode st.nodes i x) :
    HonestNode (interp codec st).nodes i (absNode x) := by
  rw [interp_nodes, honestNode_map]
  exact ⟨x, h, rfl⟩

theorem honestNode_of_first {st : State} {i : NodeID}
    {y : AbstractConsensus.Node} (h : HonestNode (state1 st).nodes i y) :
    ∃ x, HonestNode st.nodes i x ∧ x.first = y := by
  rw [state1_nodes, honestNode_map] at h
  exact h

theorem honestNode_of_second {st : State} {i : NodeID} {y : AbstractAC.Node}
    (h : HonestNode (nodes2 st) i y) :
    ∃ x, HonestNode st.nodes i x ∧ x.second = y := by
  rw [nodes2_def, honestNode_map] at h
  exact h

theorem honestNode_of_abs {codec : Codec.Bytes Message} {st : State}
    {i : NodeID} {y : AbstractABC.Node}
    (h : HonestNode (interp codec st).nodes i y) :
    ∃ x, HonestNode st.nodes i x ∧ absNode x = y := by
  rw [interp_nodes, honestNode_map] at h
  exact h

theorem nodes2_length (st : State) : (nodes2 st).length = st.nodes.length := by
  rw [nodes2_def, List.length_map]

theorem interp_length (codec : Codec.Bytes Message) (st : State) :
    (interp codec st).nodes.length = st.nodes.length := by
  rw [interp_nodes, List.length_map]

theorem acNodes_interp (codec : Codec.Bytes Message) (st : State) :
    AbstractABC.acNodes (interp codec st).nodes = nodes2 st := by
  unfold AbstractABC.acNodes
  rw [interp_nodes, nodes2_def, List.map_map]
  apply List.map_congr_left
  intro o _
  cases o <;> rfl

theorem dishonest_eq (st : State) :
    AbstractConsensus.dishonest (state1 st).nodes =
      AbstractAC.dishonest (nodes2 st) := by
  simp only [AbstractAC.dishonest, AbstractConsensus.dishonest, state1_nodes,
    nodes2_def, List.length_map, List.getElem?_map]
  apply Finset.filter_congr
  intro i _
  cases st.nodes[i]? with
  | none => simp
  | some o => cases o <;> simp

theorem honest_eq (st : State) : AbstractConsensus.honest (state1 st).nodes =
      AbstractAC.honest (nodes2 st) := by
  simp only [AbstractAC.honest, AbstractConsensus.honest, state1_nodes,
    nodes2_def, List.length_map, honestNode_map]
  apply Finset.filter_congr
  intro i _
  constructor
  · rintro ⟨_, n, hn, rfl⟩
    exact ⟨_, n, hn, rfl⟩
  · rintro ⟨_, n, hn, rfl⟩
    exact ⟨_, n, hn, rfl⟩

theorem state1_length (st : State) :
    (state1 st).nodes.length = st.nodes.length := by
  rw [state1_nodes, List.length_map]

theorem honestLeader_iff (codec : Codec.Bytes Message) (st : State) :
    AbstractABC.HonestLeader (interp codec st) ↔
      AbstractConsensus.HonestLeader (state1 st) := by
  unfold AbstractABC.HonestLeader AbstractConsensus.HonestLeader
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx, -⟩ := honestNode_of_abs hy
    exact ⟨x.first, honestNode_first hx⟩
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx, -⟩ := honestNode_of_first hy
    exact ⟨absNode x, honestNode_abs hx⟩

theorem present_of_state1 {st : State} {d : NodeID} {s : AbstractConsensus.Node}
    (h : HonestNode (state1 st).nodes d s) : ∃ x, st.nodes[d]! = some x := by
  obtain ⟨x, hx, -⟩ := honestNode_of_first h
  exact ⟨x, honestNode_iff_getElem!.1 hx⟩

theorem wrap_present {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) (d : NodeID) (ctx : ABCAPI.Context)
    (l : Network.LocalTransition Nonce) (q : Query)
    (hb : tr.base = .local_ d ctx l) (hx : ∃ x, st.nodes[d]! = some x)
    (hq : query = some q) :
    AbstractProtocol2Sum.wrapTransition (cvx (Nonce := Nonce)).ctx0 st
        (restricted crypto codec tr query).base =
      .local_ d (JoinProgram2Sum.X2.mk { propose := ctx.propose }
        { submit := q.first.decided }) l := by
  obtain ⟨x, hx⟩ := hx
  have hl : d < st.nodes.length := by
    by_contra hc
    rw [getElem!_neg st.nodes _ hc] at hx
    exact absurd hx (by simp)
  rcases tr with ⟨base, abs⟩
  simp only at hb
  subst hb hq
  simp only [restricted, ProofBuilder.restrictTransition,
    AbstractProtocol2Sum.wrapTransition]
  rw [ite_eq_left ⟨hl, by simp [hx]⟩]
  rfl

theorem wrap_local {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) (d : NodeID) (ctx : ABCAPI.Context)
    (l : Network.LocalTransition Nonce) (hb : tr.base = .local_ d ctx l) :
    ∃ cx, AbstractProtocol2Sum.wrapTransition (cvx (Nonce := Nonce)).ctx0 st
        (restricted crypto codec tr query).base = .local_ d cx l := by
  rcases tr with ⟨base, abs⟩
  simp only at hb
  subst hb
  simp only [restricted, ProofBuilder.restrictTransition,
    AbstractProtocol2Sum.wrapTransition]
  split_ifs <;> exact ⟨_, rfl⟩

theorem wrap_global {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) (g : Network.GlobalTransition)
    (hb : tr.base = .global g) :
    AbstractProtocol2Sum.wrapTransition (cvx (Nonce := Nonce)).ctx0 st
        (restricted crypto codec tr query).base = .global g := by
  rcases tr with ⟨base, abs⟩
  simp only at hb
  subst hb
  rfl

theorem child1_base {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) (d : NodeID) (ctx : ABCAPI.Context)
    (l : Network.LocalTransition Nonce) (hb : tr.base = .local_ d ctx l) :
    ∃ c l', (child1 crypto codec st tr query).base = .local_ d c l' ∧
      (l' = .interrupt ∨ l' = l) := by
  obtain ⟨cx, hw⟩ := wrap_local crypto codec st tr query d ctx l hb
  show ∃ c l', AbstractProtocol2Sum.lockstep1 codec
    (AbstractProtocol2Sum.wrapTransition (cvx (Nonce := Nonce)).ctx0 st
      (restricted crypto codec tr query).base) = _ ∧ _
  rw [hw]
  cases l with
  | interrupt => exact ⟨_, _, rfl, Or.inl rfl⟩
  | message s m p =>
    simp only [AbstractProtocol2Sum.lockstep1]
    split
    · exact ⟨_, _, rfl, Or.inr rfl⟩
    · exact ⟨_, _, rfl, Or.inl rfl⟩

theorem child2_base {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) (d : NodeID) (ctx : ABCAPI.Context)
    (l : Network.LocalTransition Nonce) (hb : tr.base = .local_ d ctx l) :
    ∃ c l', (child2 crypto codec st tr query).base = .local_ d c l' ∧
      (l' = .interrupt ∨ l' = l) := by
  obtain ⟨cx, hw⟩ := wrap_local crypto codec st tr query d ctx l hb
  show ∃ c l', AbstractProtocol2Sum.lockstep2 codec
    (AbstractProtocol2Sum.wrapTransition (cvx (Nonce := Nonce)).ctx0 st
      (restricted crypto codec tr query).base) = _ ∧ _
  rw [hw]
  cases l with
  | interrupt => exact ⟨_, _, rfl, Or.inl rfl⟩
  | message s m p =>
    simp only [AbstractProtocol2Sum.lockstep2]
    split
    · exact ⟨_, _, rfl, Or.inr rfl⟩
    · exact ⟨_, _, rfl, Or.inl rfl⟩

theorem child1_present {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) (d : NodeID) (ctx : ABCAPI.Context)
    (l : Network.LocalTransition Nonce) (q : Query)
    (hb : tr.base = .local_ d ctx l) (hx : ∃ x, st.nodes[d]! = some x)
    (hq : query = some q) : ∃ l', (child1 crypto codec st tr query).base =
        .local_ d { propose := ctx.propose } l' ∧
      (l' = .interrupt ∨ l' = l) := by
  have hw := wrap_present crypto codec st tr query d ctx l q hb hx hq
  show ∃ l', AbstractProtocol2Sum.lockstep1 codec
    (AbstractProtocol2Sum.wrapTransition (cvx (Nonce := Nonce)).ctx0 st
      (restricted crypto codec tr query).base) = _ ∧ _
  rw [hw]
  cases l with
  | interrupt => exact ⟨_, rfl, Or.inl rfl⟩
  | message s m p =>
    simp only [AbstractProtocol2Sum.lockstep1]
    split
    · exact ⟨_, rfl, Or.inr rfl⟩
    · exact ⟨_, rfl, Or.inl rfl⟩

theorem child2_present {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) (d : NodeID) (ctx : ABCAPI.Context)
    (l : Network.LocalTransition Nonce) (q : Query)
    (hb : tr.base = .local_ d ctx l) (hx : ∃ x, st.nodes[d]! = some x)
    (hq : query = some q) : ∃ l', (child2 crypto codec st tr query).base =
        .local_ d { submit := q.first.decided } l' ∧
      (l' = .interrupt ∨ l' = l) := by
  have hw := wrap_present crypto codec st tr query d ctx l q hb hx hq
  show ∃ l', AbstractProtocol2Sum.lockstep2 codec
    (AbstractProtocol2Sum.wrapTransition (cvx (Nonce := Nonce)).ctx0 st
      (restricted crypto codec tr query).base) = _ ∧ _
  rw [hw]
  cases l with
  | interrupt => exact ⟨_, rfl, Or.inl rfl⟩
  | message s m p =>
    simp only [AbstractProtocol2Sum.lockstep2]
    split
    · exact ⟨_, rfl, Or.inr rfl⟩
    · exact ⟨_, rfl, Or.inl rfl⟩

theorem child2_of_child1_message {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (query : Option Query) (d : NodeID)
    (c : ConsensusAPI.Context) (src : NodeID)
    (msg : Network.Message) (ps : List (Network.LazySignature × Nonce))
    (hb : (child1 crypto codec st tr query).base =
      .local_ d c (.message src msg ps)) :
    ∃ ctx l, tr.base = .local_ d ctx l ∧ ∃ c2,
      (child2 crypto codec st tr query).base = .local_ d c2 .interrupt := by
  rcases tr with ⟨⟨g⟩ | ⟨d', ctx, l⟩, abs⟩
  · have hw := wrap_global crypto codec st ⟨.global g, abs⟩ query g rfl
    have h1 : (child1 crypto codec st ⟨.global g, abs⟩ query).base =
        .global g := by
      show AbstractProtocol2Sum.lockstep1 codec
        (AbstractProtocol2Sum.wrapTransition (cvx (Nonce := Nonce)).ctx0 st
          (restricted crypto codec ⟨.global g, abs⟩ query).base) = _
      rw [hw]
      rfl
    rw [h1] at hb
    cases hb
  obtain ⟨cx, hw⟩ := wrap_local crypto codec st ⟨.local_ d' ctx l, abs⟩ query
    d' ctx l rfl
  have h1 : AbstractProtocol2Sum.lockstep1 codec (.local_ d' cx l) =
      .local_ d c (.message src msg ps) := by
    rw [← hw]
    exact hb
  refine ⟨ctx, l, ?_, ?_⟩
  · cases l with
    | interrupt =>
      simp only [AbstractProtocol2Sum.lockstep1,
        Network.Transition.local_.injEq] at h1
      obtain ⟨-, -, h⟩ := h1
      cases h
    | message s m p =>
      simp only [AbstractProtocol2Sum.lockstep1] at h1
      split at h1 <;>
      · simp only [Network.Transition.local_.injEq] at h1
        obtain ⟨rfl, -, -⟩ := h1
        rfl
  · show ∃ c2, AbstractProtocol2Sum.lockstep2 codec
      (AbstractProtocol2Sum.wrapTransition (cvx (Nonce := Nonce)).ctx0 st
        (restricted crypto codec ⟨.local_ d' ctx l, abs⟩ query).base) = _
    rw [hw]
    cases l with
    | interrupt =>
      simp only [AbstractProtocol2Sum.lockstep1,
        Network.Transition.local_.injEq] at h1
      obtain ⟨-, -, h⟩ := h1
      cases h
    | message s m p =>
      simp only [AbstractProtocol2Sum.lockstep1] at h1
      simp only [AbstractProtocol2Sum.lockstep2]
      cases hdec : codec.dec m with
      | none =>
        rw [hdec] at h1
        simp only [Network.Transition.local_.injEq] at h1
        obtain ⟨-, -, h⟩ := h1
        cases h
      | some u =>
        cases u with
        | first m' =>
          rw [hdec] at h1
          simp only [Network.Transition.local_.injEq] at h1
          obtain ⟨rfl, -, -⟩ := h1
          exact ⟨_, rfl⟩
        | second m' =>
          rw [hdec] at h1
          simp only [Network.Transition.local_.injEq] at h1
          obtain ⟨-, -, h⟩ := h1
          cases h

theorem next_local {E T N C Nonce : Type}
    (f : ProofBuilder.AbstractState E N → AbstractNetwork.Transition C Nonce T →
      E)
    (g : ProofBuilder.AbstractState E N → AbstractNetwork.Transition C Nonce T →
      NodeID → N → N) (s : ProofBuilder.AbstractState E N)
    (t : AbstractNetwork.Transition C Nonce T) (d : NodeID) (c : C)
    (l : Network.LocalTransition Nonce) (h : t.base = .local_ d c l) :
    ProofBuilder.next f g s t =
      { extra := f s t, nodes := ProofBuilder.nextNodes g s t } := by
  rcases t with ⟨base, abs⟩
  simp only at h
  subst h
  rfl

noncomputable abbrev cnext {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pc : PC) (st : State)
    (tr : Transition Nonce) (qy : Option Query) : State :=
  ProofBuilder.next ((cvx (Nonce := Nonce)).extra' crypto codec pc)
    ((cvx (Nonce := Nonce)).node' crypto codec pc) st
    (restricted crypto codec tr qy)

noncomputable def stepNode {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State) (tr : Transition Nonce)
    (qy : Option Query) (i : NodeID) (n : CSig.Node) : CSig.Node :=
  JoinProgram2Sum.X2.mk (postBC crypto codec st tr qy i n.first)
    (postAC crypto codec st tr qy i n.second)

theorem node'_eq {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pc : PC) (st : State)
    (tr : Transition Nonce) (qy : Option Query) (i : NodeID) (n : CSig.Node) :
    (cvx (Nonce := Nonce)).node' crypto codec pc st (restricted crypto codec tr
      qy) i n = stepNode crypto codec st tr qy i n :=
  rfl

theorem cnext_state1 {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pc : PC) (st : State)
    (tr : Transition Nonce) (qy : Option Query) :
    state1 (cnext crypto codec pc st tr qy) =
      AbstractConsensus.next (state1 st) (child1 crypto codec st tr qy) := by
  rcases tr with ⟨⟨g⟩ | ⟨d, ctx, l⟩, abs⟩
  · cases g
    rfl
  · obtain ⟨c, l', hcb, -⟩ :=
      child1_base crypto codec st ⟨.local_ d ctx l, abs⟩ qy d ctx l rfl
    unfold cnext AbstractConsensus.next
    rw [next_local _ _ _ _ d _ l rfl, next_local _ _ _ _ d c l' hcb]
    simp only [state1, AbstractProtocol2Sum.state1,
      ProofBuilder.AbstractState.mk.injEq]
    refine ⟨rfl, ?_⟩
    apply List.ext_getElem?
    intro i
    rw [nodes1_getElem?, ABCBehaviour.nextNodes_getElem?,
      ABCBehaviour.nextNodes_getElem?, nodes1_getElem?]
    cases st.nodes[i]? with
    | none => rfl
    | some o => cases o <;> rfl

theorem cnext_nodes2 {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pc : PC) (st : State)
    (tr : Transition Nonce) (qy : Option Query) :
    nodes2 (cnext crypto codec pc st tr qy) =
      AbstractAC.stepNodes crypto.threshold (nodes2 st)
        (acStep crypto codec st tr qy) := by
  apply List.ext_getElem?
  intro i
  rw [AbstractAC.stepNodes_getElem?]
  simp only [nodes2, AbstractProtocol2Sum.state2]
  rw [nodes2_getElem?, nodes2_getElem?]
  rcases tr with ⟨⟨g⟩ | ⟨d, ctx, l⟩, abs⟩
  · cases g
    show (st.nodes[i]?).map _ = _
    cases st.nodes[i]? with
    | none => rfl
    | some o =>
      cases o with
      | none => rfl
      | some x => rfl
  · unfold cnext
    rw [next_local _ _ _ _ d _ l rfl]
    show (ProofBuilder.nextNodes _ st _)[i]?.map _ = _
    rw [ABCBehaviour.nextNodes_getElem?]
    cases st.nodes[i]? with
    | none => rfl
    | some o => cases o <;> rfl

theorem cnext_getElem? {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pc : PC) (st : State)
    (tr : Transition Nonce) (qy : Option Query) (i : Nat) :
    (cnext crypto codec pc st tr qy).nodes[i]? =
      st.nodes[i]?.map (Option.map (stepNode crypto codec st tr qy i)) := by
  rcases tr with ⟨⟨g⟩ | ⟨d, ctx, l⟩, abs⟩
  · cases g
    have h : ∀ n, stepNode crypto codec st ⟨.global .noop, abs⟩ qy i n = n :=
      fun n => rfl
    show st.nodes[i]? = _
    cases st.nodes[i]? with
    | none => rfl
    | some o => cases o <;> simp [h]
  · unfold cnext
    rw [next_local _ _ _ _ d _ l rfl, ABCBehaviour.nextNodes_getElem?]
    rfl

theorem cnext_honestNode {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pc : PC) (st : State)
    (tr : Transition Nonce) (qy : Option Query) (i : NodeID) (x : CSig.Node)
    (h : HonestNode (cnext crypto codec pc st tr qy).nodes i x) :
    ∃ x0, HonestNode st.nodes i x0 ∧ x = stepNode crypto codec st tr qy i x0
    := by
  unfold HonestNode at h ⊢
  rw [cnext_getElem?] at h
  cases ho : st.nodes[i]? with
  | none => simp [ho] at h
  | some o =>
    cases o with
    | none => simp [ho] at h
    | some x0 =>
      simp only [ho, Option.map_some, Option.some.injEq] at h
      exact ⟨x0, rfl, h.symm⟩

theorem cnext_honestNode_of {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pc : PC) (st : State)
    (tr : Transition Nonce) (qy : Option Query) (i : NodeID) (x : CSig.Node)
    (h : HonestNode st.nodes i x) :
    HonestNode (cnext crypto codec pc st tr qy).nodes i
      (stepNode crypto codec st tr qy i x) := by
  unfold HonestNode at h ⊢
  rw [cnext_getElem?, h]
  rfl

theorem cnext_length {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pc : PC) (st : State)
    (tr : Transition Nonce) (qy : Option Query) :
    (cnext crypto codec pc st tr qy).nodes.length = st.nodes.length := by
  have h := congrArg List.length (cnext_nodes2 crypto codec pc st tr qy)
  rw [AbstractAC.stepNodes_length, nodes2_length, nodes2_length] at h
  exact h

theorem cnext_extra1 {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pc : PC) (st : State)
    (tr : Transition Nonce) (qy : Option Query) :
    (cnext crypto codec pc st tr qy).extra.first =
      AbstractConsensus.nextExtra (state1 st)
      (child1 crypto codec st tr qy) := by
  have h := congrArg ProofBuilder.AbstractState.extra
    (cnext_state1 crypto codec pc st tr qy)
  rw [AbstractConsensus.next_extra] at h
  exact h

end Async.ABCRestriction
