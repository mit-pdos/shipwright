import PB.Spec
import PB.Properties
import PB.Implementation
import PB.Alone.Implementation
import PB.Main
import Async.Link.Spec
import Async.Link.AbstractProof
import Framework.HonestNodeProof

open Runtime (NodeID)
open Async.Runtime (Event)
open Async.Network (Cryptosystem)
open Classical

namespace Async.PBAloneRestriction

abbrev Message := PBImplementation.Message

abbrev CSig :=
  AbstractPB.sig PBAPI.Context AbstractPB.PrivateCall Message

abbrev ASig := AbstractPB.sig PBAPI.Input AbstractPB.PrivateCall Message

noncomputable def cvx {Nonce : Type} : ProofBuilder.Vertex CSig Nonce :=
  AbstractPB.spec AbstractPB.contextReader PBImplementation.Message.propose

noncomputable def avx {Nonce : Type} : ProofBuilder.Vertex ASig Nonce :=
  AbstractPB.spec AbstractPB.inputReader PBImplementation.Message.propose

abbrev fn := PBAlone.context (M := Message)

def interpretExtra (codec : Codec.Bytes Message) (st : AbstractPB.State) :
    AbstractPB.ExtraState :=
  st.extra

def interpretNode (codec : Codec.Bytes Message) (st : AbstractPB.State)
    (id : NodeID) (node : AbstractPB.Node) : AbstractPB.Node :=
  node

def interpretTransition {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractPB.State)
    (tr : AbstractNetwork.Transition PBAPI.Input Nonce
      AbstractPB.ExtraTransition) (query : Option PBAPI.Query) :
    AbstractPB.ExtraTransition :=
  tr.abs

def measure_ (codec : Codec.Bytes Message) (task : AbstractPB.Task)
    (st : AbstractPB.State) : Nat × ProofBuilder.AbstractTask AbstractPB.Task :=
  (0, .extraF task)

def Invar {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractPB.State) : Prop :=
  True

abbrev Edge (Nonce : Type) :=
  ProofBuilder.AbstractEdge AbstractPB.ExtraState AbstractPB.ExtraState
    AbstractPB.ExtraTransition AbstractPB.ExtraTransition AbstractPB.Node
    AbstractPB.Node Message PBAPI.Query PBAPI.Input Nonce AbstractPB.Task
    AbstractPB.Task Nat

noncomputable def refinement {Nonce : Type}
    (aparams : List (Option PBAPI.Parameters)) (crypto : Cryptosystem Nonce) :
    Edge Nonce :=
  { pfx0 := 0,
    Less := Orders.Nat_,
    refst := interpretExtra,
    refn := interpretNode,
    reftr := interpretTransition,
    measure := measure_,
    Invar := Invar }

noncomputable def proof {Nonce : Type} :
    ProofBuilder.Edge Nonce Nat CSig ASig :=
  { ref := fun _ aparams crypto => refinement aparams crypto,
    cspec := AbstractPB.proofSpec AbstractPB.contextReader
      PBImplementation.Message.propose,
    aspec := AbstractPB.proofSpec AbstractPB.inputReader
      PBImplementation.Message.propose,
    apcall := fun pc => pc,
    prog := PBAlone.edge,
    cContextStep := AbstractPB.contextStep AbstractPB.contextReader }

theorem param_refinement (params : List (Option PBAPI.Parameters))
    (h : ProofBuilder.Params.Agree PBAPI.Parameters.sender params) :
    ProofBuilder.Params.Agree PBAPI.Parameters.sender
      (ProofBuilder.mapParams PBAlone.pp params) := by
  rw [PBMain.mapParams_id]
  exact h

def Traverses {Nonce : Type} (pcall : AbstractPB.PrivateCall)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (aparams : List (Option PBAPI.Parameters)) : Prop :=
  ProofBuilder.TransparentSemiReducedConditions crypto codec
    (refinement aparams crypto) fn
    (PBAlone.interface (M := Message))
    (ProofBuilder.mapParams PBAlone.pp aparams) aparams (cvx (Nonce := Nonce))
    pcall (avx (Nonce := Nonce)) pcall
    (AbstractPB.contextStep AbstractPB.contextReader) none

theorem interp_eq (codec : Codec.Bytes Message) (st : AbstractPB.State) :
    ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode st =
      st := by
  have h : ProofBuilder.semiInterpretNodes interpretNode codec st =
      st.nodes := by
    apply List.ext_getElem
    · simp [ProofBuilder.semiInterpretNodes]
    · intro i h1 h2
      simp only [ProofBuilder.semiInterpretNodes, Dafny.Seq.getElem_gen,
        Fin.getElem_fin]
      split <;> simp_all [interpretNode]
  unfold ProofBuilder.semiInterpretStateExtra
  rw [h]
  rfl

theorem query_of_present {Nonce : Type} {crypto : Cryptosystem Nonce}
    {codec : Codec.Bytes Message}
    {qok : AbstractPB.State → NodeID → Event → PBAPI.Query → Prop}
    {st : AbstractPB.State} {dest : NodeID} {ctx : PBAPI.Input}
    {l : Network.LocalTransition Nonce} {qy : Option PBAPI.Query}
    (hq : ProofBuilder.QueryValidity crypto codec qok st (.local_ dest ctx l)
      qy) {n : AbstractPB.Node} (hn : HonestNode st.nodes dest n) :
    ∃ q, qy = some q := by
  obtain ⟨h, -⟩ := honestNode_iff_get.mp hn
  exact Option.isSome_iff_exists.mp (hq.1.mp h)

theorem nextExtra_agree {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (ctx0 : PBAPI.Context)
    {qok : AbstractPB.State → NodeID → Event → PBAPI.Query → Prop}
    (st : AbstractPB.State) (tr : AbstractPB.Transition PBAPI.Input Nonce)
    (qy : Option PBAPI.Query)
    (hq : ProofBuilder.QueryValidity crypto codec qok st tr.base qy) :
    AbstractPB.nextExtra AbstractPB.contextReader st
        ⟨ProofBuilder.restrictTransition fn crypto codec ctx0 qy tr.base,
          tr.abs⟩ = AbstractPB.nextExtra AbstractPB.inputReader st tr := by
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · rfl
  · cases qy with
    | some q => cases l <;> rfl
    | none =>
      have hne : ¬ (dest = st.extra.sender ∧ AbstractPB.HonestSender st ∧
          st.extra.proposal = none) := by
        rintro ⟨rfl, ⟨s, hs⟩, -⟩
        obtain ⟨q, h⟩ := query_of_present hq hs
        cases h
      cases l with
      | message src msg presigs => rfl
      | interrupt =>
        simp only [AbstractPB.nextExtra, ProofBuilder.restrictTransition, hne,
          ↓reduceIte]
        split <;> split <;> rfl

theorem nextNode_agree {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (ctx0 : PBAPI.Context)
    {qok : AbstractPB.State → NodeID → Event → PBAPI.Query → Prop}
    (st : AbstractPB.State) (tr : AbstractPB.Transition PBAPI.Input Nonce)
    (qy : Option PBAPI.Query)
    (hq : ProofBuilder.QueryValidity crypto codec qok st tr.base qy)
    (id : NodeID) (n : AbstractPB.Node) (hn : HonestNode st.nodes id n) :
    AbstractPB.nextNode AbstractPB.contextReader crypto st
        ⟨ProofBuilder.restrictTransition fn crypto codec ctx0 qy tr.base,
          tr.abs⟩ id n =
      AbstractPB.nextNode AbstractPB.inputReader crypto st tr id n := by
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · cases abs <;> rfl
  · by_cases hd : dest = id
    · subst hd
      obtain ⟨q, rfl⟩ := query_of_present hq hn
      cases abs <;> cases l <;> rfl
    · cases abs <;> cases l <;>
        simp [AbstractPB.nextNode, ProofBuilder.restrictTransition, hd]

theorem side_conditions {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pcall : AbstractPB.PrivateCall) :
    let vx := cvx (Nonce := Nonce)
    let avx := avx (Nonce := Nonce)
    Equivalence_.Relation avx.Eqvqy ∧
    ProofBuilder.QueryContextCompatible codec fn vx.Eqvqy vx.Eqvctx ∧
    ProofBuilder.QueryEquivalencePreserved codec vx.Eqvqy avx.Eqvqy
      (PBAlone.interface (M := Message)) ∧
    ProofBuilder.ContextEquivalencePreserved codec fn vx.Eqvqy vx.Eqvctx
      avx.Eqvctx ∧
    ProofBuilder.QueryValidCompatible avx.Eqvqy (avx.Qyp crypto codec pcall) :=
  ⟨ProofBuilder.relation_eq, ProofBuilder.queryContextCompatible_eq _ _,
    ProofBuilder.queryEquivalencePreserved_eq _ _,
    ProofBuilder.contextEquivalencePreserved_eq _ _,
    ProofBuilder.queryValidCompatible_eq _⟩

theorem state_condition_at {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pcall : AbstractPB.PrivateCall)
    (aparams : List (Option PBAPI.Parameters)) (st : AbstractPB.State) :
    ProofBuilder.TransparentSemiReducedConditionsStateAt crypto codec
      interpretExtra interpretNode Invar (ProofBuilder.InitAt (S := CSig)
        (ProofBuilder.mapParams PBAlone.pp aparams)
        ((cvx (Nonce := Nonce)).Init pcall
          (ProofBuilder.mapParams PBAlone.pp aparams)))
      (ProofBuilder.PublicInit (S := ASig) aparams
        ((avx (Nonce := Nonce)).Init pcall aparams)) st := by
  rintro ⟨-, hpub, hinit⟩
  refine ⟨trivial, ?_⟩
  rw [interp_eq]
  rw [PBMain.mapParams_id] at hpub
  exact ⟨hpub, hinit⟩

theorem query_condition_at {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pcall : AbstractPB.PrivateCall)
    (st : AbstractPB.State) (id : NodeID) (evt : Event) (qy : PBAPI.Query) :
    ProofBuilder.TransparentSemiReducedConditionsQueryAt crypto codec Invar
      ((cvx (Nonce := Nonce)).Qyp crypto codec pcall)
      ((avx (Nonce := Nonce)).Qyp crypto codec pcall)
      interpretExtra interpretNode
      (PBAlone.interface (M := Message)) st id
      evt qy := by
  rintro ⟨-, h⟩
  show AbstractPB.QueryValid crypto codec PBImplementation.Message.propose
    (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode
      st) id evt qy
  rw [interp_eq]
  exact h

theorem transition_condition_at {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pcall : AbstractPB.PrivateCall)
    (st : AbstractPB.State) (tr : AbstractPB.Transition PBAPI.Input Nonce)
    (qy : Option PBAPI.Query) :
    ProofBuilder.TransparentSemiReducedConditionsTransitionAt crypto codec
      (cvx (Nonce := Nonce)).ctx0 fn Invar interpretExtra interpretNode
      interpretTransition ((cvx (Nonce := Nonce)).extra' crypto codec pcall)
      ((avx (Nonce := Nonce)).extra' crypto codec pcall)
      ((cvx (Nonce := Nonce)).node' crypto codec pcall)
      ((cvx (Nonce := Nonce)).Qyp crypto codec pcall) (fun _ _ => True) st tr
      qy := by
  rintro ⟨-, hq, -⟩
  refine ⟨trivial, ?_⟩
  show (ProofBuilder.next (AbstractPB.nextExtra AbstractPB.contextReader)
      (AbstractPB.nextNode AbstractPB.contextReader crypto) st
      ⟨ProofBuilder.restrictTransition fn crypto codec
        (cvx (Nonce := Nonce)).ctx0 qy tr.base, tr.abs⟩).extra =
    AbstractPB.nextExtra AbstractPB.inputReader
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode
        st) tr
  rw [interp_eq, ← nextExtra_agree crypto codec _ st tr qy hq]
  rcases tr with ⟨⟨g⟩ | ⟨dest, ctx, l⟩, abs⟩
  · cases g
    rfl
  · rfl

theorem transition_node_condition_at {Nonce : Type}
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (pcall : AbstractPB.PrivateCall) (st : AbstractPB.State)
    (tr : AbstractPB.Transition PBAPI.Input Nonce) (qy : Option PBAPI.Query)
    (id : NodeID) :
    ProofBuilder.TransparentSemiReducedConditionsTransitionNodeAt crypto codec
      (cvx (Nonce := Nonce)).ctx0 fn Invar interpretExtra interpretNode
      interpretTransition ((cvx (Nonce := Nonce)).extra' crypto codec pcall)
      ((avx (Nonce := Nonce)).extra' crypto codec pcall)
      ((cvx (Nonce := Nonce)).node' crypto codec pcall)
      ((avx (Nonce := Nonce)).node' crypto codec pcall)
      ((cvx (Nonce := Nonce)).Qyp crypto codec pcall) (fun _ _ => True) st tr
      qy id := by
  intro h
  have hq := h.2.1
  have hs := h.2.2.2.1
  have hn : HonestNode st.nodes id (st.nodes[id]!.get hs) :=
    honestNode_iff_get.mpr ⟨⟨h.2.2.1, hs⟩, rfl⟩
  rcases tr with ⟨⟨g⟩ | ⟨dest, ctx, l⟩, abs⟩
  · rfl
  · show AbstractPB.nextNode AbstractPB.contextReader crypto st
        ⟨ProofBuilder.restrictTransition fn crypto codec
          (cvx (Nonce := Nonce)).ctx0 qy (.local_ dest ctx l), abs⟩ id
        (st.nodes[id]!.get hs) =
      AbstractPB.nextNode AbstractPB.inputReader crypto
        (ProofBuilder.semiInterpretStateExtra codec interpretExtra
          interpretNode st) ⟨.local_ dest ctx l, abs⟩ id
        (st.nodes[id]!.get hs)
    rw [interp_eq]
    exact nextNode_agree crypto codec _ st ⟨.local_ dest ctx l, abs⟩ qy hq id
      _ hn

theorem task_condition_at {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pcall : AbstractPB.PrivateCall)
    (atask : AbstractPB.Task) (st : AbstractPB.State)
    (tr : AbstractPB.Transition PBAPI.Input Nonce) (qy : Option PBAPI.Query) :
    ProofBuilder.TransparentSemiReducedConditionsTransitionTaskAt crypto codec
      (cvx (Nonce := Nonce)).ctx0 fn Invar Orders.Nat_ interpretExtra
      interpretNode interpretTransition measure_
      ((cvx (Nonce := Nonce)).extra' crypto codec pcall)
      ((cvx (Nonce := Nonce)).node' crypto codec pcall)
      ((cvx (Nonce := Nonce)).Qyp crypto codec pcall)
      ((cvx (Nonce := Nonce)).Fair crypto codec pcall)
      ((avx (Nonce := Nonce)).Fair crypto codec pcall) (fun _ _ => True) atask
      st tr qy := by
  rintro ⟨-, hq, -⟩
  by_cases hf : AbstractPB.Fair AbstractPB.contextReader crypto atask st
    ⟨ProofBuilder.restrictTransition fn crypto codec
      (cvx (Nonce := Nonce)).ctx0 qy tr.base, tr.abs⟩
  · left
    show AbstractPB.Fair AbstractPB.inputReader crypto atask
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode
        st) tr
    rw [interp_eq]
    cases atask with
    | certifyF =>
      intro he
      obtain ⟨s, hs, hc⟩ := hf he
      refine ⟨s, hs, ?_⟩
      rw [← nextNode_agree crypto codec _ st tr qy hq _ s hs]
      exact hc
    | notifyF =>
      intro he
      obtain ⟨s, hs, hc⟩ := hf he
      refine ⟨s, hs, ?_⟩
      rw [← nextNode_agree crypto codec _ st tr qy hq _ s hs]
      exact hc
  · right; right
    exact ⟨hf, rfl, rfl⟩

theorem context_condition_at {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (pcall : AbstractPB.PrivateCall)
    (st : AbstractPB.State) (tr : AbstractPB.Transition PBAPI.Input Nonce)
    (qy : Option PBAPI.Query) :
    ProofBuilder.TransparentSemiReducedConditionsContextAt crypto codec
      (cvx (Nonce := Nonce)).ctx0 fn Invar interpretExtra interpretNode
      interpretTransition ((cvx (Nonce := Nonce)).Qyp crypto codec pcall)
      (ProofBuilder.ContextStepAt (proof (Nonce := Nonce)).cContextStep crypto
        codec pcall)
      (fun _ _ => True) st tr qy := by
  rintro ⟨-, hq, -⟩
  rcases tr with ⟨⟨g⟩ | ⟨dest, ctx, l⟩, abs⟩
  · trivial
  · cases l with
    | interrupt => trivial
    | message src msg presigs =>
      rintro ⟨n, hn⟩ - v p -
      obtain ⟨q, rfl⟩ := query_of_present hq hn
      rfl

theorem traversal {Nonce : Type} (pcall : AbstractPB.PrivateCall)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (aparams : List (Option PBAPI.Parameters)) :
    Traverses pcall crypto codec aparams := by
  obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ :=
    side_conditions (Nonce := Nonce) crypto codec pcall
  exact ⟨Orders.nat_spec, hs1, hs2, hs3, hs4, hs5,
    fun st => state_condition_at crypto codec pcall aparams st,
    fun st id evt qy => query_condition_at crypto codec pcall st id evt qy,
    fun st tr qy => transition_condition_at crypto codec pcall st tr qy,
    fun st tr qy id =>
      transition_node_condition_at crypto codec pcall st tr qy id,
    fun atask st tr qy => task_condition_at crypto codec pcall atask st tr qy,
    fun st tr qy => context_condition_at crypto codec pcall st tr qy⟩

theorem proof_ok {Nonce : Type} :
    ProofBuilder.EdgeOk (proof (Nonce := Nonce)) :=
  fun pcall crypto _ codec params _ =>
    ⟨param_refinement params, traversal pcall crypto codec params⟩

end Async.PBAloneRestriction
