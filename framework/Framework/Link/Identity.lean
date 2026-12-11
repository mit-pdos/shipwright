import Framework.Link.Implementation

open Runtime (NodeID Event)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ProofBuilderIdentity

def IdentityOk {PC PP M NN : Type} {S : ProofBuilder.Sig PP PC M}
    (vx : ProofBuilder.Vertex S NN) : Prop :=
  ∀ crypto codec pcall, Equivalence_.Relation vx.Eqvqy ∧ (∀ c, vx.Eqvctx c c) ∧
    ProofBuilder.QueryValidCompatible vx.Eqvqy (vx.Qyp crypto codec pcall) ∧
    (∀ (st : S.State) (tr : S.Transition NN),
      (tr.base = .global .noop ∨ (tr.base = .global .tick ∧ ¬ vx.Tickp st)) →
      vx.extra' crypto codec pcall st tr = st.extra) ∧
    (∀ (st : S.State) (abs : S.ExtraTransition) dest ctx l,
      ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true) →
      let tr : S.Transition NN := { base := .local_ dest ctx l, abs := abs }
      let tr0 : S.Transition NN :=
        { base := .local_ dest vx.ctx0 l, abs := abs }
      vx.extra' crypto codec pcall st tr0 = vx.extra' crypto codec pcall st tr ∧
      (∀ id n, id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
        vx.node' crypto codec pcall st tr0 id n =
          vx.node' crypto codec pcall st tr id n) ∧
      (∀ t, vx.Fair crypto codec pcall t st tr0 ↔
        vx.Fair crypto codec pcall t st tr))

def identityRef {PC PP M NN : Type} {S : ProofBuilder.Sig PP PC M} (_pcall : PC)
    (_params : List (Option PP)) (_crypto : Cryptosystem NN) :
    ProofBuilder.AbstractEdge S.ExtraState S.ExtraState S.ExtraTransition
      S.ExtraTransition S.Node
      S.Node M S.Query S.Context NN S.Task S.Task Nat :=
  { pfx0 := 0,
    Less := Orders.Nat_,
    refst := fun _ st => st.extra,
    refn := fun _ _ _ n => n,
    reftr := fun _ _ _ tr _ => tr.abs,
    measure := fun _ t _ => (0, .extraF t),
    Invar := fun _ _ _ => True }

def identityEdge {M PP PC NN : Type} {S : ProofBuilder.Sig PP PC M} (pp0 : PP)
    (paramsok : List (Option PP) → Prop) (vx : ProofBuilder.Vertex S NN) :
    ProofBuilder.Edge NN Nat S S :=
  { ref := identityRef,
    cspec := { ParamsOk := paramsok, vx := vx },
    aspec := { ParamsOk := paramsok, vx := vx },
    apcall := fun pcall => pcall,
    prog :=
      { pp0 := pp0, pp := fun p => p, ctx := fun _ _ _ c => c, qy :=
         fun _ _ q => q } }

theorem mapParams_id {PP : Type} (params : List (Option PP)) :
    ProofBuilder.mapParams (fun p => p) params = params := by
  apply List.ext_getElem
  · simp [ProofBuilder.mapParams]
  · intro i h1 h2
    simp only [ProofBuilder.mapParams, Dafny.Seq.getElem_gen]
    split <;> simp_all

theorem semiInterpret_id {S N M : Type} (codec : Codec.Bytes M)
    (st : ProofBuilder.AbstractState S N) :
    ProofBuilder.semiInterpretStateExtra codec (fun _ st => st.extra)
      (fun _ _ _ n => n) st = st := by
  have hn : ProofBuilder.semiInterpretNodes (fun _ _ _ n => n) codec st =
      st.nodes := by
    apply List.ext_getElem
    · simp [ProofBuilder.semiInterpretNodes]
    · intro i h1 h2
      simp only [ProofBuilder.semiInterpretNodes, Dafny.Seq.getElem_gen]
      split <;> simp_all
  cases st
  simp only [ProofBuilder.semiInterpretStateExtra] at hn ⊢
  rw [hn]

theorem next_extra {PP PC M NN : Type} {S : ProofBuilder.Sig PP PC M}
    (tickOk : S.State → Prop)
    (extra' : S.State → S.Transition NN → S.ExtraState)
    (node' : S.State → S.Transition NN → NodeID → S.Node → S.Node)
    (hframe : ∀ (st : S.State) (tr : S.Transition NN),
      (tr.base = .global .noop ∨ (tr.base = .global .tick ∧ ¬ tickOk st)) →
      extra' st tr = st.extra) (st : S.State) (tr : S.Transition NN) :
    (ProofBuilder.next tickOk extra' node' st tr).extra = extra' st tr := by
  obtain ⟨base, abs⟩ := tr
  unfold ProofBuilder.next
  cases base with
  | global g =>
    cases g with
    | stabilize => simp
    | tick =>
      by_cases ht : tickOk st
      · simp [ht]
      · simp only [ht, not_false_eq_true, and_true, ite_true]
        exact (hframe st _ (Or.inr ⟨rfl, ht⟩)).symm
    | noop =>
      simp only [Bool.false_eq_true, false_and, ite_false]
      exact (hframe st _ (Or.inl rfl)).symm
  | local_ dest ctx l => simp

theorem identityEdge_ok {M PP PC NN : Type} {S : ProofBuilder.Sig PP PC M}
    [DecidableEq M] (pp0 : PP)
    (paramsok : List (Option PP) → Prop) (vx : ProofBuilder.Vertex S NN)
    (h : IdentityOk vx) :
    ProofBuilder.EdgeOk (identityEdge (M := M) pp0 paramsok vx) := by
  intro pcall crypto addr codec params _
  simp only [identityEdge, identityRef, mapParams_id]
  refine ⟨fun hp => hp, ?_⟩
  obtain ⟨heq, hrefl, hqvc, hframe, hoff⟩ := h crypto codec pcall
  unfold ProofBuilder.TransparentSemiReducedConditions
  refine ⟨Orders.nat_spec, heq, ?_, ?_, ?_, hqvc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro evt ctx qy qy' _
    exact hrefl ctx
  · intro evt qy qy' hq
    exact hq
  · intro evt qy ctx ctx' hc
    exact hc.2
  · intro st
    unfold ProofBuilder.TransparentSemiReducedConditionsStateAt
    rw [semiInterpret_id]
    exact ⟨fun hi => ⟨trivial, hi.2⟩, fun hi => hi.2⟩
  · intro st id evt qy hq
    simp only [semiInterpret_id]
    exact hq.2
  · intro st tr qy hq
    obtain ⟨-, hv, -⟩ := hq
    simp only [semiInterpret_id]
    refine ⟨trivial, ?_⟩
    rw [next_extra _ _ _ hframe]
    obtain ⟨base, abs⟩ := tr
    cases base with
    | global g => rfl
    | local_ dest ctx l =>
      cases qy with
      | some q => rfl
      | none =>
        have hnl := hv.1
        simp only [Option.isSome_none, Bool.false_eq_true, iff_false] at hnl
        exact (hoff st abs dest ctx l hnl).1
  · intro st tr qy id hh
    obtain ⟨-, hv, hid, hsome, -⟩ := hh
    simp only [semiInterpret_id]
    obtain ⟨base, abs⟩ := tr
    cases base with
    | global g => trivial
    | local_ dest ctx l =>
      cases qy with
      | some q => rfl
      | none =>
        have hnl := hv.1
        simp only [Option.isSome_none, Bool.false_eq_true, iff_false] at hnl
        exact (hoff st abs dest ctx l hnl).2.1 id _ ⟨hid, hsome⟩
  · intro atask st tr qy hq
    obtain ⟨-, hv, -⟩ := hq
    simp only [semiInterpret_id]
    by_cases hf : vx.Fair crypto codec pcall atask st tr
    · left
      exact hf
    · right; right
      refine ⟨?_, trivial, trivial⟩
      simp only [ProofBuilder.Fair]
      obtain ⟨base, abs⟩ := tr
      cases base with
      | global g => exact hf
      | local_ dest ctx l =>
        cases qy with
        | some q => exact hf
        | none =>
          have hnl := hv.1
          simp only [Option.isSome_none, Bool.false_eq_true, iff_false] at hnl
          exact fun h0 => hf (((hoff st abs dest ctx l hnl).2.2 atask).1 h0)
  ·
    intro st tr qy _
    trivial

theorem build_identityEdge {PP N M PC NN O : Type}
    {S : ProofBuilder.Sig PP PC M}
    [DecidableEq M] (t : ProofBuilder.Tree N NN O S)
    (h1 : ProofBuilderImplementation.Ok t) (h2 : IdentityOk t.spec.vx)
    (h3 : t.ContextStep = none) :
    ProofBuilderImplementation.Ok (ProofBuilderImplementation.treeAddEdge t
          (identityEdge t.prog.pp0 t.spec.ParamsOk t.spec.vx)) :=
  ProofBuilderImplementation.build_edge t _ h1
    (identityEdge_ok _ _ _ h2) rfl rfl h3

end ProofBuilderIdentity
