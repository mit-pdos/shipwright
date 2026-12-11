import Lib4.Log.Node
import Framework.Link.AbstractProof
import Framework.Linkaux.OkFrom

open EnumeratedNetwork (Cryptosystem)
open Classical

namespace LogRestriction

theorem transition_task_condition_at {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option LogAPI.Parameters)) (atask : AbstractLog.Task)
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) :
    let spec := AbstractSlotMultiview.spec (Private := P) (Message := M)
     (Nonce := Nonce)
    let cparams := ProofBuilder.mapParams Function_.identity aparams
    let vx := ProofBuilder.treeOverNatVertex LogImplementation.pp spec
    ProofBuilder.TransparentSemiReducedConditionsTransitionTaskAt
      crypto codec vx.ctx0 LogImplementation.context
        (Invar pcall0) Orders.NatNat
      interpretExtra interpretNode (interpretTransition pcall0 cparams) measure_
      (vx.extra' crypto codec pcall0) (vx.node' crypto codec pcall0) vx.Tickp
        (vx.Qyp crypto codec pcall0)
      (vx.Fair crypto codec pcall0)
        (AbstractLog.Fair (interpretPrivateCall pcall0 codec) crypto codec)
      (AbstractLog.HonestContextStep (interpretPrivateCall pcall0 codec))
      atask st tr qy := by
  intro spec cparams vx _
  exact Or.inl trivial

theorem context_condition_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : AbstractLog.HonestContextStep (interpretPrivateCall pcall0 codec)
      (ProofBuilder.semiInterpretStateExtra codec interpretExtra interpretNode
        st)
      { base := tr.base, abs := interpretTransition pcall0 cparams crypto codec
          st tr qy })
    (key : ProtocolDefinitions.SeqNum) (hk : Dafny.IMap.Mem st.extra key) :
    AbstractSlotMultiview.HonestContextStep
      (pcall0 (JoinProgram.codecAt codec key)) (slotSt st key hk)
      (slotTr pcall0 cparams crypto codec st tr qy key) := by
  have QM := qv_matches_t pcall0 cparams crypto codec st tr qy h2
  rw [AbstractSlotMultiview.honestContextStep_iff]
  split
  next d c l hb =>
    intro hd
    rcases tr with ⟨base, abs⟩
    cases base with
    | global g =>
      have S := (slotTr_shape pcall0 cparams crypto codec st ⟨.global g, abs⟩
        qy key QM).2.1
      simp only at S
      rw [S] at hb
      cases hb
    | local_ dest ctx l0 =>
      have hdk := slotTr_dest pcall0 cparams crypto codec st dest ctx l0 abs qy
        key QM
      rw [hb] at hdk
      simp only at hdk
      subst hdk
      have hl : d < st.nodes.length := by
        simpa [slotSt, ProofBuilder.nodesOverNat] using hd.1
      have hh : HonestDest st ⟨.local_ d ctx l0, abs⟩ := by
        refine ⟨hl, ?_⟩
        have := hd.2
        simp only [slotSt] at this
        rw [nodesOverNat_get st.nodes key d hl] at this
        by_cases hs : st.nodes[d]!.isSome = true
        · exact hs
        · simp only [hs, false_and, ↓reduceIte, Option.isSome_none,
              Bool.false_eq_true] at this
      exact (slot_gate pcall0 cparams crypto codec st _ _ qy key h1 QM rfl rfl
        (honestContextStep_t pcall0 codec st _ _ rfl h3)).2 hh
  · trivial

theorem traversal {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (aparams : List (Option LogAPI.Parameters)) :
    Traverses pcall0 crypto codec aparams :=
  ⟨Orders.natNat_spec, side_query_relation,
    side_queryContextCompatible (P := P) (Nonce := Nonce) pcall0
      crypto codec aparams,
    side_queryEquivalencePreserved (P := P) (Nonce := Nonce) pcall0
      crypto codec aparams,
    side_contextEquivalencePreserved (P := P) (Nonce := Nonce) pcall0
      crypto codec aparams,
    side_queryValidCompatible (P := P) pcall0 crypto codec,
    fun st => state_condition_at pcall0 crypto codec aparams st,
    fun st id evt qy => query_condition_at pcall0 crypto codec
      aparams st id evt qy,
    fun st tr qy => transition_condition_at pcall0 crypto codec
      aparams st tr qy,
    fun st tr qy id => transition_node_condition_at pcall0 crypto codec
      aparams st tr qy id,
    fun atask st tr qy => transition_task_condition_at pcall0 crypto codec
      aparams atask st tr qy,
    fun st tr qy ⟨hinv, hqv, hcs⟩ => context_condition_at pcall0
      (ProofBuilder.mapParams Function_.identity aparams) crypto codec st tr qy
      hinv hqv hcs⟩

theorem proof_ok {M P Nonce : Type} [DecidableEq M] :
    ProofBuilder.EdgeOk (proof (M := M) (P := P) (Nonce := Nonce)) := by
  intro pcall crypto addr codec params _
  exact ⟨param_refinement params, traversal pcall crypto codec params⟩

theorem proof_from {M P Nonce : Type} [DecidableEq M] :
    ProofBuilderImplementation.EdgeFrom ProofBuilder.Params.UI
      (fun dir => ProofBuilder.TreeOverNatParamsOk (ProofBuilder.Params.UI dir)
          LogImplementation.pp) (proof (M := M) (P := P) (Nonce := Nonce)) :=
  ⟨proof_ok, fun _ _ _ => trivial, fun _ _ h => LogImplementation.pp_ui h⟩

end LogRestriction
