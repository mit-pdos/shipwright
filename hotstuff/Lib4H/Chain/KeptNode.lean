import Lib4H.Chain.RefNodeLinks
import Lib4H.Chain.Bridge
import Lib4H.Chain.RefAssemble

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace KeptNode

variable {M P Nonce : Type}

open RefStep RefNodeJoin RefNodeLinks

theorem nextNode_congr {Pr : Type} (pc : AbstractChain.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (cst : AbstractChain.State Pr)
    (b : EnumeratedNetwork.Transition ChainAPI.Context Nonce)
    (a1 a2 : AbstractChain.ExtraTransition Pr)
    (hac : a1.accept = a2.accept) (hen : a1.enter = a2.enter)
    (hvo : a1.voted = a2.voted) (hpr : a1.prepared = a2.prepared)
    (hlo : a1.locked = a2.locked) (hle : a1.leave = a2.leave)
    (hch : a1.changed = a2.changed) (id : NodeID) (nd : AbstractChain.Node) :
    AbstractChain.nextNode pc crypto cst { base := b, abs := a1 } id nd =
      AbstractChain.nextNode pc crypto cst { base := b, abs := a2 } id nd := by
  have hown : ∀ priv vn w,
      AbstractChain.ownProposal pc crypto priv vn { base := b, abs := a1 } w =
      AbstractChain.ownProposal pc crypto priv vn { base := b, abs := a2 } w :=
    fun _ _ _ => rfl
  unfold AbstractChain.nextNode AbstractChain.nextNodeLocal AbstractChain.nextViewNode
  simp only [hown, hac, hen, hvo, hpr, hlo, hle, hch]

theorem nextNode_interp_congr (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (cst : AbstractChain.State (Private P))
    (st st1 st2 : State P) (tr : ParentTr P Nonce) {d : NodeID} {ctx : ChainAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce} (hb : tr.base = .local_ d ctx l)
    (hv : destViews st1.nodes d = destViews st2.nodes d) (id : NodeID)
    (nd : AbstractChain.Node) :
    AbstractChain.nextNode (interpretPrivateCall pcall0 codec) crypto cst
        { base := tr.base, abs := interpretTransition pcall0 crypto codec st st1 tr } id nd =
      AbstractChain.nextNode (interpretPrivateCall pcall0 codec) crypto cst
        { base := tr.base, abs := interpretTransition pcall0 crypto codec st st2 tr } id nd := by
  apply nextNode_congr <;> simp only [interpretTransition, hb, hv]

theorem destViews_next (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P) (tr : ParentTr P Nonce)
    (qy : Option Query) {d : NodeID} {ctx : ChainAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce} (hb : tr.base = .local_ d ctx l) :
    destViews (nextState pcall0 crypto codec st tr qy).nodes d =
      destViews (postState pcall0 crypto codec st (rTr crypto codec tr qy) d).nodes d := by
  rw [Bridge.nextState_nodes_local pcall0 crypto codec st qy hb]
  unfold destViews postState
  by_cases hd : d < st.nodes.length
  · rw [List.getElem?_eq_getElem (by rw [joinNodes_length]; exact hd),
      joinNodes_getElem pcall0 crypto codec st _ d hd]
    simp only [List.getElem?_map, List.getElem?_eq_getElem hd, Option.map_some]
  · rw [List.getElem?_eq_none (by rw [joinNodes_length]; exact Nat.le_of_not_lt hd)]
    simp only [List.getElem?_map, List.getElem?_eq_none (Nat.le_of_not_lt hd), Option.map_none]

theorem ast_eq (pcall0 : PrePrivateCall M P) (params : List (Option ChainAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M)) (st : State P) :
    ProofBuilder.semiInterpretStateExtra codec (refinement pcall0 params crypto).refst
      (refinement pcall0 params crypto).refn st = ast st := by
  simp only [ProofBuilder.semiInterpretStateExtra, ast, refinement]
  congr 1
  unfold ProofBuilder.semiInterpretNodes
  apply List.ext_getElem <;> simp [Dafny.Seq.gen]
  intro i _
  cases st.nodes[i] <;> rfl

theorem nodeCorr (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hinv' : ChainEdgeInvar pcall0 codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((cVx M P Nonce).Qyp crypto codec pcall0) st tr.base qy)
    {d : NodeID} {ctx : ChainAPI.Context} {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : tr.base = .local_ d ctx l) (id : NodeID) (n : Node)
    (hn : HonestNode st.nodes id n) :
    interpretNode (RefStep.joinNode pcall0 crypto codec st (rTr crypto codec tr qy) id n) =
      AbstractChain.nextNode (interpretPrivateCall pcall0 codec) crypto (ast st)
        { base := tr.base,
          abs := interpretTransition pcall0 crypto codec st
            (nextState pcall0 crypto codec st tr qy) tr } id (interpretNode n) := by
  have hlive : ∀ w, (st.extra w).isSome = true := fun w => (hinv'.2.2.2.1 w).1
  have hid : id < st.nodes.length := (List.getElem?_eq_some_iff.mp hn).1
  have hsome : (st.nodes[id]!).isSome = true := by
    rw [getElem!_pos st.nodes id hid, (List.getElem?_eq_some_iff.mp hn).2]; rfl
  by_cases hd : id = d
  · subst hd
    have hqv' := hqv
    rw [hb] at hqv'
    obtain ⟨hiff, hok⟩ := hqv'
    obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp (hiff.mp ⟨hid, hsome⟩)
    have hq : ChildQueryValid pcall0 crypto codec st id
        (EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l)) q := hok q rfl
    have hns := nodeStepOk_of_invar pcall0 crypto codec st (rTr crypto codec tr (some q)) tr
      id n hn q ctx _ l (Bridge.rTr_base_local crypto codec q hb) hb (by rw [hb]) hinv' hq
    unfold NodeStepOk at hns
    refine hns.trans ?_
    exact nextNode_interp_congr pcall0 crypto codec (ast st) st _ _ tr hb
      (destViews_next pcall0 crypto codec st tr (some q) hb).symm id _
  · have hd' : ∀ d' c l', (rTr crypto codec tr qy).base = .local_ d' c l' → id ≠ d' := by
      intro d' c l' h'
      cases qy with
      | none => rw [Bridge.rTr_base_local_none crypto codec hb] at h'; cases h'; exact hd
      | some q => rw [Bridge.rTr_base_local crypto codec q hb] at h'; cases h'; exact hd
    rw [joinNode_eq_of_not_dest pcall0 crypto codec st _ id n hlive hd']
    unfold AbstractChain.nextNode
    simp [hb, hd]

theorem transitionNode (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) :
    ProofBuilder.TransparentSemiReducedConditionsTransitionNode
    crypto codec (cVx M P Nonce).ctx0 ChainImplementation.context
    (refinement pcall0 params crypto).Invar
    (refinement pcall0 params crypto).refst
    (refinement pcall0 params crypto).refn
    (refinement pcall0 params crypto).reftr
    ((cVx M P Nonce).extra' crypto codec pcall0)
    ((aVx M P Nonce).extra' crypto codec (interpretPrivateCall pcall0))
    ((cVx M P Nonce).node' crypto codec pcall0)
    ((aVx M P Nonce).node' crypto codec (interpretPrivateCall pcall0))
    (cVx M P Nonce).Tickp
    ((cVx M P Nonce).Qyp crypto codec pcall0)
    (aCond crypto codec pcall0) := by
  unfold ProofBuilder.TransparentSemiReducedConditionsTransitionNode
  intro st tr qy id
  unfold ProofBuilder.TransparentSemiReducedConditionsTransitionNodeAt
  intro h
  simp only
  split
  · intro _; rfl
  · rename_i d ctx l hb
    intro hh
    have ⟨hinv, hqv, hid, hsome, _⟩ := hh
    have hinv' : ChainEdgeInvar pcall0 codec st := hinv
    have hlive : ∀ w, (st.extra w).isSome = true := fun w => (hinv'.2.2.2.1 w).1
    set n := st.nodes[id]!.get hsome with hn0
    have hn : HonestNode st.nodes id n := by
      show st.nodes[id]? = some (some n)
      rw [List.getElem?_eq_getElem hid, hn0, Option.some_get, getElem!_pos st.nodes id hid]
    show interpretNode (RefStep.joinNode pcall0 crypto codec st (rTr crypto codec tr qy) id n) =
      AbstractChain.nextNode (interpretPrivateCall pcall0 codec) crypto _
      { base := tr.base, abs := interpretTransition pcall0 crypto codec st (nextState pcall0 crypto codec st tr qy) tr } id (interpretNode n)
    rw [ast_eq pcall0 params crypto codec st]
    show interpretNode (RefStep.joinNode pcall0 crypto codec st (rTr crypto codec tr qy) id n) =
      AbstractChain.nextNode (interpretPrivateCall pcall0 codec) crypto (ast st)
        { base := tr.base,
          abs := interpretTransition pcall0 crypto codec st
            (nextState pcall0 crypto codec st tr qy) tr } id (interpretNode n)
    by_cases hd : id = d
    · subst hd
      have hqv' := hqv
      rw [hb] at hqv'
      obtain ⟨hiff, hok⟩ := hqv'
      obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp (hiff.mp ⟨hid, hsome⟩)
      have hq : ChildQueryValid pcall0 crypto codec st id
          (EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l)) q := hok q rfl
      have hns := nodeStepOk_of_invar pcall0 crypto codec st (rTr crypto codec tr (some q)) tr
        id n hn q ctx _ l (Bridge.rTr_base_local crypto codec q hb) hb (by rw [hb]) hinv' hq
      unfold NodeStepOk at hns
      refine hns.trans ?_
      exact nextNode_interp_congr pcall0 crypto codec (ast st) st _ _ tr hb
        (destViews_next pcall0 crypto codec st tr (some q) hb).symm id _
    · have hd' : ∀ d' c l', (rTr crypto codec tr qy).base = .local_ d' c l' → id ≠ d' := by
        intro d' c l' h'
        cases qy with
        | none => rw [Bridge.rTr_base_local_none crypto codec hb] at h'; cases h'; exact hd
        | some q => rw [Bridge.rTr_base_local crypto codec q hb] at h'; cases h'; exact hd
      rw [joinNode_eq_of_not_dest pcall0 crypto codec st _ id n hlive hd']
      unfold AbstractChain.nextNode
      simp [hb, hd]

end KeptNode

end ChainRestriction
