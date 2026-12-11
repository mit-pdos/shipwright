import Lib4H.Chain.LiveRotate
import Lib4H.Chain.LiveDesignated
import Lib4H.Chain.LiveRegion

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace LiveRotateP

variable {M P Nonce : Type}

open LiveRotate LiveDesignated

def StepNFP (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (p : NodeID) (w : View) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) : Prop :=
  Pre pcall0 params crypto codec st tr qy ∧
  LiveRegion.APremiseP (interpretPrivateCall pcall0 codec) crypto p w (istate codec st)
    (LiveRegion.aTr pcall0 crypto codec st tr qy) ∧
  ¬ LiveRegion.AConclusion (interpretPrivateCall pcall0 codec) crypto w (istate codec st)
    (LiveRegion.aTr pcall0 crypto codec st tr qy)

def GoalP (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (p : NodeID) (atask : AbstractChain.Task)
    (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) : Prop :=
  Orders.NatNat (measureP codec p atask (nextState pcall0 crypto codec st tr qy)).1
      (measureP codec p atask st).1 ∨
  (¬ ChildFair pcall0 crypto codec st tr qy (measureP codec p atask st).2 ∧
    (measureP codec p atask st).1 =
      (measureP codec p atask (nextState pcall0 crypto codec st tr qy)).1 ∧
    (measureP codec p atask st).2 =
      (measureP codec p atask (nextState pcall0 crypto codec st tr qy)).2)

theorem measureP_frontier_unbounded (codec : Codec.Bytes (View × M)) (p : NodeID)
    (atask : AbstractChain.Task) (st : State P) (hs : st.stable = true)
    (hy : SyncOk st) (hF : ¬ FrontierBounded st) :
    measureP codec p atask st = ((0, 0), .stabilizeF) := by
  simp [measureP, hs, hy, hF]

theorem measureP_tier3 (codec : Codec.Bytes (View × M)) (p : NodeID)
    (atask : AbstractChain.Task) (st : State P) (hs : st.stable = true)
    (hy : SyncOk st) (hF : FrontierBounded st) (hr : ¬ RegionAt st (frontier st))
    (hp : ¬ PendingRP st p (frontier st)) :
    measureP codec p atask st =
      ((3, togoP st p (frontier st) * (st.nodes.length + 1) + lack st (frontier st)),
        .extraF (frontier st, .terminateF (lagger st (frontier st)))) := by
  simp [measureP, hs, hy, hF, hr, hp]

theorem measureP_cases (codec : Codec.Bytes (View × M)) (p : NodeID)
    (atask : AbstractChain.Task) (st : State P) (hs : st.stable = true)
    (hy : SyncOk st) :
    (measureP codec p atask st).1.1 < 3 ∨
    (FrontierBounded st ∧ measureP codec p atask st =
      ((3, togoP st p (frontier st) * (st.nodes.length + 1) + lack st (frontier st)),
        .extraF (frontier st, .terminateF (lagger st (frontier st))))) := by
  by_cases hF : FrontierBounded st
  · by_cases hr : RegionAt st (frontier st)
    · left; simp [measureP, hs, hy, hF, hr]
    · by_cases hp : PendingRP st p (frontier st)
      · left; simp [measureP, hs, hy, hF, hr, hp]
      · right; exact ⟨hF, measureP_tier3 codec p atask st hs hy hF hr hp⟩
  · left; simp [measureP, hs, hy, hF]

theorem measureP_lt3 (codec : Codec.Bytes (View × M)) (p : NodeID)
    (atask : AbstractChain.Task) (st : State P) (hs : st.stable = true)
    (hy : SyncOk st) (hF : FrontierBounded st)
    (h : RegionAt st (frontier st) ∨ PendingRP st p (frontier st)) :
    (measureP codec p atask st).1.1 < 3 := by
  by_cases hr : RegionAt st (frontier st)
  · simp [measureP, hs, hy, hF, hr]
  · have hp : PendingRP st p (frontier st) := h.resolve_left hr
    simp [measureP, hs, hy, hF, hr, hp]

structure RotateFactsP (st st' : State P) (p : NodeID) (cfair : Prop) : Prop where
  stable' : st'.stable = true
  syncOk_kept : SyncOk st'
  nodesLen : st'.nodes.length = st.nodes.length
  goodP_iff : ∀ g, GoodP st' p g ↔ GoodP st p g
  noGap : AbstractChain.NoGapFrom (st.nodes.map fun o => o.map interpretNode) (frontier st)
  frontier_step : FrontierBounded st' →
    frontier st' = frontier st ∨ frontier st' = frontier st + 1
  lack_mono : ∀ id, Lacks st' (frontier st) id → Lacks st (frontier st) id
  arrive_pending : FrontierBounded st' → frontier st' = frontier st + 1 →
    GoodP st p (frontier st + 1) →
    RegionAt st' (frontier st + 1) ∨ PendingRP st' p (frontier st + 1)
  fair_delivers : cfair → FrontierBounded st' → frontier st' = frontier st →
    ¬ Lacks st' (frontier st) (lagger st (frontier st))
  togo_lt : togoP st p (frontier st) < togoBoundP st

theorem fair_decreasesP (st st' : State P) (p : NodeID) (cfair : Prop)
    (H : RotateFactsP st st' p cfair)
    (hF : FrontierBounded st) (hc : cfair) (hF' : FrontierBounded st')
    (e : frontier st' = frontier st) :
    lack st' (frontier st) < lack st (frontier st) := by
  obtain ⟨id, node, hn, -⟩ := frontier_spec st hF
  have hl : ∃ id, Lacks st (frontier st) id :=
    ⟨id, LiveInvar.lacks_frontier st hF H.noGap id node hn⟩
  exact lack_lt_of st st' _ H.nodesLen H.lack_mono _ (lagger_spec st _ hl)
    (H.fair_delivers hc hF' e)

theorem rotateP_ok (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (p : NodeID) (atask : AbstractChain.Task) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hs : st.stable = true) (hy : SyncOk st)
    (hF : FrontierBounded st)
    (hr : ¬ RegionAt st (frontier st)) (hp : ¬ PendingRP st p (frontier st))
    (H : RotateFactsP st (nextState pcall0 crypto codec st tr qy) p
        (ChildFair pcall0 crypto codec st tr qy
          (.extraF (frontier st, .terminateF (lagger st (frontier st)))))) :
    GoalP pcall0 crypto codec p atask st tr qy := by
  unfold GoalP
  rw [measureP_tier3 codec p atask st hs hy hF hr hp]
  dsimp only
  generalize ChildFair pcall0 crypto codec st tr qy
    (.extraF (frontier st, .terminateF (lagger st (frontier st)))) = cfair at H ⊢
  generalize nextState pcall0 crypto codec st tr qy = st' at H ⊢
  have hs' := H.stable'
  have hy' := H.syncOk_kept
  have hn := H.nodesLen
  have hlt := H.togo_lt
  by_cases hF' : FrontierBounded st'
  · rcases H.frontier_step hF' with e | e
    ·
      rcases measureP_cases codec p atask st' hs' hy' with h | ⟨-, h⟩
      · left; exact Or.inl h
      · rw [h, e]
        dsimp only
        rw [hn]
        have ht := Nat.mul_le_mul_right (st.nodes.length + 1)
          (togoP_mono_fixed st st' p (frontier st) hn H.goodP_iff)
        have hlm := lack_le_of st st' (frontier st) hn H.lack_mono
        generalize togoP st' p (frontier st) * (st.nodes.length + 1) = a at ht ⊢
        generalize togoP st p (frontier st) * (st.nodes.length + 1) = b at ht ⊢
        by_cases hc : cfair
        · have hd := fair_decreasesP st st' p cfair H hF hc hF' e
          left; exact Or.inr ⟨rfl, by omega⟩
        · by_cases hlt2 : a + lack st' (frontier st) < b + lack st (frontier st)
          · left; exact Or.inr ⟨rfl, hlt2⟩
          · have heq : lack st' (frontier st) = lack st (frontier st) := by omega
            right
            refine ⟨hc, by rw [heq]; congr 1; omega, ?_⟩
            rw [lagger_congr st st' (frontier st)
              (lacks_iff_of_eq st st' (frontier st) hn H.lack_mono heq)]
    ·
      rcases Nat.lt_or_ge (togoP st p (frontier st)) 2 with h1 | h2
      · have h1' : togoP st p (frontier st) = 1 := by
          have := togoP_pos st p (frontier st); omega
        have hg := togoP_spec st p _ hlt
        rw [h1'] at hg
        have hra := H.arrive_pending hF' e hg
        rw [← e] at hra
        left; exact Or.inl (measureP_lt3 codec p atask st' hs' hy' hF' hra)
      · rcases measureP_cases codec p atask st' hs' hy' with h | ⟨-, h⟩
        · left; exact Or.inl h
        · rw [h, e]
          dsimp only
          rw [hn]
          have ht := Nat.mul_le_mul_right (st.nodes.length + 1)
            (togoP_succ st st' p (frontier st) hn H.goodP_iff hlt h2)
          have he : (togoP st p (frontier st) - 1) * (st.nodes.length + 1) +
              (st.nodes.length + 1) = togoP st p (frontier st) * (st.nodes.length + 1) := by
            rw [← Nat.succ_mul]; congr 1; omega
          have hl' := lack_le st' (frontier st + 1)
          rw [hn] at hl'
          generalize togoP st' p (frontier st + 1) * (st.nodes.length + 1) = a at ht ⊢
          generalize (togoP st p (frontier st) - 1) * (st.nodes.length + 1) = c at ht he
          generalize togoP st p (frontier st) * (st.nodes.length + 1) = b at he ⊢
          left; exact Or.inr ⟨rfl, by omega⟩
  · left
    rw [measureP_frontier_unbounded codec p atask st' hs' hy' hF']
    exact Or.inl (by simp)

end LiveRotateP

end ChainRestriction
