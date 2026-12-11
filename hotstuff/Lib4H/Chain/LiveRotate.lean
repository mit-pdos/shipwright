import Lib4H.Chain.LiveLink
import Lib4H.Chain.LiveInvar
import Lib4H.Chain.RefProof

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace LiveRotate

variable {M P Nonce : Type}

abbrev TaskGoal (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (atask : AbstractChain.Task) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) : Prop :=
  ProofBuilder.TransparentSemiReducedConditionsTransitionTaskAt crypto
    codec (cVx M P Nonce).ctx0 ChainImplementation.context
    (refinement pcall0 params crypto).Invar
    (refinement pcall0 params crypto).Less
    (refinement pcall0 params crypto).refst
    (refinement pcall0 params crypto).refn
    (refinement pcall0 params crypto).reftr
    measureOld
    ((cVx M P Nonce).extra' crypto codec pcall0)
    ((cVx M P Nonce).node' crypto codec pcall0)
    (cVx M P Nonce).Tickp
    ((cVx M P Nonce).Qyp crypto codec pcall0)
    ((cVx M P Nonce).Fair crypto codec pcall0)
    (fun atask st tr => fairOldA (interpretPrivateCall pcall0 codec) crypto atask st tr)
    (aCond crypto codec pcall0) atask st tr qy

def Pre (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) : Prop :=
  (refinement pcall0 params crypto).Invar crypto codec st ∧
  ProofBuilder.QueryValidity crypto codec ((cVx M P Nonce).Qyp crypto codec pcall0)
    st tr.base qy ∧
  aCond crypto codec pcall0
    (ProofBuilder.semiInterpretStateExtra codec (refinement pcall0 params crypto).refst
      (refinement pcall0 params crypto).refn st)
    { base := tr.base, abs := (refinement pcall0 params crypto).reftr crypto codec st tr qy }

def Fair2 (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (atask : AbstractChain.Task) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) : Prop :=
  fairOldA (interpretPrivateCall pcall0 codec) crypto atask
    (ProofBuilder.semiInterpretStateExtra codec (refinement pcall0 params crypto).refst
      (refinement pcall0 params crypto).refn st)
    { base := tr.base, abs := (refinement pcall0 params crypto).reftr crypto codec st tr qy }

def ChildFair (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (t : ProofBuilder.AbstractTask Task) : Prop :=
  ProofBuilder.Fair (cVx M P Nonce).Tickp ((cVx M P Nonce).Fair crypto codec pcall0) t st
    (rTr crypto codec tr qy)

theorem goal_of (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (atask : AbstractChain.Task) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query)
    (h : Pre pcall0 params crypto codec st tr qy →
      ¬ Fair2 pcall0 params crypto codec atask st tr qy →
      let st' := nextState pcall0 crypto codec st tr qy
      Orders.NatNat (measure codec atask st').1 (measure codec atask st).1 ∨
      (¬ ChildFair pcall0 crypto codec st tr qy (measure codec atask st).2 ∧
        (measure codec atask st).1 = (measure codec atask st').1 ∧
        (measure codec atask st).2 = (measure codec atask st').2)) :
    TaskGoal pcall0 params crypto codec atask st tr qy := by
  intro hpre
  by_cases hf : Fair2 pcall0 params crypto codec atask st tr qy
  · exact Or.inl hf
  · exact Or.inr (h hpre hf)

theorem measure_frontier_unbounded (codec : Codec.Bytes (View × M))
    (atask : AbstractChain.Task) (st : State P) (hs : st.stable = true)
    (hy : SyncOk st) (hF : ¬ FrontierBounded st) :
    measure codec atask st = ((0, 0), .stabilizeF) := by
  simp [measure, hs, hy, hF]

theorem measure_tier3 (codec : Codec.Bytes (View × M))
    (atask : AbstractChain.Task) (st : State P) (hs : st.stable = true)
    (hy : SyncOk st) (hF : FrontierBounded st) (hr : ¬ RegionAt st (frontier st))
    (hp : ¬ PendingR st (frontier st)) :
    measure codec atask st =
      ((3, togo st (frontier st) * (st.nodes.length + 1) + lack st (frontier st)),
        .extraF (frontier st, .terminateF (lagger st (frontier st)))) := by
  simp [measure, hs, hy, hF, hr, hp]

theorem measure_cases (codec : Codec.Bytes (View × M))
    (atask : AbstractChain.Task) (st : State P) (hs : st.stable = true)
    (hy : SyncOk st) :
    (measure codec atask st).1.1 < 3 ∨
    (FrontierBounded st ∧ measure codec atask st =
      ((3, togo st (frontier st) * (st.nodes.length + 1) + lack st (frontier st)),
        .extraF (frontier st, .terminateF (lagger st (frontier st))))) := by
  by_cases hF : FrontierBounded st
  · by_cases hr : RegionAt st (frontier st)
    · left; simp [measure, hs, hy, hF, hr]
    · by_cases hp : PendingR st (frontier st)
      · left; simp [measure, hs, hy, hF, hr, hp]
      · right; exact ⟨hF, measure_tier3 codec atask st hs hy hF hr hp⟩
  · left; simp [measure, hs, hy, hF]

theorem measure_lt3 (codec : Codec.Bytes (View × M))
    (atask : AbstractChain.Task) (st : State P) (hs : st.stable = true)
    (hy : SyncOk st) (hF : FrontierBounded st)
    (h : RegionAt st (frontier st) ∨ PendingR st (frontier st)) :
    (measure codec atask st).1.1 < 3 := by
  by_cases hr : RegionAt st (frontier st)
  · simp [measure, hs, hy, hF, hr]
  · have hp : PendingR st (frontier st) := h.resolve_left hr
    simp [measure, hs, hy, hF, hr, hp]

theorem lacks_lt {st : State P} {w : View} {id : NodeID} (h : Lacks st w id) :
    id < st.nodes.length := by
  obtain ⟨node, hn, -, -⟩ := h
  exact (List.getElem?_eq_some_iff.mp hn).1

theorem lack_le (st : State P) (w : View) : lack st w ≤ st.nodes.length := by
  unfold lack
  exact (List.countP_le_length).trans (by simp)

theorem countP_lt_of {α : Type} (p q : α → Bool) :
    ∀ (l : List α), (∀ x ∈ l, p x = true → q x = true) →
      ∀ a ∈ l, q a = true → p a = false → l.countP p < l.countP q := by
  intro l
  induction l with
  | nil => intro _ a ha; simp at ha
  | cons b l ih =>
    intro h a ha hq hp
    have h' : ∀ x ∈ l, p x = true → q x = true :=
      fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hm : l.countP p ≤ l.countP q := List.countP_mono_left h'
    have hb := h b List.mem_cons_self
    simp only [List.countP_cons]
    rcases List.mem_cons.mp ha with rfl | ha'
    · rw [hq, hp]; simp; omega
    · have := ih h' a ha' hq hp
      cases hpb : p b <;> cases hqb : q b <;> simp [hpb, hqb] at hb ⊢ <;> omega

theorem lack_le_of (st st' : State P) (w : View)
    (hn : st'.nodes.length = st.nodes.length)
    (hsub : ∀ id, Lacks st' w id → Lacks st w id) : lack st' w ≤ lack st w := by
  unfold lack; rw [hn]
  exact List.countP_mono_left (fun x _ hx => by simpa using hsub x (by simpa using hx))

theorem lack_lt_of (st st' : State P) (w : View)
    (hn : st'.nodes.length = st.nodes.length)
    (hsub : ∀ id, Lacks st' w id → Lacks st w id) (id : NodeID)
    (h : Lacks st w id) (h' : ¬ Lacks st' w id) : lack st' w < lack st w := by
  unfold lack; rw [hn]
  exact countP_lt_of _ _ _ (fun x _ hx => by simpa using hsub x (by simpa using hx))
    id (List.mem_range.mpr (lacks_lt h)) (by simpa using h) (by simpa using h')

theorem lacks_iff_of_eq (st st' : State P) (w : View)
    (hn : st'.nodes.length = st.nodes.length)
    (hsub : ∀ id, Lacks st' w id → Lacks st w id) (heq : lack st' w = lack st w)
    (id : NodeID) : Lacks st' w id ↔ Lacks st w id := by
  refine ⟨hsub id, fun h => ?_⟩
  by_contra h'
  exact absurd heq (Nat.ne_of_lt (lack_lt_of st st' w hn hsub id h h'))

theorem lagger_congr (st st' : State P) (w : View)
    (h : ∀ id, Lacks st' w id ↔ Lacks st w id) : lagger st' w = lagger st w := by
  unfold lagger
  by_cases hx : ∃ id, Lacks st w id
  · have hx' : ∃ id, Lacks st' w id := let ⟨i, hi⟩ := hx; ⟨i, (h i).mpr hi⟩
    rw [dif_pos hx, dif_pos hx']
    exact Nat.le_antisymm (Nat.find_min' hx' ((h _).mpr (Nat.find_spec hx)))
      (Nat.find_min' hx ((h _).mp (Nat.find_spec hx')))
  · have hx' : ¬ ∃ id, Lacks st' w id := fun ⟨i, hi⟩ => hx ⟨i, (h i).mp hi⟩
    rw [dif_neg hx, dif_neg hx']

theorem lagger_spec (st : State P) (w : View) (h : ∃ id, Lacks st w id) :
    Lacks st w (lagger st w) := by
  unfold lagger; rw [dif_pos h]; exact Nat.find_spec h

theorem togo_le_bound (st : State P) (W : View) : togo st W ≤ togoBound st := by
  unfold togo
  split
  · next h => exact Nat.le_of_lt (Nat.find_spec h).1
  · exact Nat.le_refl _

theorem togo_pos (st : State P) (W : View) : 1 ≤ togo st W := by
  unfold togo
  split
  · next h => exact (Nat.find_spec h).2.1
  · unfold togoBound; omega

theorem togo_le_of (st : State P) (W : View) (d : Nat) (hd : d < togoBound st)
    (h1 : 1 ≤ d) (hg : Good st (W + d)) (hp : d = 1 → Primed st W) :
    togo st W ≤ d := by
  have h : ∃ d, d < togoBound st ∧ 1 ≤ d ∧ Good st (W + d) ∧ (d = 1 → Primed st W) :=
    ⟨d, hd, h1, hg, hp⟩
  unfold togo; rw [dif_pos h]; exact Nat.find_min' h ⟨hd, h1, hg, hp⟩

theorem togo_spec (st : State P) (W : View) (hlt : togo st W < togoBound st) :
    Good st (W + togo st W) ∧ (togo st W = 1 → Primed st W) := by
  unfold togo at hlt ⊢
  split at hlt
  · next h => rw [dif_pos h]; exact ⟨(Nat.find_spec h).2.2.1, (Nat.find_spec h).2.2.2⟩
  · exact absurd hlt (Nat.lt_irrefl _)

theorem togo_lt_bound (st : State P) (W : View)
    (h : ∃ d, 2 ≤ d ∧ d < togoBound st ∧ Good st (W + d)) : togo st W < togoBound st := by
  obtain ⟨d, h2, hd, hg⟩ := h
  exact Nat.lt_of_le_of_lt (togo_le_of st W d hd (by omega) hg (by omega)) hd

theorem togo_mono_fixed (st st' : State P) (W : View)
    (hn : st'.nodes.length = st.nodes.length) (hg : ∀ g, Good st' g ↔ Good st g)
    (hp : Primed st W → Primed st' W) : togo st' W ≤ togo st W := by
  have hb : togoBound st' = togoBound st := by unfold togoBound; rw [hn]
  by_cases hlt : togo st W < togoBound st
  · obtain ⟨hgd, hpd⟩ := togo_spec st W hlt
    exact togo_le_of st' W _ (hb ▸ hlt) (togo_pos st W) ((hg _).mpr hgd)
      (fun e => hp (hpd e))
  · have := togo_le_bound st' W
    rw [hb] at this; omega

theorem togo_succ (st st' : State P) (W : View)
    (hn : st'.nodes.length = st.nodes.length) (hg : ∀ g, Good st' g ↔ Good st g)
    (hlt : togo st W < togoBound st) (h2 : 2 ≤ togo st W)
    (hpr : Good st (W + 2) → Primed st' (W + 1)) :
    togo st' (W + 1) ≤ togo st W - 1 := by
  have hb : togoBound st' = togoBound st := by unfold togoBound; rw [hn]
  obtain ⟨hgd, -⟩ := togo_spec st W hlt
  have e1 : W + 1 + (togo st W - 1) = W + togo st W := by
    rw [Nat.add_assoc, Nat.add_sub_cancel' (by omega : 1 ≤ togo st W)]
  refine togo_le_of st' (W + 1) _
    (Nat.lt_of_lt_of_le (by omega : togo st W - 1 < togoBound st) (Nat.le_of_eq hb.symm))
    (by omega) ?_ ?_
  · rw [hg, e1]; exact hgd
  · intro e; apply hpr
    have e2 : togo st W = 2 := by omega
    rw [← e2]; exact hgd

structure RotateFacts (st st' : State P) (cfair : Prop) : Prop where
  stable' : st'.stable = true
  syncOk_kept : SyncOk st'
  nodesLen : st'.nodes.length = st.nodes.length
  good_iff : ∀ g, Good st' g ↔ Good st g
  noGap : AbstractChain.NoGapFrom (st.nodes.map fun o => o.map interpretNode) (frontier st)
  frontier_step : FrontierBounded st' →
    frontier st' = frontier st ∨ frontier st' = frontier st + 1
  lack_mono : ∀ id, Lacks st' (frontier st) id → Lacks st (frontier st) id
  primed_kept : FrontierBounded st' → frontier st' = frontier st →
    Primed st (frontier st) → Primed st' (frontier st)
  fresh_primed : FrontierBounded st' → frontier st' = frontier st + 1 →
    Good st (frontier st + 2) → Primed st' (frontier st + 1)
  arrive_pending : FrontierBounded st' → frontier st' = frontier st + 1 →
    Primed st (frontier st) →
    RegionAt st' (frontier st + 1) ∨ PendingR st' (frontier st + 1)
  fair_delivers : cfair → FrontierBounded st' → frontier st' = frontier st →
    ¬ Lacks st' (frontier st) (lagger st (frontier st))
  togo_bound : ∃ d, 2 ≤ d ∧ d < togoBound st ∧ Good st (frontier st + d)

theorem fair_decreases (st st' : State P) (cfair : Prop) (H : RotateFacts st st' cfair)
    (hF : FrontierBounded st) (hc : cfair) (hF' : FrontierBounded st')
    (e : frontier st' = frontier st) :
    lack st' (frontier st) < lack st (frontier st) := by
  obtain ⟨id, node, hn, -⟩ := frontier_spec st hF
  have hl : ∃ id, Lacks st (frontier st) id :=
    ⟨id, LiveInvar.lacks_frontier st hF H.noGap id node hn⟩
  exact lack_lt_of st st' _ H.nodesLen H.lack_mono _ (lagger_spec st _ hl)
    (H.fair_delivers hc hF' e)

theorem rotate_ok (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (atask : AbstractChain.Task) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hs : st.stable = true) (hy : SyncOk st)
    (hF : FrontierBounded st)
    (hr : ¬ RegionAt st (frontier st)) (hp : ¬ PendingR st (frontier st))
    (hfacts : Pre pcall0 params crypto codec st tr qy →
      ¬ Fair2 pcall0 params crypto codec atask st tr qy →
      RotateFacts st (nextState pcall0 crypto codec st tr qy)
        (ChildFair pcall0 crypto codec st tr qy
          (.extraF (frontier st, .terminateF (lagger st (frontier st)))))) :
    TaskGoal pcall0 params crypto codec atask st tr qy := by
  apply goal_of
  intro hpre hf2
  dsimp only
  have H := hfacts hpre hf2
  rw [measure_tier3 codec atask st hs hy hF hr hp]
  dsimp only
  generalize ChildFair pcall0 crypto codec st tr qy
    (.extraF (frontier st, .terminateF (lagger st (frontier st)))) = cfair at H ⊢
  generalize nextState pcall0 crypto codec st tr qy = st' at H ⊢
  have hs' := H.stable'
  have hy' := H.syncOk_kept
  have hn := H.nodesLen
  have hlt := togo_lt_bound st (frontier st) H.togo_bound
  by_cases hF' : FrontierBounded st'
  · rcases H.frontier_step hF' with e | e
    ·
      rcases measure_cases codec atask st' hs' hy' with h | ⟨-, h⟩
      · left; exact Or.inl h
      · rw [h, e]
        dsimp only
        rw [hn]
        have ht := Nat.mul_le_mul_right (st.nodes.length + 1)
          (togo_mono_fixed st st' (frontier st) hn H.good_iff (H.primed_kept hF' e))
        have hlm := lack_le_of st st' (frontier st) hn H.lack_mono
        generalize togo st' (frontier st) * (st.nodes.length + 1) = a at ht ⊢
        generalize togo st (frontier st) * (st.nodes.length + 1) = b at ht ⊢
        by_cases hc : cfair
        · have hd := fair_decreases st st' cfair H hF hc hF' e
          left; exact Or.inr ⟨rfl, by omega⟩
        · by_cases hlt2 : a + lack st' (frontier st) < b + lack st (frontier st)
          · left; exact Or.inr ⟨rfl, hlt2⟩
          · have heq : lack st' (frontier st) = lack st (frontier st) := by omega
            right
            refine ⟨hc, by rw [heq]; congr 1; omega, ?_⟩
            rw [lagger_congr st st' (frontier st)
              (lacks_iff_of_eq st st' (frontier st) hn H.lack_mono heq)]
    ·
      rcases Nat.lt_or_ge (togo st (frontier st)) 2 with h1 | h2
      · have h1' : togo st (frontier st) = 1 := by
          have := togo_pos st (frontier st); omega
        have hra := H.arrive_pending hF' e ((togo_spec st _ hlt).2 h1')
        rw [← e] at hra
        left; exact Or.inl (measure_lt3 codec atask st' hs' hy' hF' hra)
      · rcases measure_cases codec atask st' hs' hy' with h | ⟨-, h⟩
        · left; exact Or.inl h
        · rw [h, e]
          dsimp only
          rw [hn]
          have ht := Nat.mul_le_mul_right (st.nodes.length + 1)
            (togo_succ st st' (frontier st) hn H.good_iff hlt h2 (H.fresh_primed hF' e))
          have he : (togo st (frontier st) - 1) * (st.nodes.length + 1) +
              (st.nodes.length + 1) = togo st (frontier st) * (st.nodes.length + 1) := by
            rw [← Nat.succ_mul]; congr 1; omega
          have hl' := lack_le st' (frontier st + 1)
          rw [hn] at hl'
          generalize togo st' (frontier st + 1) * (st.nodes.length + 1) = a at ht ⊢
          generalize (togo st (frontier st) - 1) * (st.nodes.length + 1) = c at ht he
          generalize togo st (frontier st) * (st.nodes.length + 1) = b at he ⊢
          left; exact Or.inr ⟨rfl, by omega⟩
  · left
    rw [measure_frontier_unbounded codec atask st' hs' hy' hF']
    exact Or.inl (by simp)

end LiveRotate

end ChainRestriction
