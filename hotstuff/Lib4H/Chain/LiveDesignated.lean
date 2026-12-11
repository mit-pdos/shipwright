import Lib4H.Chain.LiveOpenS
import Lib4H.Chain.LiveOpenT
import Lib4H.Chain.LiveOpenI
import Lib4H.Chain.LiveRelay

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace LiveDesignated

variable {M P Nonce : Type}

theorem honest_next_iff (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (id : NodeID) :
    (∃ n, HonestNode (nextState pcall0 crypto codec st tr qy).nodes id n) ↔
      ∃ n, HonestNode st.nodes id n := by
  constructor
  · rintro ⟨n', hn'⟩; exact LiveStepInvar.honest_pre pcall0 crypto codec st tr qy id n' hn'
  · rintro ⟨n, hn⟩
    rcases (LivePending.nextState_shape pcall0 crypto codec st tr qy).2 with h | h
    · rw [h]; exact ⟨n, hn⟩
    · rw [h]; exact LiveOpenA.joinNodes_honest_post pcall0 crypto codec st _ id n hn

theorem goodP_next (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hlive : LiveViews st) (p : NodeID) (g : View) :
    GoodP (nextState pcall0 crypto codec st tr qy) p g ↔ GoodP st p g := by
  unfold GoodP
  rw [LiveRelay.leaderAt_next pcall0 crypto codec st tr qy hlive g,
    honest_next_iff pcall0 crypto codec st tr qy p]

theorem togoP_le_bound (st : State P) (p : NodeID) (W : View) :
    togoP st p W ≤ togoBoundP st := by
  unfold togoP
  split
  · next h => exact Nat.le_of_lt (Nat.find_spec h).1
  · exact Nat.le_refl _

theorem togoP_pos (st : State P) (p : NodeID) (W : View) : 1 ≤ togoP st p W := by
  unfold togoP
  split
  · next h => exact (Nat.find_spec h).2.1
  · unfold togoBoundP; omega

theorem togoP_le_of (st : State P) (p : NodeID) (W : View) (d : Nat) (hd : d < togoBoundP st)
    (h1 : 1 ≤ d) (hg : GoodP st p (W + d)) : togoP st p W ≤ d := by
  have h : ∃ d, d < togoBoundP st ∧ 1 ≤ d ∧ GoodP st p (W + d) := ⟨d, hd, h1, hg⟩
  unfold togoP; rw [dif_pos h]; exact Nat.find_min' h ⟨hd, h1, hg⟩

theorem togoP_spec (st : State P) (p : NodeID) (W : View)
    (hlt : togoP st p W < togoBoundP st) : GoodP st p (W + togoP st p W) := by
  unfold togoP at hlt ⊢
  split at hlt
  · next h => rw [dif_pos h]; exact (Nat.find_spec h).2.2
  · exact absurd hlt (Nat.lt_irrefl _)

theorem togoP_mono_fixed (st st' : State P) (p : NodeID) (W : View)
    (hn : st'.nodes.length = st.nodes.length) (hg : ∀ g, GoodP st' p g ↔ GoodP st p g) :
    togoP st' p W ≤ togoP st p W := by
  have hb : togoBoundP st' = togoBoundP st := by unfold togoBoundP; rw [hn]
  by_cases hlt : togoP st p W < togoBoundP st
  · exact togoP_le_of st' p W _ (hb ▸ hlt) (togoP_pos st p W) ((hg _).mpr (togoP_spec st p W hlt))
  · have := togoP_le_bound st' p W
    rw [hb] at this; omega

theorem togoP_succ (st st' : State P) (p : NodeID) (W : View)
    (hn : st'.nodes.length = st.nodes.length) (hg : ∀ g, GoodP st' p g ↔ GoodP st p g)
    (hlt : togoP st p W < togoBoundP st) (h2 : 2 ≤ togoP st p W) :
    togoP st' p (W + 1) ≤ togoP st p W - 1 := by
  have hb : togoBoundP st' = togoBoundP st := by unfold togoBoundP; rw [hn]
  have hgd := togoP_spec st p W hlt
  have e1 : W + 1 + (togoP st p W - 1) = W + togoP st p W := by
    rw [Nat.add_assoc, Nat.add_sub_cancel' (by omega : 1 ≤ togoP st p W)]
  refine togoP_le_of st' p (W + 1) _
    (Nat.lt_of_lt_of_le (by omega : togoP st p W - 1 < togoBoundP st) (Nat.le_of_eq hb.symm))
    (by omega) ?_
  rw [hg, e1]; exact hgd

theorem togoP_bound (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (View × M))
    (st : State P) (h : ChainEdgeInvar pcall0 codec st) (p : NodeID)
    (hp : ∃ node, HonestNode st.nodes p node) (W : View) :
    ∃ d, 1 ≤ d ∧ d < togoBoundP st ∧ GoodP st p (W + d) := by
  obtain ⟨np, hnp⟩ := hp
  have hin := LiveOpenT.honest_lt hnp
  have hn : 0 < st.nodes.length := by omega
  generalize hL : (interpretExtra st).params.leader0 = L
  have hlead := fun u => (LiveOpenT.leaderAt_eq pcall0 codec st h u).trans (by rw [hL])
  unfold togoBoundP
  generalize hN : st.nodes.length = n at hin hn hlead ⊢
  have ha := LiveOpenT.leader_pos L n (W + 1) (by omega) hn
  generalize hA : ProtocolDefinitions.leader L n (W + 1) = a at ha
  have hk : ∃ k, k < n ∧ (a + k = p ∨ a + k = p + n) := by
    by_cases hai : a ≤ p
    · exact ⟨p - a, by omega, Or.inl (by omega)⟩
    · exact ⟨p + n - a, by omega, Or.inr (by omega)⟩
  obtain ⟨k, hkn, hk⟩ := hk
  have hmod : (a + k) % n = p := by
    rcases hk with hk | hk
    · rw [hk, Nat.mod_eq_of_lt hin]
    · rw [hk, Nat.add_mod_right, Nat.mod_eq_of_lt hin]
  have h1 : ProtocolDefinitions.leader L n (W + 1 + k) = p := by
    rw [LiveOpenT.leader_add L n (W + 1) k (by omega) hn, hA, hmod]
  refine ⟨k + 1, by omega, by omega, ?_, np, hnp⟩
  rw [← Nat.add_assoc, Nat.add_right_comm W k 1, hlead, h1]

theorem togoP_lt_bound (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (View × M))
    (st : State P) (h : ChainEdgeInvar pcall0 codec st) (p : NodeID)
    (hp : ∃ node, HonestNode st.nodes p node) (W : View) :
    togoP st p W < togoBoundP st := by
  obtain ⟨d, h1, hd, hg⟩ := togoP_bound pcall0 codec st h p hp W
  exact Nat.lt_of_le_of_lt (togoP_le_of st p W d hd h1 hg) hd

theorem primedP_of_invar (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (View × M))
    (st : State P) (h : ChainEdgeInvar pcall0 codec st) (hF : FrontierBounded st)
    (p : NodeID) (hg : GoodP st p (frontier st + 1)) : PrimedP st p (frontier st) := by
  have hBC := LiveOpenS.beyondCleanInvar' pcall0 codec
    (LiveOpenS.unenteredCleanInvar_holds pcall0 codec)
    (LiveOpenS.unenteredVStableInvar_holds pcall0 codec) st h hF
  have hlt : frontier st < frontier st + 1 := Nat.lt_succ_self _
  refine ⟨hg, ?_, LiveOpenI.quiet_beyond_frontier pcall0 codec st h hF _ hlt⟩
  obtain ⟨node, hnode⟩ := hg.2
  exact (hBC _ hlt).2 ⟨p, hg.1, node, hnode⟩

theorem pendingRP_leaderId {st : State P} {p : NodeID} {w : View} (h : PendingRP st p w) :
    leaderId st w = p := by
  unfold leaderId; rw [h.1]; rfl

theorem anchor_spec (st : State P) (h : ∃ id, ∃ node, HonestNode st.nodes id node) :
    ∃ node, HonestNode st.nodes (anchor st) node := by
  unfold anchor; rw [dif_pos h]; exact Nat.find_spec h

theorem anchor_next (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) :
    anchor (nextState pcall0 crypto codec st tr qy) = anchor st := by
  have hH : (fun id => ∃ n, HonestNode (nextState pcall0 crypto codec st tr qy).nodes id n) =
      (fun id => ∃ n, HonestNode st.nodes id n) :=
    funext fun id => propext (honest_next_iff pcall0 crypto codec st tr qy id)
  unfold anchor
  simp only [hH]

end LiveDesignated

end ChainRestriction
