import Lib4H.Chained.Rules

open ProtocolDefinitions (View)
open Classical

namespace ChainedHotStuff

open AbstractChain (Block ParentOk Extends ChainWellFormed CommitsExtended
  CommitChain)

variable {N : Type} {honest : N → Prop} {Quorum : (N → Prop) → Prop}

structure Inv (honest : N → Prop) (Quorum : (N → Prop) → Prop) (s : State N) :
    Prop where
  wf : ChainWellFormed s.certified
  quorum : ∀ v c, s.certified v = some c → CertQuorum honest Quorum s v c
  voteParent : ∀ n w bw, honest n → (s.node n).voted w = some bw →
    ParentOk s.certified w bw
  lock : ∀ n w bw g, honest n → (s.node n).voted w = some bw →
    gpView s.certified bw = some g →
    ∃ l, (s.node n).lockView = some l ∧ g ≤ l
  order : ∀ n w bw v bv g, honest n → (s.node n).voted w = some bw →
    (s.node n).voted v = some bv → w < v → gpView s.certified bw = some g →
    ∃ pv, bv.parentView = some pv ∧ g ≤ pv

theorem maxO_left {x : Option View} {l : View} (h : x = some l) (y : Option View) :
    ∃ l', maxO x y = some l' ∧ l ≤ l' := by
  subst h; cases y with
  | none => exact ⟨l, rfl, Nat.le_refl _⟩
  | some b => exact ⟨max l b, rfl, Nat.le_max_left _ _⟩

theorem maxO_right (x : Option View) {g : View} :
    ∃ l', maxO x (some g) = some l' ∧ g ≤ l' := by
  cases x with
  | none => exact ⟨g, rfl, Nat.le_refl _⟩
  | some a => exact ⟨max a g, rfl, Nat.le_max_right _ _⟩

theorem gpView_setAt {c : View → Option Block} {v : View} {x : Block}
    (hv : c v = none) {w : View} {b : Block} (hp : ParentOk c w b) :
    gpView (AbstractChain.setAt c v x) b = gpView c b := by
  unfold ParentOk at hp
  unfold gpView
  cases hb : b.parentView with
  | none => rfl
  | some p =>
    rw [hb] at hp
    obtain ⟨_, pb, hc, _⟩ := hp
    have hpv : p ≠ v := by
      intro e; subst e; rw [hv] at hc; cases hc
    simp [AbstractChain.setAt, hpv]

theorem inv_init : Inv honest Quorum (init N) where
  wf := fun _ _ h => by cases h
  quorum := fun _ _ h => by cases h
  voteParent := fun _ _ _ _ h => by cases h
  lock := fun _ _ _ _ _ h => by cases h
  order := fun _ _ _ _ _ _ _ h => by cases h

theorem voted_upd (s : State N) (n m : N) (v w : View) (b : Block) :
    (if m = n then (s.node n).vote s.certified v b else s.node m).voted w =
      if m = n ∧ w = v then some b else (s.node m).voted w := by
  by_cases e : m = n
  · subst e; by_cases ew : w = v <;> simp [NodeState.vote, ew]
  · simp [e]

theorem lock_upd (s : State N) (n m : N) (v : View) (b : Block) :
    (if m = n then (s.node n).vote s.certified v b else s.node m).lockView =
      if m = n then maxO (s.node n).lockView (gpView s.certified b)
      else (s.node m).lockView := by
  by_cases e : m = n <;> simp [e, NodeState.vote]

theorem inv_step (hq : QuorumIntersect honest Quorum) {s s' : State N}
    (hi : Inv honest Quorum s) (hs : Step honest Quorum s s') :
    Inv honest Quorum s' := by
  cases hs with
  | vote n v b hok =>
    obtain ⟨_, hfree, hpar, hsafe⟩ := hok
    have hlt : ∀ w bw, (s.node n).voted w = some bw → w < v := by
      intro w bw h
      refine Nat.lt_of_not_le fun hle => ?_
      rw [hfree w hle] at h; cases h
    refine ⟨hi.wf, ?_, ?_, ?_, ?_⟩
    · intro w c hc
      obtain ⟨Q, hQ, hall⟩ := hi.quorum w c hc
      refine ⟨Q, hQ, fun m hm hh => ?_⟩
      have ho := hall m hm hh
      dsimp only
      rw [voted_upd]
      by_cases e : m = n
      · subst e
        have : w ≠ v := Nat.ne_of_lt (hlt w c ho)
        simp [this, ho]
      · simp [e, ho]
    · intro m w bw hh hw
      dsimp only at hw ⊢
      rw [voted_upd] at hw
      by_cases e : m = n ∧ w = v
      · rw [if_pos e] at hw; obtain ⟨rfl, rfl⟩ := e; cases hw; exact hpar
      · rw [if_neg e] at hw; exact hi.voteParent m w bw hh hw
    · intro m w bw g hh hw hg
      dsimp only at hw hg ⊢
      rw [voted_upd] at hw
      rw [lock_upd]
      by_cases e : m = n
      · subst e
        rw [if_pos rfl]
        by_cases ew : w = v
        · subst ew; rw [if_pos ⟨rfl, rfl⟩] at hw; cases hw; rw [hg]; exact maxO_right _
        · rw [if_neg (fun h => ew h.2)] at hw
          obtain ⟨l, hl, hgl⟩ := hi.lock m w bw g hh hw hg
          obtain ⟨l', h', hll⟩ := maxO_left hl (gpView s.certified b)
          exact ⟨l', h', Nat.le_trans hgl hll⟩
      · rw [if_neg (fun h => e h.1)] at hw; rw [if_neg e]
        exact hi.lock m w bw g hh hw hg
    · intro m w bw u bu g hh hw hu hwu hg
      dsimp only at hw hu hg
      rw [voted_upd] at hw hu
      by_cases e : m = n
      · subst e
        by_cases eu : u = v
        · subst eu
          rw [if_pos ⟨rfl, rfl⟩] at hu; cases hu
          rw [if_neg (fun h => Nat.ne_of_lt hwu h.2)] at hw
          obtain ⟨l, hl, hgl⟩ := hi.lock m w bw g hh hw hg
          rw [hl] at hsafe
          obtain ⟨pv, hpv, hlp⟩ := hsafe
          exact ⟨pv, hpv, Nat.le_trans hgl hlp⟩
        · rw [if_neg (fun h => eu h.2)] at hu
          by_cases ew : w = v
          · subst ew; exact absurd (hlt u bu hu) (Nat.not_lt_of_le (Nat.le_of_lt hwu))
          · rw [if_neg (fun h => ew h.2)] at hw
            exact hi.order m w bw u bu g hh hw hu hwu hg
      · rw [if_neg (fun h => e h.1)] at hw hu
        exact hi.order m w bw u bu g hh hw hu hwu hg
  | certify v c hv hcq =>
    obtain ⟨Q, hQ, hall⟩ := hcq
    have hnew : ParentOk s.certified v c := by
      obtain ⟨m, hm, hmQ, _⟩ := hq Q Q hQ hQ
      exact hi.voteParent m v c hm (hall m hmQ hm)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro w b hb
      show ParentOk (AbstractChain.setAt s.certified v c) w b
      by_cases e : w = v
      · subst e; simp [AbstractChain.setAt] at hb; subst hb
        exact AbstractChain.ParentOk.setAt hv hnew
      · simp [AbstractChain.setAt, e] at hb
        exact AbstractChain.ParentOk.setAt hv (hi.wf w b hb)
    · intro w b hb
      by_cases e : w = v
      · subst e; simp [AbstractChain.setAt] at hb; subst hb
        exact ⟨Q, hQ, hall⟩
      · simp [AbstractChain.setAt, e] at hb
        exact hi.quorum w b hb
    · intro m w bw hh hw
      exact AbstractChain.ParentOk.setAt hv (hi.voteParent m w bw hh hw)
    · intro m w bw g hh hw hg
      show ∃ l, (s.node m).lockView = some l ∧ g ≤ l
      rw [gpView_setAt hv (hi.voteParent m w bw hh hw)] at hg
      exact hi.lock m w bw g hh hw hg
    · intro m w bw u bu g hh hw hu hwu hg
      rw [gpView_setAt hv (hi.voteParent m w bw hh hw)] at hg
      exact hi.order m w bw u bu g hh hw hu hwu hg

theorem inv_reach (hq : QuorumIntersect honest Quorum) {s : State N}
    (h : Reach honest Quorum s) : Inv honest Quorum s := by
  induction h with
  | init => exact inv_init
  | step s s' _ hs ih => exact inv_step hq ih hs

theorem chained_witness (hq : QuorumIntersect honest Quorum) {s : State N}
    (hi : Inv honest Quorum s) :
    ∀ u v b, committedB s.certified u = true → u < v → s.certified v = some b →
      ∃ h pb, b.parentView = some h ∧ u ≤ h ∧ h < v ∧ s.certified h = some pb := by
  intro u v c hcu huv hc
  have h3 : ThreeChain s.certified u := of_decide_eq_true hcu
  obtain ⟨⟨hu, b1, h1, hp1⟩, b2, h2, hp2⟩ := h3
  obtain ⟨b0, h0⟩ := Option.isSome_iff_exists.mp hu
  by_cases e1 : v = u + 1
  · subst e1; rw [h1] at hc; cases hc
    exact ⟨u, b0, hp1, Nat.le_refl _, Nat.lt_succ_self _, h0⟩
  by_cases e2 : v = u + 2
  · subst e2; rw [h2] at hc; cases hc
    exact ⟨u + 1, b1, hp2, Nat.le_succ _, Nat.lt_succ_self _, h1⟩
  have hv3 : u + 2 < v :=
    Nat.lt_of_le_of_ne (Nat.lt_of_le_of_ne huv (Ne.symm e1)) (Ne.symm e2)
  obtain ⟨Q, hQ, hall⟩ := hi.quorum v c hc
  obtain ⟨Q2, hQ2, hall2⟩ := hi.quorum (u + 2) b2 h2
  obtain ⟨m, hm, hm2, hmQ⟩ := hq Q2 Q hQ2 hQ
  have hgp : gpView s.certified b2 = some u := by simp [gpView, hp2, h1, hp1]
  obtain ⟨pv, hpv, hupv⟩ :=
    hi.order m (u + 2) b2 v c u hm (hall2 m hm2 hm) (hall m hmQ hm) hv3 hgp
  have hpo := hi.voteParent m v c hm (hall m hmQ hm)
  unfold ParentOk at hpo
  rw [hpv] at hpo
  obtain ⟨hlt, pb, hcp, _⟩ := hpo
  exact ⟨pv, pb, hpv, hupv, hlt, hcp⟩

theorem commitsExtended_chained (hq : QuorumIntersect honest Quorum)
    {s : State N} (h : Reach honest Quorum s) :
    CommitsExtended s.certified (committedB s.certified) :=
  AbstractChain.commitsExtended_of_witness _ _ (chained_witness hq (inv_reach hq h))

theorem commitChain_chained (hq : QuorumIntersect honest Quorum)
    {s : State N} (h : Reach honest Quorum s) :
    CommitChain s.certified (committedB s.certified) :=
  AbstractChain.commitChain_of_commitsExtended (commitsExtended_chained hq h)

theorem chainWellFormed_chained (hq : QuorumIntersect honest Quorum)
    {s : State N} (h : Reach honest Quorum s) : ChainWellFormed s.certified :=
  (inv_reach hq h).wf

end ChainedHotStuff
