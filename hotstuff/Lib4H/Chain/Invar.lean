import Lib4H.Chain.Guards

open ProtocolDefinitions (View)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractChain

variable {Private Nonce : Type}

def ChainInv (ex : ExtraState Private) : Prop :=
  ChainWellFormed ex.certified ∧
  CommitsExtended ex.certified ex.committed ∧
  MajoritiesCertified ex.certified ex.precommitted ex.committed

theorem Extends.setAt {c : View → Option Block} {w : View} {b : Block}
    (hw : c w = none) {u : View} {x : Block} {v : View}
    (h : Extends c u x v) : Extends (AbstractChain.setAt c w b) u x v := by
  induction h with
  | refl u x => exact Extends.refl u x
  | parent u x p pb v hp hc _ ih =>
    have hpw : p ≠ w := by
      intro e; subst e; rw [hw] at hc; cases hc
    refine Extends.parent u x p pb v hp ?_ ih
    simp [AbstractChain.setAt, hpw, hc]

theorem ParentOk.setAt {c : View → Option Block} {w : View} {b : Block}
    (hw : c w = none) {u : View} {x : Block} (h : ParentOk c u x) :
    ParentOk (AbstractChain.setAt c w b) u x := by
  unfold ParentOk at h ⊢
  cases hx : x.parentView with
  | none => rw [hx] at h; exact h
  | some p =>
    rw [hx] at h
    obtain ⟨hlt, pb, hc, hh⟩ := h
    have hpw : p ≠ w := by
      intro e; subst e; rw [hw] at hc; cases hc
    exact ⟨hlt, pb, by simp [AbstractChain.setAt, hpw, hc], hh⟩

theorem commitChain_of_commitsExtended {c : View → Option Block}
    {committed : View → Bool} (h : CommitsExtended c committed) :
    CommitChain c committed :=
  fun v u b hv _ hle hc => h v u b hv hle hc

structure StepShape (ex ex' : ExtraState Private) : Prop where
  certified : ex'.certified = ex.certified ∨
    ((∀ u b, ex.certified u = some b → ex'.certified u = some b) ∧
      CertifyOk ex'.certified ex.committed)
  committed : ∀ u, ex'.committed u = true →
    ex.committed u = true ∨ CommitOk ex'.certified u
  precommitted : ∀ u, ex'.precommitted u = true →
    ex.precommitted u = true ∨ (ex'.certified u).isSome = true

theorem chainInv_step {ex ex' : ExtraState Private} (hi : ChainInv ex)
    (hs : StepShape ex ex') : ChainInv ex' := by
  obtain ⟨hwf, hce, hmc⟩ := hi
  have hkeep : ∀ u, (ex.certified u).isSome = true →
      (ex'.certified u).isSome = true := by
    intro u hu
    rcases hs.certified with e | ⟨hst, _⟩
    · rw [e]; exact hu
    · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hu
      rw [hst u b hb]; rfl
  refine ⟨?_, ?_, ?_⟩
  ·
    rcases hs.certified with e | ⟨_, hwf', _⟩
    · rw [e]; exact hwf
    · exact hwf'
  ·
    intro v u x hv hle hx
    rcases hs.committed v hv with hold | hnew
    · rcases hs.certified with e | ⟨_, _, hext⟩
      · rw [e] at hx ⊢; exact hce v u x hold hle hx
      · exact hext v u x hold hle hx
    · exact hnew.2 u x hle hx
  ·
    intro u hu
    rcases hu with hp | hc
    · rcases hs.precommitted u hp with hold | hnew
      · exact hkeep u (hmc u (Or.inl hold))
      · exact hnew
    · rcases hs.committed u hc with hold | hnew
      · exact hkeep u (hmc u (Or.inr hold))
      · exact hnew.1

theorem chainInv_init {Message : Type} [MsgKey Message]
    {pcall : Codec.Bytes Message → PrivateCall Private} {st : State Private}
    (h : Init pcall st) :
    ChainInv st.extra := by
  obtain ⟨_, _, _, hc, hp0, hcm, _⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro w b hb
    have := hc w; rw [hb] at this; cases this
  · intro v _ _ hv
    rw [hcm v] at hv; cases hv
  · intro w hw
    rcases hw with hp | hcmt
    · rw [hp0 w] at hp; cases hp
    · rw [hcm w] at hcmt; cases hcmt

theorem nextExtra_shape (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) :
    StepShape st.extra (nextExtra pcall crypto st tr) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [nextExtra]
    split
    · rename_i hg
      refine Or.inr ⟨fun u b hb => ?_, hg.2.1⟩
      simp [addCerts, hb]
    · exact Or.inl rfl
  · intro u hu
    simp only [nextExtra, Bool.or_eq_true, decide_eq_true_eq] at hu
    rcases hu with h | ⟨_, _, hok, -⟩
    · exact Or.inl h
    · exact Or.inr hok
  · intro u hu
    simp only [nextExtra, Bool.or_eq_true, decide_eq_true_eq] at hu
    rcases hu with h | ⟨_, _, hok, -⟩
    · exact Or.inl h
    · exact Or.inr hok

theorem nextExtra_certified_cases (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) (u : View) (b : Block)
    (h : (nextExtra pcall crypto st tr).certified u = some b) :
    st.extra.certified u = some b ∨
      (st.extra.certified u = none ∧
        ∃ d ctx l, tr.base = .local_ d ctx l ∧
          ∀ rq, b.request = some rq →
            (ctx.toReads.checkRequest rq ()).isSome = true) := by
  simp only [nextExtra] at h
  split at h
  · rename_i hg
    cases hc : st.extra.certified u with
    | some b' =>
      left; simp [addCerts, hc] at h; rw [h]
    | none =>
      right
      simp only [addCerts, hc, Option.none_or] at h
      refine ⟨rfl, ?_⟩
      have hr := hg.1
      unfold CertifyRequestsOk at hr
      split at hr
      · rename_i d ctx l hb
        exact ⟨d, ctx, l, hb, fun rq hrq => hr u b rq hc h hrq⟩
      · exact hr.elim
  · exact Or.inl h

theorem nextExtra_certified_keep (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) (u : View) (b : Block)
    (h : st.extra.certified u = some b) :
    (nextExtra pcall crypto st tr).certified u = some b := by
  rcases (nextExtra_shape pcall crypto st tr).certified with e | ⟨hst, _⟩
  · rw [e]; exact h
  · exact hst u b h

theorem nextExtra_certified_voted (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) (u : View) (b : Block)
    (hn : st.extra.certified u = none)
    (h : (nextExtra pcall crypto st tr).certified u = some b) :
    ∃ id node pay, HonestNode st.nodes id node ∧
      ((nextNode pcall crypto st tr id node).views u).voted = true ∧
      ((nextNode pcall crypto st tr id node).views u).vote = some pay ∧
      proposalBlock pay = some b := by
  simp only [nextExtra] at h
  split at h
  · rename_i hg
    exact hg.2.2 u b hn h
  · rw [hn] at h; cases h

theorem chainInv_nextBase (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) (hi : ChainInv st.extra) :
    ChainInv (nextBase pcall crypto st tr) := by
  rw [nextBase_honest]
  split
  · exact hi
  · split
    · exact chainInv_step hi (nextExtra_shape pcall crypto st tr)
    · exact hi

theorem commitsExtended_of_witness (c : View → Option Block)
    (committed : View → Bool)
    (hw : ∀ v u b, committed v = true → v < u → c u = some b →
      ∃ h pb, b.parentView = some h ∧ v ≤ h ∧ h < u ∧ c h = some pb) :
    CommitsExtended c committed := by
  intro v u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro b hv hle hb
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · obtain ⟨h, pb, hp, hvh, hhu, hc⟩ := hw v u b hv hlt hb
      exact Extends.parent u b h pb v hp hc (ih h hhu pb hv hvh hc)
    · subst heq; exact Extends.refl v b

end AbstractChain
