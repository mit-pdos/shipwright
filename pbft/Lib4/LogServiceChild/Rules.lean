import Lib4.LogServiceChild.Spec
import Lib4.ReplicatedLogService.CoreView.Defs
import Lib4.ReplicatedLogService.LiveDefs

open Runtime (NodeID Time Event)
open ProtocolDefinitions (SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractLogServiceChild

open ReplicatedLogServiceRestriction

variable {M P1 P2 P4 Nonce : Type}

theorem event_ctx {C C' : Type} (crypto : Cryptosystem Nonce) (dest : NodeID) (c : C) (c' : C')
    (l : EnumeratedNetwork.LocalTransition Nonce) :
    EnumeratedNetwork.transitionEvent crypto (.local_ dest c l) =
      EnumeratedNetwork.transitionEvent crypto (.local_ dest c' l) := by
  cases l <;> rfl

theorem jSt_postI (wf : Runtime.Message → Bool) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (pc : PrePrivateCallJ M P1 P2 P4)
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) :
    jSt (postI wf crypto codec pc st tr) = postJ crypto codec pc st tr := by
  obtain ⟨b, a⟩ := tr
  cases b with
  | global g =>
    cases g with
    | stabilize => rfl
    | noop => rfl
    | tick =>
      simp only [postI, postJ, ProofBuilder.next, tickI, jTr]
      split_ifs <;> rfl
  | local_ d c l => rfl

theorem postI_good (wf : Runtime.Message → Bool) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (pc : PrePrivateCallJ M P1 P2 P4)
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) :
    Required wf st.extra.second.good st.extra.second.goodEpochs (jSt st)
        (postJ crypto codec pc st tr) ⊆ (postI wf crypto codec pc st tr).extra.second.good ∧
      (postI wf crypto codec pc st tr).extra.second.goodEpochs = st.extra.second.goodEpochs := by
  have hframe : postJ crypto codec pc st tr = jSt st →
      Required wf st.extra.second.good st.extra.second.goodEpochs (jSt st)
        (postJ crypto codec pc st tr) ⊆ st.extra.second.good := by
    intro he p hp
    rw [he] at hp
    rcases hp with ⟨h, -⟩ | ⟨-, h, -⟩
    · exact h
    · omega
  have hext : Required wf st.extra.second.good st.extra.second.goodEpochs (jSt st)
      (postJ crypto codec pc st tr) ⊆ (extraI wf crypto codec pc st tr).second.good :=
    fun p hp => Or.inr hp
  obtain ⟨b, a⟩ := tr
  cases b with
  | global g =>
    cases g with
    | stabilize => exact ⟨hext, rfl⟩
    | noop => exact ⟨hframe rfl, rfl⟩
    | tick =>
      by_cases ht : tickI (M := M) (Nonce := Nonce) st
      · have : postI wf crypto codec pc st ⟨.global .tick, a⟩ =
            { st with extra := extraI wf crypto codec pc st ⟨.global .tick, a⟩,
                      time := st.time + 1 } := by
          simp only [postI, ProofBuilder.next, ht, not_true_eq_false, and_false, ↓reduceIte]
        rw [this]; exact ⟨hext, rfl⟩
      · have h1 : postI wf crypto codec pc st ⟨.global .tick, a⟩ = st := by
          simp only [postI, ProofBuilder.next, ht, not_false_eq_true, and_true, ↓reduceIte]
        have h2 : postJ crypto codec pc st ⟨.global .tick, a⟩ = jSt st := by
          rw [← jSt_postI wf, h1]
        rw [h1]; exact ⟨hframe h2, rfl⟩
  | local_ d c l => exact ⟨hext, rfl⟩

noncomputable def nextGoodI (GE : Set Nat) (e : Nat) : Nat :=
  if h : ∃ k, k > e ∧ k ∈ GE then Nat.find h else e + 1

theorem nextGoodI_spec (GE : Set Nat) (e : Nat) (h : ∃ k, k > e ∧ k ∈ GE) :
    nextGoodI GE e > e ∧ nextGoodI GE e ∈ GE ∧
      ∀ k, k > e → k ∈ GE → nextGoodI GE e ≤ k := by
  simp only [nextGoodI, h, ↓reduceDIte]
  exact ⟨(Nat.find_spec h).1, (Nat.find_spec h).2, fun k hk hg => Nat.find_min' h ⟨hk, hg⟩⟩

theorem nextGoodI_skip (GE : Set Nat) (e : Nat) (h : ∀ e, ∃ k, k > e ∧ k ∈ GE)
    (hn : e + 1 ∉ GE) : nextGoodI GE (e + 1) = nextGoodI GE e := by
  obtain ⟨a1, a2, a3⟩ := nextGoodI_spec GE (e + 1) (h _)
  obtain ⟨b1, b2, b3⟩ := nextGoodI_spec GE e (h _)
  have hne : nextGoodI GE e ≠ e + 1 := fun he => hn (he ▸ b2)
  have := a3 _ (by omega) b2
  have := b3 _ (by omega) a2
  omega

noncomputable def xOfI (st : State P1 P2 P4) : Nat :=
  nextGoodI st.extra.second.goodEpochs (epochOf (jSt st)) - epochOf (jSt st)

noncomputable def armU (st : State P1 P2 P4) (p : NodeID × NodeID) :
    Nat × ProofBuilder.AbstractTask Task :=
  if p ∈ st.extra.second.good then (0, .extraF (.goodF p.1 p.2))
  else (xOfI st, .extraF (.badF p.1 p.2))

theorem upper_p2 (wf : Runtime.Message → Bool) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (pc : PrePrivateCallJ M P1 P2 P4)
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (p : NodeID × NodeID)
    (hctx : GoodCtx wf (jSt st) p) (hok : EpochsOk st)
    (hmono : epochOf (jSt (postI wf crypto codec pc st tr)) ≥ epochOf (jSt st))
    (hskip : epochOf (jSt (postI wf crypto codec pc st tr)) ≤ epochOf (jSt st) + 1) :
    let st' := postI wf crypto codec pc st tr
    Decided wf (jSt st') p ∨ Moves (jSt st) (jSt st') p ∨ (armU st' p).1 < (armU st p).1 ∨
      (¬ ProofBuilder.Fair (tickI (M := M) (Nonce := Nonce)) (fairI wf crypto codec pc)
          (armU st p).2 st tr ∧ armU st' p = armU st p) := by
  intro st'
  have hmono' : epochOf (jSt st') ≥ epochOf (jSt st) := hmono
  have hskip' : epochOf (jSt st') ≤ epochOf (jSt st) + 1 := hskip
  obtain ⟨hreq, hGE⟩ := postI_good wf crypto codec pc st tr
  have hJ := jSt_postI wf crypto codec pc st tr
  rw [← hJ] at hreq
  by_cases hD : Decided wf (jSt st') p
  · exact Or.inl hD
  by_cases hM : Moves (jSt st) (jSt st') p
  · exact Or.inr (Or.inl hM)
  right; right
  have hex : ∀ e, ∃ k, k > e ∧ k ∈ st.extra.second.goodEpochs := by
    apply hok
    obtain ⟨-, -, hl, hs, -⟩ := hctx
    refine ⟨p.2, by simpa [jSt] using hl, ?_⟩
    exact hs
  have hxpos : xOfI st > 0 := by
    unfold xOfI; have := (nextGoodI_spec _ (epochOf (jSt st)) (hex _)).1; omega
  by_cases hg : p ∈ st.extra.second.good
  ·
    have hg' : p ∈ st'.extra.second.good := hreq (Or.inl ⟨hg, hctx, hD, hM⟩)
    right
    refine ⟨?_, ?_⟩
    · simp only [armU, hg, ↓reduceIte]
      show ¬ fairI wf crypto codec pc (.goodF p.1 p.2) st tr
      intro hf
      rcases hf hg hctx with h | h
      · exact hD h
      · exact hM h
    · simp only [armU, hg, hg', ↓reduceIte]
  · by_cases hg' : p ∈ st'.extra.second.good
    · left
      simp only [armU, hg, hg', ↓reduceIte]
      exact hxpos
    by_cases hE : epochOf (jSt st') > epochOf (jSt st)
    ·
      have he : epochOf (jSt st') = epochOf (jSt st) + 1 := by omega
      by_cases hgood : epochOf (jSt st') ∈ st.extra.second.goodEpochs
      · exact absurd (hreq (Or.inr ⟨hctx, he, hgood, hD, hM⟩)) hg'
      · left
        simp only [armU, hg, hg', ↓reduceIte]
        unfold xOfI
        rw [hGE, he]
        rw [he] at hgood
        rw [nextGoodI_skip _ _ hex hgood]
        have := (nextGoodI_spec _ (epochOf (jSt st)) (hex _)).1
        omega
    ·
      have he : epochOf (jSt st') = epochOf (jSt st) := by omega
      right
      refine ⟨?_, ?_⟩
      · simp only [armU, hg, ↓reduceIte]
        show ¬ fairI wf crypto codec pc (.badF p.1 p.2) st tr
        intro hf
        rcases hf hg hctx with h | h | h | h
        · exact hE h
        · exact hD h
        · exact hg' h
        · exact hM h
      · have hGE' : st'.extra.second.goodEpochs = st.extra.second.goodEpochs := hGE
        simp only [armU, hg, hg', ↓reduceIte, xOfI, hGE', he]

end AbstractLogServiceChild
