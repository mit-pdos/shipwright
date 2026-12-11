import Lib4H.HotStuffLogService.LiveResolve
import Lib4H.HotStuffLogService.LiveCommitSend

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace MeasureV3

open Measure MeasureV2 AheadCount LiveCommitSend

variable {P1 P2 : Type}

theorem baseOf_spec {bad : View → Prop} (hf : ∃ B, ∀ u, B ≤ u → ¬ bad u) :
    ∀ u, baseOf bad ≤ u → ¬ bad u := by
  unfold baseOf
  rw [dif_pos hf]
  exact Nat.find_spec hf

theorem baseOf_mono {bad bad' : View → Prop} (himp : ∀ u, bad u → bad' u)
    (hf' : ∃ B, ∀ u, B ≤ u → ¬ bad' u) : baseOf bad ≤ baseOf bad' := by
  have hf : ∃ B, ∀ u, B ≤ u → ¬ bad u :=
    let ⟨B, hB⟩ := hf'
    ⟨B, fun u hu hb => hB u hu (himp u hb)⟩
  unfold baseOf
  rw [dif_pos hf, dif_pos hf']
  exact Nat.find_mono fun B hB u hu hb => hB u hu (himp u hb)

theorem baseOf_pred {bad : View → Prop} (hf : ∃ B, ∀ u, B ≤ u → ¬ bad u)
    (hpos : 0 < baseOf bad) : bad (baseOf bad - 1) := by
  unfold baseOf at hpos ⊢
  rw [dif_pos hf] at hpos ⊢
  have hmin := Nat.find_min hf (m := Nat.find hf - 1) (Nat.sub_lt hpos Nat.one_pos)
  simp only [not_forall, not_not] at hmin
  obtain ⟨u, hu, hb⟩ := hmin
  have hlt : u < Nat.find hf := Nat.lt_of_not_le fun hle => Nat.find_spec hf u hle hb
  have e : u = Nat.find hf - 1 := Nat.le_antisymm (Nat.le_sub_one_of_lt hlt) hu
  exact e ▸ hb

theorem baseOf_change {bad bad' : View → Prop} (himp : ∀ u, bad u → bad' u)
    (hf' : ∃ B, ∀ u, B ≤ u → ¬ bad' u) (hlt : baseOf bad < baseOf bad') :
    baseOf bad ≤ baseOf bad' - 1 ∧ bad' (baseOf bad' - 1) ∧ ¬ bad (baseOf bad' - 1) := by
  have hf : ∃ B, ∀ u, B ≤ u → ¬ bad u :=
    let ⟨B, hB⟩ := hf'
    ⟨B, fun u hu hb => hB u hu (himp u hb)⟩
  have h1 : baseOf bad ≤ baseOf bad' - 1 := Nat.le_sub_one_of_lt hlt
  have h2 : 0 < baseOf bad' := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
  exact ⟨h1, baseOf_pred hf' h2, baseOf_spec hf _ h1⟩

abbrev Ex (st : State P1 P2) : AbstractChain.ExtraState P1 := st.extra.first.first

def CommitHit (st : State P1 P2) (u : View) : Prop :=
  ∃ id n, HonestNode st.nodes id n ∧
    (((n.first.first.views u).commit).isSome = true ∨
     ∃ p, (n.first.first.views (u + 1)).entry = some p ∧ AbstractChain.CommitEntry p u)

def CommittedSend (st : State P1 P2) (u : View) : Prop :=
  AbstractChain.HonestSend (Ex st) u ∧ CommitHit st u

noncomputable def baseC (st : State P1 P2) : View :=
  baseOf (CommittedSend st)

def CommitsFinite (st : State P1 P2) : Prop :=
  ∃ B, ∀ u, B ≤ u → ¬ CommittedSend st u

theorem fairPremise_of_baseC {st : State P1 P2} (hf : CommitsFinite st)
    {w : View} (hw : baseC st ≤ w) :
    ∀ id n, HonestNode st.nodes id n → ∀ u, w ≤ u → AbstractChain.HonestSend (Ex st) u →
      ((n.first.first.views u).commit).isNone = true ∧
      ∀ p, (n.first.first.views (u + 1)).entry = some p → ¬ AbstractChain.CommitEntry p u := by
  intro id n hn u hu hs
  have hno := baseOf_spec hf u (Nat.le_trans hw hu)
  refine ⟨?_, fun p hp hce => hno ⟨hs, id, n, hn, Or.inr ⟨p, hp, hce⟩⟩⟩
  cases hc : (n.first.first.views u).commit with
  | none => rfl
  | some c => exact absurd ⟨hs, id, n, hn, Or.inl (by rw [hc]; rfl)⟩ hno

def CommitKept (st st' : State P1 P2) : Prop :=
  ∀ u, CommittedSend st u → CommittedSend st' u

theorem baseC_mono {st st' : State P1 P2} (hk : CommitKept st st')
    (hf' : CommitsFinite st') : baseC st ≤ baseC st' :=
  baseOf_mono hk hf'

theorem baseC_change {st st' : State P1 P2} (hk : CommitKept st st')
    (hf' : CommitsFinite st') (hlt : baseC st < baseC st') :
    baseC st ≤ baseC st' - 1 ∧ CommittedSend st' (baseC st' - 1) ∧
      ¬ CommittedSend st (baseC st' - 1) :=
  baseOf_change hk hf' hlt

def DecidedKey (value : ViewProof → ProtocolDefinitions.Value)
    (ex : AbstractChain.ExtraState P1) (k : RClientsAPI.Key) : Prop :=
  ∃ h b, DecidedBlock ex h b ∧ blockKey value b = some k

noncomputable def sendTop (st : State P1 P2) : View :=
  baseOf (AbstractChain.HonestSend (Ex st))

def SendsFiniteH (st : State P1 P2) : Prop :=
  ∃ B, ∀ u, B ≤ u → ¬ AbstractChain.HonestSend (Ex st) u

def CommitHitCommitted (st : State P1 P2) : Prop :=
  ∀ u, CommitHit st u → (Ex st).committed u = true

def CommittedPrecommitted (ex : AbstractChain.ExtraState P1) : Prop :=
  ∀ u, ex.committed u = true → ex.precommitted u = true

def SendBeforeCommit (st st' : State P1 P2) : Prop :=
  ∀ u, ¬ CommittedSend st u → CommittedSend st' u → AbstractChain.HonestSend (Ex st) u

theorem committedSend_decided {st : State P1 P2} (hcc : CommitHitCommitted st)
    (hcp : CommittedPrecommitted (Ex st)) (hsafe : ChainSafe (Ex st))
    (hps : PrecommittedSend st) {u : View} (h : CommittedSend st u) :
    ∃ val pf b, (Ex st).send u = some (val, some pf) ∧ AbstractChain.blockOf val = some b ∧
      DecidedBlock (Ex st) b.height b := by
  obtain ⟨⟨v, pf, hs⟩, hit⟩ := h
  have hc := hcc u hit
  obtain ⟨b, hb, hd⟩ := LiveInvarNoGap.decided_of_committed _ hsafe hc
  obtain ⟨val, pf?, hs', hbv⟩ := hps u (hcp u hc) b hb
  rw [hs] at hs'
  cases hs'
  exact ⟨v, pf, b, hs, hbv, hd⟩

def DecidedKept (value : ViewProof → ProtocolDefinitions.Value)
    (ex ex' : AbstractChain.ExtraState P1) : Prop :=
  ∀ k, DecidedKey value ex k → DecidedKey value ex' k

theorem sum_map_le_of_sublist {α : Type} {l' l : List α} (h : l'.Sublist l)
    (f' f : α → Nat) (hle : ∀ x, f' x ≤ f x) : (l'.map f').sum ≤ (l.map f).sum := by
  induction h with
  | slnil => simp
  | cons a _ ih => simp only [List.map_cons, List.sum_cons]; omega
  | cons_cons a _ ih => simp only [List.map_cons, List.sum_cons]; have := hle a; omega

theorem sum_map_lt_of_sublist {α : Type} {l' l : List α} (h : l'.Sublist l)
    (f' f : α → Nat) (hle : ∀ x, f' x ≤ f x) {x : α} (hx : x ∈ l) (hlt : f' x < f x) :
    (l'.map f').sum < (l.map f).sum := by
  induction h with
  | slnil => simp at hx
  | cons a hs ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with e | hx'
    · subst e
      have := sum_map_le_of_sublist hs f' f hle
      omega
    · have := ih hx'; omega
  | cons_cons a hs ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with e | hx'
    · subst e
      have := sum_map_le_of_sublist hs f' f hle
      omega
    · have := ih hx'; have := hle a; omega

noncomputable def wOfC (st : State P1 P2) : Option View :=
  if h : ∃ w, baseC st ≤ w ∧ EnteredJ st w then some (Nat.find h) else none

noncomputable def flagC (st : State P1 P2) : Nat :=
  match wOfC st with
  | some _ => 0
  | none => 1

noncomputable def gapC (st : State P1 P2) : Nat :=
  match wOfC st with
  | some w => w - baseC st
  | none => 0

noncomputable def awaitedV3 (st : State P1 P2) : AbstractChain.Task :=
  match wOfC st with
  | some w => .decideF w
  | none => .decideF (baseC st - 1)

end MeasureV3

end HotStuffLogServiceRestriction
