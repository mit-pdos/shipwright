import Lib4.Core.Window.SH

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum ViewValue ViewProof ValueCertificate Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace CoreSH

variable {P2 : Type}

abbrev DecKey := NodeID × SeqNum × Nat × ValueCertificate

noncomputable def gMax (xs : Finset Nat) : Nat :=
  if xs = ∅ then 0
  else if h : ∃ x, x ∈ xs ∧ ∀ y, y ∈ xs → x ≥ y then Classical.choose h
  else 0

theorem gMax_spec (xs : Finset Nat) : (xs = ∅ → gMax xs = 0) ∧
    (xs ≠ ∅ → gMax xs ∈ xs ∧ ∀ y, y ∈ xs → y ≤ gMax xs) := by
  refine ⟨fun h => by simp [gMax, h], fun h => ?_⟩
  have hne : xs.Nonempty := Finset.nonempty_iff_ne_empty.mpr h
  have hl : ∃ x, x ∈ xs ∧ ∀ y, y ∈ xs → x ≥ y :=
    ⟨xs.max' hne, xs.max'_mem hne, fun y hy => xs.le_max' y hy⟩
  unfold gMax
  simp only [h, hl, ↓reduceIte, ↓reduceDIte]
  exact Classical.choose_spec hl

theorem gMax_le (xs : Finset Nat) (b : Nat) (h : ∀ y, y ∈ xs → y ≤ b) :
    gMax xs ≤ b := by
  by_cases he : xs = ∅
  · rw [(gMax_spec xs).1 he]; omega
  · exact h _ ((gMax_spec xs).2 he).1

theorem gMax_ge (xs : Finset Nat) (y : Nat) (h : y ∈ xs) : y ≤ gMax xs := by
  have he : xs ≠ ∅ := by rintro rfl; simp at h
  exact ((gMax_spec xs).2 he).2 y h

def cf2 (v : View P2) : Nat := v.ex.params.duration + 4 * cm v + 6 * v.delay + 10

def vm (v : View P2) : Nat := v.delay + 2

def tbmax (v : View P2) : Nat := period v * cf2 v + cf2 v + vm v + cm v

def ask2 (v : View P2) : Nat := 2 * cm v + 2 * v.delay + 3

def nextFH (v : View P2) (L h : NodeID) : Nat :=
  if L ∈ AbstractCore.votes (v.nd h) (rb v L) then cop v L h else cop v L h + cm v

noncomputable def fAsksL (v : View P2) (L h : NodeID) : Finset Nat :=
  let fr := v.ex.fetchreach
  ((Finset.range (rLo v L)).filter (fun s => Dafny.IMap.Mem fr (h, L, s))).image
    (fun s => max2 ((fr (h, L, s)).get! + 1) v.time)

def rll (v : View P2) (L h : NodeID) : Nat :=
  let a := (v.nd L).answered
  if h ∈ a ∧ (a.get! h).1 ≥ rLo v L then
    (a.get! h).2 + v.ex.params.duration + v.delay + 2
  else 0

def AnsHAny (v : View P2) (L h : NodeID) : Prop :=
  ∃ x : Nat, x ≥ rLo v L ∧ Dafny.IMap.Mem v.ex.stablereach (h, x)

def AnsHIs (v : View P2) (L h : NodeID) (w : Nat) : Prop :=
  let sr := v.ex.stablereach
  (∃ x : Nat, x ≥ rLo v L ∧ Dafny.IMap.Mem sr (h, x) ∧ (sr (h, x)).get! = w) ∧
  (∀ x : Nat, x ≥ rLo v L ∧ Dafny.IMap.Mem sr (h, x) → w ≤ (sr (h, x)).get!)

noncomputable def ansH (v : View P2) (L h : NodeID) : Nat :=
  if AnsHAny v L h then
    if hv : ∃ w : Nat, AnsHIs v L h w then Classical.choose hv else 0
  else
    0

noncomputable def askS (v : View P2) (L h : NodeID) : Nat :=
  let fa := fAsksL v L h
  let nxt := nextFH v L h + v.delay + 2
  if fa ≠ ∅ then min2 (gMin fa) nxt else nxt

noncomputable def catS (v : View P2) (L h : NodeID) : Nat :=
  let c := max2 (askS v L h) (rll v L h + ask2 v) + v.delay + 1
  if AnsHAny v L h then min2 (max2 (ansH v L h + 1) v.time) c else c

def DAnsAny (v : View P2) (ok : DecKey → Prop) (h : NodeID) (s : Nat) : Prop :=
  ∃ k, Dafny.IMap.Mem v.ex.decreach k ∧ k.1 = h ∧ k.2.1 = s ∧ ok k

def DAnsIs (v : View P2) (ok : DecKey → Prop) (h : NodeID) (s w : Nat) : Prop :=
  let dr := v.ex.decreach
  (∃ k, Dafny.IMap.Mem dr k ∧ k.1 = h ∧ k.2.1 = s ∧ ok k ∧ (dr k).get! = w) ∧
  (∀ k, Dafny.IMap.Mem dr k ∧ k.1 = h ∧ k.2.1 = s ∧ ok k → w ≤ (dr k).get!)

noncomputable def dAns (v : View P2) (ok : DecKey → Prop) (h : NodeID)
    (s : Nat) : Nat :=
  if DAnsAny v ok h s then
    if hv : ∃ w : Nat, DAnsIs v ok h s w then Classical.choose hv else 0
  else
    0

def c1 (v : View P2) (L h : NodeID) (s : Nat) : Nat :=
  let fr := v.ex.fetchreach
  let nxt := nextFH v L h + 2 * v.delay + 3
  if Dafny.IMap.Mem fr (h, L, s) then
    min2 (max2 ((fr (h, L, s)).get! + 1) v.time + v.delay + 1) nxt
  else nxt

noncomputable def catD (v : View P2) (L : NodeID) (ok : DecKey → Prop)
    (h : NodeID) (s : Nat) : Nat :=
  let c := c1 v L h s
  if DAnsAny v ok h s then min2 (max2 (dAns v ok h s + 1) v.time) c else c

noncomputable def cat (v : View P2) (L : NodeID) (ok : DecKey → Prop)
    (h : NodeID) : Nat :=
  let xh := (v.nd h).ledger
  if xh.exec < rLo v L then catS v L h
  else if xh.exec ∈ xh.log then cop v L h
  else catD v L ok h xh.exec + cm v

def rem (v : View P2) (L h : NodeID) : Nat :=
  let xh := (v.nd h).ledger
  if xh.exec ≥ rb v L then 0
  else if xh.exec ≥ rLo v L then rb v L - 1 - xh.exec
  else rb v L - rLo v L

noncomputable def vh (v : View P2) (L : NodeID) (ok : DecKey → Prop)
    (h : NodeID) : Nat :=
  let xh := (v.nd h).ledger
  if h ∈ AbstractCore.votes (v.nd L) (rb v L) then 0
  else if xh.exec ≥ rb v L then vCop v L h
  else cat v L ok h + rem v L h * cf2 v + vm v

noncomputable def trvb (v : View P2) (L : NodeID) (ok : DecKey → Prop) : Nat :=
  gMax (((Finset.range v.size).filter (fun h => v.alive h = true)).image
    (fun h => vh v L ok h))

theorem cat_in (v : View P2) (L : NodeID) (ok : DecKey → Prop) (h : NodeID)
    (hc : v.time ≤ cop v L h ∧ cop v L h ≤ v.time + cm v)
    (hans : h ∈ (v.nd L).answered → ((v.nd L).answered.get! h).2 ≤ v.time) :
    v.time ≤ cat v L ok h ∧ cat v L ok h ≤ v.time + cf2 v := by
  have hR : rll v L h ≤ v.time + v.ex.params.duration + v.delay + 2 := by
    simp only [rll]
    split
    · rename_i hc; have := hans hc.1; unfold Time at *; omega
    · omega
  have hF : cop v L h ≤ nextFH v L h ∧ nextFH v L h ≤ cop v L h + cm v := by
    simp only [nextFH]; split <;> omega
  have hS : v.time ≤ askS v L h ∧ askS v L h ≤ nextFH v L h + v.delay + 2 := by
    have hfa : fAsksL v L h ≠ ∅ → v.time ≤ gMin (fAsksL v L h) := fun hne =>
      gMin_ge _ _ hne (max_image_ge _ _ _)
    simp only [askS, min2]
    unfold Time at *
    by_cases he : fAsksL v L h = ∅
    · simp only [he, ne_eq, not_true_eq_false, ↓reduceIte]; omega
    · have := hfa he
      simp only [ne_eq, he, not_false_eq_true, ↓reduceIte]
      split <;> omega
  have hC1 : ∀ s, v.time ≤ c1 v L h s ∧
      c1 v L h s ≤ nextFH v L h + 2 * v.delay + 3 := by
    intro s
    simp only [c1, min2, max2]
    unfold Time at *
    split_ifs <;> omega
  have hD : ∀ s, v.time ≤ catD v L ok h s ∧
      catD v L ok h s ≤ nextFH v L h + 2 * v.delay + 3 := by
    intro s
    have := hC1 s
    simp only [catD, min2, max2]
    unfold Time at *
    split_ifs <;> omega
  have := hD (v.nd h).ledger.exec
  simp only [cat, catS, cf2, min2_eq, max2_eq, ask2] at *
  unfold Time at *
  split_ifs <;> omega

theorem vh_in (v : View P2) (L : NodeID) (ok : DecKey → Prop) (h : NodeID)
    (hv : v.time ≤ vCop v L h ∧ vCop v L h ≤ v.time + cm v)
    (hc : v.time ≤ cat v L ok h ∧ cat v L ok h ≤ v.time + cf2 v) :
    vh v L ok h ≤ v.time + tbmax v ∧
    (h ∉ AbstractCore.votes (v.nd L) (rb v L) → v.time ≤ vh v L ok h) := by
  have hr : rem v L h ≤ period v := by
    simp only [rem]
    by_cases c1 : (v.nd h).ledger.exec ≥ rb v L
    · simp only [c1, ↓reduceIte]; omega
    · by_cases c2 : (v.nd h).ledger.exec ≥ rLo v L
      · simp only [c1, c2, ↓reduceIte]; simp only [rb] at c1 ⊢
        unfold SeqNum at *; omega
      · simp only [c1, c2, ↓reduceIte]; simp only [rb]; omega
  have hm := Nat.mul_le_mul_right (cf2 v) hr
  simp only [vh, tbmax] at *
  unfold Time at *
  refine ⟨?_, fun hn => ?_⟩
  · split_ifs <;> omega
  · simp only [hn, ↓reduceIte]
    split_ifs <;> omega

theorem trvb_in (v : View P2) (L : NodeID) (ok : DecKey → Prop)
    (hV : ∀ x, x < v.size ∧ v.alive x = true →
      vh v L ok x ≤ v.time + tbmax v ∧
      (x ∉ AbstractCore.votes (v.nd L) (rb v L) → v.time ≤ vh v L ok x)) :
    trvb v L ok ≤ v.time + tbmax v ∧
    ((∃ h : NodeID, h < v.size ∧ v.alive h = true ∧
        h ∉ AbstractCore.votes (v.nd L) (rb v L)) → v.time ≤ trvb v L ok) := by
  refine ⟨?_, fun ⟨h, hh, hs, hn⟩ => ?_⟩
  · apply gMax_le
    intro y hy
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact (hV x hx).1
  · have := (hV h ⟨hh, hs⟩).2 hn
    refine le_trans this (gMax_ge _ _ ?_)
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    exact ⟨h, ⟨hh, hs⟩, rfl⟩

def RFrame (v v' : View P2) (L L' : NodeID) : Prop :=
  L' = L ∧ rLo v' L' = rLo v L ∧ v'.time = v.time ∧ v'.delay = v.delay ∧
    v'.ex.params = v.ex.params

def CkOk (v v' : View P2) (k : NodeID × NodeID × SeqNum) : Prop :=
  let m := v.ex.ckreach
  let m' := v'.ex.ckreach
  (Dafny.IMap.Mem m k → Dafny.IMap.Mem m' k ∧ (m' k).get! ≤ (m k).get!) ∧
  (Dafny.IMap.Mem m' k ∧ ¬ Dafny.IMap.Mem m k → (m' k).get! ≤ v.time + v.delay)

theorem rFrame_rb (v v' : View P2) (L L' : NodeID) (h : RFrame v v' L L') :
    rb v' L' = rb v L := by
  unfold rb period; rw [h.2.1, h.2.2.2.2]

theorem rFrame_cm (v v' : View P2) (L L' : NodeID) (h : RFrame v v' L L') :
    cm v' = cm v := by
  unfold cm; rw [h.2.2.2.1, h.2.2.2.2]

theorem ansH_exists (v : View P2) (L h : NodeID) (x : Nat)
    (h2 : x ≥ rLo v L ∧ Dafny.IMap.Mem v.ex.stablereach (h, x)) :
    ∃ w : Nat, AnsHIs v L h w := by
  obtain ⟨w, ⟨y, hy, hw⟩, hmin⟩ := least_exists (fun y => y ≥ rLo v L ∧
    Dafny.IMap.Mem v.ex.stablereach (h, y))
    (fun y => (v.ex.stablereach (h, y)).get!) ⟨x, h2⟩
  exact ⟨w, ⟨y, hy.1, hy.2, hw⟩, hmin⟩

theorem dAns_exists (v : View P2) (ok : DecKey → Prop) (h : NodeID) (s : Nat)
    (k : DecKey) (h1 : Dafny.IMap.Mem v.ex.decreach k ∧ k.1 = h ∧
        k.2.1 = s ∧ ok k) :
    ∃ w : Nat, DAnsIs v ok h s w := by
  obtain ⟨w, ⟨y, hy, hw⟩, hmin⟩ := least_exists (fun y => Dafny.IMap.Mem
    v.ex.decreach y ∧ y.1 = h ∧ y.2.1 = s ∧ ok y)
    (fun y => (v.ex.decreach y).get!) ⟨k, h1⟩
  exact ⟨w, ⟨y, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2, hw⟩, hmin⟩

theorem ansH_spec (v : View P2) (L h : NodeID) (hA : AnsHAny v L h) :
    AnsHIs v L h (ansH v L h) := by
  obtain ⟨x, hx, hm⟩ := hA
  obtain ⟨w, hw⟩ := ansH_exists v L h x ⟨hx, hm⟩
  have hA' : AnsHAny v L h := ⟨x, hx, hm⟩
  unfold ansH
  simp only [hA', ↓reduceIte, show ∃ w, AnsHIs v L h w from ⟨w, hw⟩, ↓reduceDIte]
  exact Classical.choose_spec (show ∃ w, AnsHIs v L h w from ⟨w, hw⟩)

theorem dAns_spec (v : View P2) (ok : DecKey → Prop) (h : NodeID) (s : Nat)
    (hA : DAnsAny v ok h s) : DAnsIs v ok h s (dAns v ok h s) := by
  obtain ⟨k, hk⟩ := hA
  obtain ⟨w, hw⟩ := dAns_exists v ok h s k hk
  have hA' : DAnsAny v ok h s := ⟨k, hk⟩
  unfold dAns
  simp only [hA', ↓reduceIte, show ∃ w, DAnsIs v ok h s w from ⟨w, hw⟩,
    ↓reduceDIte]
  exact Classical.choose_spec (show ∃ w, DAnsIs v ok h s w from ⟨w, hw⟩)

theorem minIf_le_n (fa : Finset Nat) (n : Nat) :
    (if fa ≠ ∅ then min2 (gMin fa) n else n) ≤ n := by
  split_ifs
  · exact min2_le_right _ _
  · exact le_rfl

theorem minIf_le_gMin (fa : Finset Nat) (n : Nat) (hne : fa ≠ ∅) :
    (if fa ≠ ∅ then min2 (gMin fa) n else n) ≤ gMin fa := by
  rw [ite_eq_left hne]; exact min2_le_left _ _

theorem le_minIf (fa : Finset Nat) (n y : Nat) (h1 : y ≤ n)
    (h2 : fa ≠ ∅ → y ≤ gMin fa) :
    y ≤ (if fa ≠ ∅ then min2 (gMin fa) n else n) := by
  split_ifs with hne
  · exact min2_ge _ _ _ (h2 hne) h1
  · exact h1

theorem ansIf_mono (A A' : Prop) [Decidable A] [Decidable A']
    (m m' c c' : Nat) (h1 : A → A' ∧ m' ≤ m) (h2 : c' ≤ c) :
    (if A' then min2 m' c' else c') ≤ (if A then min2 m c else c) := by
  by_cases hA : A
  · obtain ⟨hA', hm⟩ := h1 hA
    rw [ite_eq_left hA', ite_eq_left hA]
    unfold min2; split_ifs <;> omega
  · rw [ite_eq_right hA]
    split_ifs
    · exact le_trans (min2_le_right _ _) h2
    · exact h2

theorem ansH_mono (v v' : View P2) (L L' h : NodeID)
    (hR : rLo v' L' = rLo v L)
    (h2 : ∀ y : Nat, y ≥ rLo v L ∧ Dafny.IMap.Mem v.ex.stablereach (h, y) →
      Dafny.IMap.Mem v'.ex.stablereach (h, y) ∧
        (v'.ex.stablereach (h, y)).get! ≤ (v.ex.stablereach (h, y)).get!)
    (h3 : AnsHAny v L h) : AnsHAny v' L' h ∧ ansH v' L' h ≤ ansH v L h := by
  obtain ⟨⟨y0, hy0, hm0, he0⟩, -⟩ := ansH_spec v L h h3
  obtain ⟨hm', hle⟩ := h2 y0 ⟨hy0, hm0⟩
  have hA' : AnsHAny v' L' h := ⟨y0, by rw [hR]; exact hy0, hm'⟩
  refine ⟨hA', ?_⟩
  have := (ansH_spec v' L' h hA').2 y0 ⟨by rw [hR]; exact hy0, hm'⟩
  sh_omega

theorem ansH_new (v : View P2) (L h : NodeID) (y : Nat)
    (h2 : y ≥ rLo v L ∧ Dafny.IMap.Mem v.ex.stablereach (h, y)) :
    AnsHAny v L h ∧ ansH v L h ≤ (v.ex.stablereach (h, y)).get! := by
  have hA : AnsHAny v L h := ⟨y, h2.1, h2.2⟩
  exact ⟨hA, (ansH_spec v L h hA).2 y h2⟩

theorem dAns_mono (v v' : View P2) (ok ok' : DecKey → Prop) (h : NodeID)
    (s : Nat) (h1 : ∀ k : DecKey,
      Dafny.IMap.Mem v.ex.decreach k ∧ k.1 = h ∧ k.2.1 = s ∧ ok k →
      Dafny.IMap.Mem v'.ex.decreach k ∧
        (v'.ex.decreach k).get! ≤ (v.ex.decreach k).get! ∧ ok' k)
    (h2 : DAnsAny v ok h s) : DAnsAny v' ok' h s ∧
      dAns v' ok' h s ≤ dAns v ok h s := by
  obtain ⟨⟨k0, hm0, hk0, hs0, hd0, he0⟩, -⟩ := dAns_spec v ok h s h2
  obtain ⟨hm', hle, hd'⟩ := h1 k0 ⟨hm0, hk0, hs0, hd0⟩
  have hA' : DAnsAny v' ok' h s := ⟨k0, hm', hk0, hs0, hd'⟩
  refine ⟨hA', ?_⟩
  have := (dAns_spec v' ok' h s hA').2 k0 ⟨hm', hk0, hs0, hd'⟩
  sh_omega

theorem dAns_new (v : View P2) (ok : DecKey → Prop) (k : DecKey)
    (h1 : Dafny.IMap.Mem v.ex.decreach k ∧ ok k) : DAnsAny v ok k.1 k.2.1 ∧
    dAns v ok k.1 k.2.1 ≤ (v.ex.decreach k).get! := by
  have hA : DAnsAny v ok k.1 k.2.1 := ⟨k, h1.1, rfl, rfl, h1.2⟩
  exact ⟨hA, (dAns_spec v ok k.1 k.2.1 hA).2 k ⟨h1.1, rfl, rfl, h1.2⟩⟩

theorem cop_mono (v v' : View P2) (L L' h : NodeID) (h1 : RFrame v v' L L')
    (h2 : CkOk v v' (L, h, rb v L))
    (h3 : ¬ Dafny.IMap.Mem v'.ex.ckreach (L, h, rb v L) →
      dueBound v' L ≤ dueBound v L)
    (h4 : v.time ≤ dueBound v L + 1) : cop v' L' h ≤ cop v L h := by
  have hRB := rFrame_rb v v' L L' h1
  obtain ⟨hL, -, hT, hD, -⟩ := h1
  subst L'
  obtain ⟨hk1, hk2⟩ := h2
  unfold cop
  simp only [hRB, hT, hD]
  apply max2_mono _ _ _ _ _ le_rfl
  by_cases hm : Dafny.IMap.Mem v.ex.ckreach (L, h, rb v L)
  · have := hk1 hm
    simp only [this.1, hm, ↓reduceIte]; sh_omega
  · simp only [hm, ↓reduceIte]
    split_ifs with hm'
    · have := hk2 ⟨hm', hm⟩; sh_omega
    · have := h3 hm'; sh_omega

theorem vCop_mono (v v' : View P2) (L L' h : NodeID) (h1 : RFrame v v' L L')
    (h3 : CkOk v v' (h, L, rb v L))
    (h4 : ¬ Dafny.IMap.Mem v'.ex.ckreach (h, L, rb v L) →
      dueBound v' h ≤ dueBound v h)
    (h5 : v.time ≤ dueBound v h + 1) : vCop v' L' h ≤ vCop v L h := by
  have hRB := rFrame_rb v v' L L' h1
  obtain ⟨hL, -, hT, hD, -⟩ := h1
  subst L'
  obtain ⟨hk1, hk2⟩ := h3
  unfold vCop
  simp only [hRB, hT, hD]
  apply max2_mono _ _ _ _ _ le_rfl
  by_cases hm : Dafny.IMap.Mem v.ex.ckreach (h, L, rb v L)
  · have := hk1 hm
    simp only [this.1, hm, ↓reduceIte]; sh_omega
  · simp only [hm, ↓reduceIte]
    split_ifs with hm'
    · have := hk2 ⟨hm', hm⟩; sh_omega
    · have := h4 hm'; sh_omega

theorem nextFH_mono (v v' : View P2) (L L' h : NodeID) (h1 : RFrame v v' L L')
    (h3 : v'.nd h = v.nd h ∧ cop v' L' h ≤ cop v L h) :
    nextFH v' L' h ≤ nextFH v L h := by
  have hRB := rFrame_rb v v' L L' h1
  have hCM := rFrame_cm v v' L L' h1
  have hL := h1.1
  subst L'
  unfold nextFH
  simp only [hRB, hCM, h3.1]
  split_ifs <;> sh_omega

theorem nextFH_ge (v : View P2) (L h : NodeID) : v.time ≤ nextFH v L h := by
  have : v.time ≤ cop v L h := by unfold cop; exact max2_ge_right _ _
  unfold nextFH; split_ifs <;> sh_omega

theorem askS_mono (v v' : View P2) (L L' h : NodeID) (h1 : RFrame v v' L L')
    (h3 : ∀ s : Nat, s < rLo v L ∧ Dafny.IMap.Mem v.ex.fetchreach (h, L, s) →
      Dafny.IMap.Mem v'.ex.fetchreach (h, L, s) ∧
        (v'.ex.fetchreach (h, L, s)).get! ≤ (v.ex.fetchreach (h, L, s)).get!)
    (h4 : nextFH v' L' h ≤ nextFH v L h ∨
      ∃ s : Nat, s < rLo v L ∧ Dafny.IMap.Mem v'.ex.fetchreach (h, L, s) ∧
        (v'.ex.fetchreach (h, L, s)).get! ≤ v.time + v.delay) :
    askS v' L' h ≤ askS v L h := by
  have hNF := nextFH_ge v L h
  obtain ⟨hL, hR, hT, hD, -⟩ := h1
  subst L'
  have hsub : ∀ x, x ∈ fAsksL v L h → ∃ y, y ∈ fAsksL v' L h ∧ y ≤ x := by
    intro x hx
    simp only [fAsksL, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
        at hx
    obtain ⟨s, ⟨hs, hm⟩, rfl⟩ := hx
    obtain ⟨hm', hle⟩ := h3 s ⟨hs, hm⟩
    refine ⟨max2 ((v'.ex.fetchreach (h, L, s)).get! + 1) v'.time, ?_, ?_⟩
    · simp only [fAsksL, Finset.mem_image, Finset.mem_filter,
          Finset.mem_range, hR]
      exact ⟨s, ⟨hs, hm'⟩, rfl⟩
    · rw [hT]; exact max2_mono _ _ _ _ (by sh_omega) le_rfl
  unfold askS
  simp only [hD]
  apply le_minIf
  · rcases h4 with h4 | ⟨s, hs, hm, hle⟩
    · exact le_trans (minIf_le_n _ _) (by sh_omega)
    · have hy : max2 ((v'.ex.fetchreach (h, L, s)).get! + 1) v'.time ∈
          fAsksL v' L h := by
        simp only [fAsksL, Finset.mem_image, Finset.mem_filter,
            Finset.mem_range, hR]
        exact ⟨s, ⟨hs, hm⟩, rfl⟩
      have hne : fAsksL v' L h ≠ ∅ := Finset.ne_empty_of_mem hy
      have := ((gMin_spec _).2 hne).2 _ hy
      have := max2_le ((v'.ex.fetchreach (h, L, s)).get! + 1)
        v'.time (v.time + v.delay + 1) (by sh_omega) (by rw [hT]; sh_omega)
      exact le_trans (minIf_le_gMin _ _ hne) (by sh_omega)
  · intro hne
    obtain ⟨hne', hle⟩ := gMin_mono _ _ hne hsub
    exact le_trans (minIf_le_gMin _ _ hne') hle

theorem c1_mono (v v' : View P2) (L L' h : NodeID) (s : Nat)
    (h1 : RFrame v v' L L')
    (h3 : let k := (h, L, s)
      Dafny.IMap.Mem v.ex.fetchreach k →
           Dafny.IMap.Mem v'.ex.fetchreach k ∧
           (v'.ex.fetchreach k).get! ≤ (v.ex.fetchreach k).get!)
    (h4 : nextFH v' L' h ≤ nextFH v L h ∨
      (Dafny.IMap.Mem v'.ex.fetchreach (h, L, s) ∧
        (v'.ex.fetchreach (h, L, s)).get! ≤ v.time + v.delay)) :
    c1 v' L' h s ≤ c1 v L h s := by
  have hNF := nextFH_ge v L h
  obtain ⟨hL, -, hT, hD, -⟩ := h1
  subst L'
  dsimp only at h3
  unfold c1
  simp only [hT, hD]
  have hA : ∀ (c : Prop) [Decidable c] (a n : Nat),
      (if c then min2 a n else n) ≤ n := by
    intro c _ a n; split_ifs
    · exact min2_le_right _ _
    · exact le_rfl
  by_cases hm : Dafny.IMap.Mem v.ex.fetchreach (h, L, s)
  · obtain ⟨hm', hle⟩ := h3 hm
    simp only [hm', hm, ↓reduceIte]
    apply min2_ge
    · exact le_trans (min2_le_left _ _)
        (by have := max2_mono ((v'.ex.fetchreach (h, L, s)).get! + 1) v.time
              ((v.ex.fetchreach (h, L, s)).get! + 1) v.time (by sh_omega) le_rfl
            sh_omega)
    · rcases h4 with h4 | ⟨-, hle'⟩
      · exact le_trans (min2_le_right _ _) (by sh_omega)
      · exact le_trans (min2_le_left _ _)
          (by have := max2_le ((v'.ex.fetchreach (h, L, s)).get! + 1) v.time
                (v.time + v.delay + 1) (by sh_omega) (by sh_omega)
              sh_omega)
  · simp only [hm, ↓reduceIte]
    rcases h4 with h4 | ⟨hm', hle'⟩
    · exact le_trans (hA _ _ _) (by sh_omega)
    · simp only [hm', ↓reduceIte]
      exact le_trans (min2_le_left _ _)
        (by have := max2_le ((v'.ex.fetchreach (h, L, s)).get! + 1) v.time
              (v.time + v.delay + 1) (by sh_omega) (by sh_omega)
            sh_omega)

theorem catS_mono (v v' : View P2) (L L' h : NodeID) (h1 : RFrame v v' L L')
    (h3 : askS v' L' h ≤ askS v L h ∧ rll v' L' h ≤ rll v L h)
    (h4 : ∀ y : Nat, y ≥ rLo v L ∧ Dafny.IMap.Mem v.ex.stablereach (h, y) →
      Dafny.IMap.Mem v'.ex.stablereach (h, y) ∧
        (v'.ex.stablereach (h, y)).get! ≤ (v.ex.stablereach (h, y)).get!) :
    catS v' L' h ≤ catS v L h := by
  have hCM := rFrame_cm v v' L L' h1
  obtain ⟨-, hR, hT, hD, -⟩ := h1
  unfold catS ask2
  simp only [hCM, hT, hD]
  apply ansIf_mono
  · intro hA
    obtain ⟨hA', hle⟩ := ansH_mono v v' L L' h hR h4 hA
    exact ⟨hA', max2_mono _ _ _ _ (by omega) le_rfl⟩
  · have := max2_mono (askS v' L' h) (rll v' L' h + (2 * cm v + 2 * v.delay + 3))
      (askS v L h) (rll v L h + (2 * cm v + 2 * v.delay + 3)) h3.1 (by omega)
    omega

theorem catD_mono (v v' : View P2) (L L' : NodeID) (ok ok' : DecKey → Prop)
    (h : NodeID) (s : Nat) (h1 : RFrame v v' L L')
    (h3 : c1 v' L' h s ≤ c1 v L h s) (h4 : ∀ k : DecKey,
      Dafny.IMap.Mem v.ex.decreach k ∧ k.1 = h ∧ k.2.1 = s ∧ ok k →
      Dafny.IMap.Mem v'.ex.decreach k ∧
        (v'.ex.decreach k).get! ≤ (v.ex.decreach k).get! ∧ ok' k) :
    catD v' L' ok' h s ≤ catD v L ok h s := by
  obtain ⟨-, -, hT, -, -⟩ := h1
  unfold catD
  simp only [hT]
  apply ansIf_mono
  · intro hA
    obtain ⟨hA', hle⟩ := dAns_mono v v' ok ok' h s h4 hA
    exact ⟨hA', max2_mono _ _ _ _ (by omega) le_rfl⟩
  · exact h3

theorem catD_low (v : View P2) (L : NodeID) (ok : DecKey → Prop) (h : NodeID)
    (s : Nat) : catD v L ok h s ≥ v.time := by
  have hNF := nextFH_ge v L h
  have hC1 : c1 v L h s ≥ v.time := by
    unfold c1; simp only
    split_ifs
    · exact min2_ge _ _ _
          (by have := max2_ge_right ((v.ex.fetchreach (h, L, s)).get! + 1) v.time
              sh_omega) (by sh_omega)
    · sh_omega
  unfold catD; simp only
  split_ifs
  · exact min2_ge _ _ _ (max2_ge_right _ _) hC1
  · exact hC1

theorem vh_frame (v v' : View P2) (L L' : NodeID) (ok ok' : DecKey → Prop)
    (h : NodeID) (h1 : RFrame v v' L L')
    (h3 : v'.nd h = v.nd h ∧ v'.nd L = v.nd L)
    (h4 : dueBound v' h ≤ dueBound v h ∧ dueBound v' L ≤ dueBound v L)
    (h5 : v.time ≤ dueBound v h + 1 ∧ v.time ≤ dueBound v L + 1)
    (h6 : CkOk v v' (L, h, rb v L) ∧ CkOk v v' (h, L, rb v L))
    (h7 : ∀ s : Nat, Dafny.IMap.Mem v.ex.fetchreach (h, L, s) →
      Dafny.IMap.Mem v'.ex.fetchreach (h, L, s) ∧
        (v'.ex.fetchreach (h, L, s)).get! ≤ (v.ex.fetchreach (h, L, s)).get!)
    (h8 : ∀ y : Nat, y ≥ rLo v L ∧ Dafny.IMap.Mem v.ex.stablereach (h, y) →
      Dafny.IMap.Mem v'.ex.stablereach (h, y) ∧
        (v'.ex.stablereach (h, y)).get! ≤ (v.ex.stablereach (h, y)).get!)
    (h9 : ∀ k : DecKey, Dafny.IMap.Mem v.ex.decreach k ∧ k.1 = h ∧ ok k →
      Dafny.IMap.Mem v'.ex.decreach k ∧
        (v'.ex.decreach k).get! ≤ (v.ex.decreach k).get! ∧ ok' k) :
    vh v' L' ok' h ≤ vh v L ok h := by
  have hRB := rFrame_rb v v' L L' h1
  have hCM := rFrame_cm v v' L L' h1
  have hCop := cop_mono v v' L L' h h1 h6.1 (fun _ => h4.2) h5.2
  have hVCop := vCop_mono v v' L L' h h1 h6.2 (fun _ => h4.1) h5.1
  have hNFH := nextFH_mono v v' L L' h h1 ⟨h3.1, hCop⟩
  have h1' := h1
  obtain ⟨hL, hR, hT, hD, hP⟩ := h1
  subst L'
  have hRLL : rll v' L h = rll v L h := by
    unfold rll; rw [hR]; simp only [h3.2, hD, hP]
  have hCat : cat v' L ok' h ≤ cat v L ok h := by
    unfold cat
    simp only [h3.1, hR]
    split_ifs with he hl
    · apply catS_mono v v' L L h h1' ⟨?_, le_of_eq hRLL⟩ h8
      exact askS_mono v v' L L h h1' (fun s hs => h7 s hs.2) (Or.inl hNFH)
    · exact hCop
    · have := catD_mono v v' L L ok ok' h (v.nd h).ledger.exec h1'
        (c1_mono v v' L L h _ h1' (fun hm => h7 _ hm) (Or.inl hNFH))
        (fun k hk => h9 k ⟨hk.1, hk.2.1, hk.2.2.2⟩)
      rw [hCM]; omega
  have hRem : rem v' L h = rem v L h := by unfold rem; simp only [h3.1, hRB, hR]
  unfold vh
  simp only [h3.1, h3.2, hRB, hRem]
  split_ifs
  · exact le_rfl
  · exact hVCop
  · have : cf2 v' = cf2 v := by unfold cf2; rw [hCM, hD, hP]
    have : vm v' = vm v := by unfold vm; rw [hD]
    rw [‹cf2 v' = cf2 v›, this]
    omega

theorem dueBound_ge_clock (v : View P2) (x : NodeID) (h : x ∈ v.ex.clocks) :
    v.ex.clocks.get! x + v.delay ≤ dueBound v x := by
  unfold dueBound CoreWindow.dueBoundOf
  simp only [h, ↓reduceIte]
  split_ifs <;> sh_omega

theorem cop_tick (v : View P2) (L h : NodeID)
    (hck : ∀ k, Dafny.IMap.Mem v.ex.ckreach k → v.time ≤ (v.ex.ckreach k).get!)
    (hl : L ∈ v.ex.clocks ∧ v.time ≤ v.ex.clocks.get! L + v.delay) :
    cop { v with time := v.time + 1 } L h = cop v L h := by
  unfold cop
  show max2 _ (v.time + 1) = max2 _ v.time
  apply max2_tick
  dsimp only
  split
  · rename_i hm; have := hck _ hm; sh_omega
  · have := dueBound_ge_clock v L hl.1
    have e : dueBound { v with time := v.time + 1 } L = dueBound v L := rfl
    rw [e]; sh_omega

theorem vh_tick (v : View P2) (L : NodeID) (ok : DecKey → Prop) (h : NodeID)
    (hck : ∀ k, Dafny.IMap.Mem v.ex.ckreach k → v.time ≤ (v.ex.ckreach k).get!)
    (hfr : ∀ k, Dafny.IMap.Mem v.ex.fetchreach k →
      v.time ≤ (v.ex.fetchreach k).get!)
    (hdr : ∀ k, Dafny.IMap.Mem v.ex.decreach k →
      v.time ≤ (v.ex.decreach k).get!)
    (hsr : ∀ k, Dafny.IMap.Mem v.ex.stablereach k →
      v.time ≤ (v.ex.stablereach k).get!)
    (hcL : L ∈ v.ex.clocks ∧ v.time ≤ v.ex.clocks.get! L + v.delay)
    (hch : h ∈ v.ex.clocks ∧ v.time ≤ v.ex.clocks.get! h + v.delay) :
    vh { v with time := v.time + 1 } L ok h = vh v L ok h := by
  have hCop := cop_tick v L h hck hcL
  have hVCop : vCop { v with time := v.time + 1 } L h = vCop v L h := by
    unfold vCop
    show max2 _ (v.time + 1) = max2 _ v.time
    apply max2_tick
    dsimp only
    split
    · rename_i hm; have := hck _ hm; sh_omega
    · have := dueBound_ge_clock v h hch.1
      have e : dueBound { v with time := v.time + 1 } h = dueBound v h := rfl
      rw [e]; sh_omega
  have hNFH : nextFH { v with time := v.time + 1 } L h = nextFH v L h := by
    unfold nextFH; rw [hCop]; rfl
  have hFAL : fAsksL { v with time := v.time + 1 } L h = fAsksL v L h := by
    unfold fAsksL
    apply Finset.image_congr
    intro s hs
    have := hfr _ (Finset.mem_filter.mp hs).2
    exact max2_tick _ _ (by dsimp only; sh_omega)
  have hRLL : rll { v with time := v.time + 1 } L h = rll v L h := rfl
  have hAHA : AnsHAny { v with time := v.time + 1 } L h = AnsHAny v L h := rfl
  have hAH : ansH { v with time := v.time + 1 } L h = ansH v L h := rfl
  have hAskS : askS { v with time := v.time + 1 } L h = askS v L h := by
    unfold askS; simp only [hFAL, hNFH]
  have hCatS : catS { v with time := v.time + 1 } L h = catS v L h := by
    unfold catS
    simp only [hAskS, hRLL, hAHA, hAH]
    split_ifs with hA
    · obtain ⟨⟨x, -, hm, he⟩, -⟩ := ansH_spec v L h hA
      have := hsr _ hm
      show min2 (max2 (ansH v L h + 1) (v.time + 1)) _ = _
      rw [max2_tick _ _ (by rw [← he]; sh_omega)]
      try rfl
    · rfl
  have hC1 : ∀ s, c1 { v with time := v.time + 1 } L h s = c1 v L h s := by
    intro s
    unfold c1; simp only [hNFH]
    split_ifs with hm
    · have := hfr _ hm
      show min2 (max2 _ (v.time + 1) + _ + _) _ = _
      rw [max2_tick _ _ (by sh_omega)]
    · rfl
  have hCatD : ∀ s, catD { v with time := v.time + 1 } L ok h s =
      catD v L ok h s := by
    intro s
    unfold catD
    simp only [hC1]
    have hDAA : DAnsAny { v with time := v.time + 1 } ok h s =
        DAnsAny v ok h s := rfl
    have hDA : dAns { v with time := v.time + 1 } ok h s = dAns v ok h s := rfl
    simp only [hDAA, hDA]
    split_ifs with hA
    · obtain ⟨⟨k, hm, -, -, -, he⟩, -⟩ := dAns_spec v ok h s hA
      have := hdr _ hm
      show min2 (max2 (dAns v ok h s + 1) (v.time + 1)) _ = _
      rw [max2_tick _ _ (by rw [← he]; sh_omega)]
    · rfl
  have hCat : cat { v with time := v.time + 1 } L ok h = cat v L ok h := by
    unfold cat; simp only [hCatS, hCop, hCatD]; rfl
  have hRem : rem { v with time := v.time + 1 } L h = rem v L h := rfl
  unfold vh
  simp only [hVCop, hCat, hRem]
  rfl

end CoreSH
