import Framework.NoPanic

namespace SlotRuns

abbrev Run := Nat × Nat

def Good (p : Nat → Prop) (r : Run) : Prop :=
  r.1 < r.2 ∧ ∀ s, r.1 ≤ s → s < r.2 → p s

def Covered (p : Nat → Prop) (runs : List Run) : Prop :=
  ∀ r ∈ runs, Good p r

theorem covered_nil (p : Nat → Prop) : Covered p [] := by
  intro r hr; simp at hr

theorem covered_mono {p q : Nat → Prop} (h : ∀ s, p s → q s) {runs : List Run}
    (hc : Covered p runs) : Covered q runs :=
  fun r hr => ⟨(hc r hr).1, fun s h1 h2 => h s ((hc r hr).2 s h1 h2)⟩

theorem covered_cons {p : Nat → Prop} {r : Run} {runs : List Run} :
    Covered p (r :: runs) ↔ Good p r ∧ Covered p runs := by
  constructor
  · intro h
    exact ⟨h r (List.mem_cons_self ..), fun r' hr' => h r' (List.mem_cons_of_mem _ hr')⟩
  · rintro ⟨h1, h2⟩ r' hr'
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact h1
    · exact h2 r' hr'

theorem covered_take {p : Nat → Prop} {runs : List Run} (n : Nat)
    (h : Covered p runs) : Covered p (runs.take n) :=
  fun r hr => h r (List.mem_of_mem_take hr)

theorem covered_none {p : Nat → Prop} (hp : ∀ s, ¬ p s) {runs : List Run}
    (h : Covered p runs) : runs = [] := by
  cases runs with
  | nil => rfl
  | cons r t =>
    have hr := h r (List.mem_cons_self ..)
    exact absurd (hr.2 r.1 (Nat.le_refl _) hr.1) (hp _)

theorem good_of {p : Nat → Prop} {lo hi : Nat} (hlt : lo < hi)
    (h : ∀ s, lo ≤ s → s < hi → p s) : Good p (lo, hi) := ⟨hlt, h⟩

def cap : Nat := 16

def insert (a : Nat) : List Run → List Run
  | [] => [(a, a + 1)]
  | (lo, hi) :: t =>
    if hi < a then (a, a + 1) :: (lo, hi) :: t
    else if a = hi then (lo, a + 1) :: t
    else if lo ≤ a then (lo, hi) :: t
    else if a + 1 = lo then
      match t with
      | (lo2, hi2) :: t2 => if hi2 = a then (lo2, hi) :: t2 else (a, hi) :: t
      | [] => [(a, hi)]
    else (lo, hi) :: insert a t

theorem covered_insert {p : Nat → Prop} (a : Nat) (ha : p a) :
    ∀ (runs : List Run), Covered p runs → Covered p (insert a runs)
  | [], _ => by
    rw [insert, covered_cons]
    refine ⟨good_of (by omega) fun s h1 h2 => ?_, covered_nil p⟩
    have : s = a := by omega
    rw [this]; exact ha
  | (lo, hi) :: t, hc => by
    rw [covered_cons] at hc
    obtain ⟨⟨hlt0, h0⟩, ht⟩ := hc
    simp only at h0 hlt0
    unfold insert
    split
    · refine covered_cons.mpr ⟨good_of (by omega) fun s h1 h2 => ?_,
        covered_cons.mpr ⟨⟨hlt0, h0⟩, ht⟩⟩
      have : s = a := by omega
      rw [this]; exact ha
    split
    · refine covered_cons.mpr ⟨good_of (by omega) fun s h1 h2 => ?_, ht⟩
      by_cases hs : s = a
      · rw [hs]; exact ha
      · exact h0 s h1 (by omega)
    split
    · exact covered_cons.mpr ⟨⟨hlt0, h0⟩, ht⟩
    split
    · next hlo =>
      split
      · next lo2 hi2 t2 =>
        rw [covered_cons] at ht
        obtain ⟨⟨hlt2, h2⟩, ht2⟩ := ht
        simp only at h2 hlt2
        split
        · next hh =>
          refine covered_cons.mpr ⟨good_of (by omega) fun s h1 h3 => ?_, ht2⟩
          by_cases hs1 : s < hi2
          · exact h2 s h1 hs1
          · by_cases hs : s = a
            · rw [hs]; exact ha
            · exact h0 s (by omega) h3
        · refine covered_cons.mpr ⟨good_of (by omega) fun s h1 h3 => ?_,
            covered_cons.mpr ⟨⟨hlt2, h2⟩, ht2⟩⟩
          by_cases hs : s = a
          · rw [hs]; exact ha
          · exact h0 s (by omega) h3
      · refine covered_cons.mpr ⟨good_of (by omega) fun s h1 h3 => ?_, covered_nil p⟩
        by_cases hs : s = a
        · rw [hs]; exact ha
        · exact h0 s (by omega) h3
    · exact covered_cons.mpr ⟨⟨hlt0, h0⟩, covered_insert a ha t ht⟩

def insertCap (a : Nat) (runs : List Run) : List Run :=
  (insert a runs).take cap

theorem covered_insertCap {p : Nat → Prop} (a : Nat) (ha : p a)
    {runs : List Run} (h : Covered p runs) : Covered p (insertCap a runs) :=
  covered_take _ (covered_insert a ha runs h)

def clipRun (num : Nat) (r : Run) : Option Run :=
  let lo := if r.1 < num then num else r.1
  if lo < r.2 then some (lo, r.2) else none

def clip (num : Nat) (runs : List Run) : List Run :=
  runs.filterMap (clipRun num)

theorem covered_clip {p : Nat → Prop} (num : Nat) {runs : List Run}
    (h : Covered p runs) : Covered (fun s => p s ∧ s ≥ num) (clip num runs) := by
  intro r hr
  unfold clip at hr
  rcases List.mem_filterMap.mp hr with ⟨r0, hr0, he⟩
  unfold clipRun at he
  by_cases hc : (if r0.1 < num then num else r0.1) < r0.2
  · simp only [hc, ↓reduceIte] at he
    cases he
    refine ⟨hc, fun s h1 h2 => ?_⟩
    simp only at h1 h2
    exact ⟨(h r0 hr0).2 s (by split at h1 <;> omega) h2, by split at h1 <;> omega⟩
  · simp only [hc, ↓reduceIte] at he
    cases he

def endAt (runs : List Run) (s : Nat) : Option Nat :=
  match runs with
  | [] => none
  | (lo, hi) :: t => if lo ≤ s ∧ s < hi then some hi else endAt t s

theorem endAt_spec {p : Nat → Prop} :
    ∀ {runs : List Run} {s b : Nat}, Covered p runs → endAt runs s = some b →
      s < b ∧ ∀ t, s ≤ t → t < b → p t
  | [], _, _, _, he => by simp [endAt] at he
  | (lo, hi) :: t, s, b, hc, he => by
    rw [covered_cons] at hc
    rw [endAt] at he
    split at he
    · next h =>
      cases he
      exact ⟨h.2, fun u h1 h2 => hc.1.2 u (by simp only; omega) h2⟩
    · exact endAt_spec hc.2 he

end SlotRuns
