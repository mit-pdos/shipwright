import Framework.Dafny.Seq

namespace Quorum

def supermajority (n : Nat) (k : Nat) : Bool :=
  k + k + k > n + n

def majority (n : Nat) (k : Nat) : Bool :=
  k + k > n

def superminority (n : Nat) (k : Nat) : Bool :=
  k + k + k > n

def smallestMajorityAt (n : Nat) (k : Nat) : Nat :=
  if h1 : n < k then
    k
  else if h2 : majority n k then
    k
  else
    smallestMajorityAt n (k+1)
termination_by n + 1 - k
decreasing_by omega

theorem majority_monotonic (n : Nat) (k : Nat) (k' : Nat) (h1 : k' ≥ k)
    (h2 : majority n k) : majority n k' := by
  simp only [majority, decide_eq_true_eq] at *
  omega

end Quorum

namespace Partition

abbrev T := List Bool

def count (part : T) : Nat :=
  part.count true

theorem count_nil : count [] = 0 := rfl

theorem count_cons (a : Bool) (l : T) :
    count (a :: l) = (if a then 1 else 0) + count l := by
  cases a <;> simp [count, Nat.add_comm]

theorem count_spec (part : T) : count part ≤ part.length := by
  induction part with
  | nil => simp [count_nil]
  | cons a l ih => rw [count_cons]; split <;> simp <;> omega

theorem set_ (part : T) (i : Nat) :
    (∀ h : i < part.length, ¬ part[i] → count part + 1 =
        count (part.set i true)) ∧
    (∀ h : i < part.length, part[i] → count part =
        count (part.set i false) + 1) := by
  induction part generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => cases a <;> simp [count_cons] <;> omega
    | succ j =>
      constructor
      · intro h hn
        have := (ih j).1 (by simpa using h) (by simpa using hn)
        simp [count_cons]; omega
      · intro h hn
        have := (ih j).2 (by simpa using h) (by simpa using hn)
        simp [count_cons]; omega

theorem count1 (part : T) :
    count part > 0 ↔ ∃ i : Nat, ∃ h : i < part.length, part[i] := by
  induction part with
  | nil => simp [count_nil]
  | cons a l ih =>
    rw [count_cons]
    constructor
    · intro h
      cases a
      · obtain ⟨i, hi, hv⟩ := ih.1 (by simpa using h)
        exact ⟨i + 1, by simpa using hi, by simpa using hv⟩
      · exact ⟨0, by simp, by simp⟩
    · rintro ⟨i, hi, hv⟩
      cases i with
      | zero => simp at hv; simp [hv]; omega
      | succ j =>
        have := ih.2 ⟨j, by simpa using hi, by simpa using hv⟩
        omega

def allN (n : Nat) : T :=
  List.replicate n true

theorem allN_spec (n : Nat) : (allN n).length = n := by
  simp [allN]

theorem allN_eq (n : Nat) : allN n = List.replicate n true := rfl

theorem count_all (part : T) :
    part = allN part.length ↔ count part = part.length := by
  rw [allN_eq]
  induction part with
  | nil => simp [count_nil]
  | cons a l ih =>
    have := count_spec l
    rw [count_cons]
    cases a <;> simp [List.replicate_succ, ih] <;> omega

def subOver (part1 : T) (part2 : T) : Bool :=
  part1.length = part2.length &&
  decide (∀ i : Nat, ∀ h : i < part1.length, part1[i] → part2[i]!)

def sub_ (part1 : T) (part2 : T) : Bool :=
  part1.length = part2.length &&
  subOver part1 part2

theorem sub_iff (a b : T) : sub_ a b = true ↔ a.length = b.length ∧
    ∀ i (h : i < a.length) (h' : i < b.length), a[i] = true → b[i] = true := by
  simp only [sub_, subOver, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hl, -, hs⟩
    refine ⟨hl, fun i h h' hi => ?_⟩
    have := hs i h hi
    simpa [getElem!_pos b i h'] using this
  · rintro ⟨hl, hs⟩
    refine ⟨hl, hl, fun i h hi => ?_⟩
    have h' : i < b.length := hl ▸ h
    simpa [getElem!_pos b i h'] using hs i h h' hi

theorem sub_cons (x y : Bool) (a b : T) :
    sub_ (x :: a) (y :: b) = true ↔ (x = true → y = true) ∧
      sub_ a b = true := by
  rw [sub_iff, sub_iff]
  constructor
  · rintro ⟨hl, hs⟩
    refine ⟨fun hx => ?_, by simpa using hl, fun i h h' hi => ?_⟩
    · have := hs 0 (by simp) (by simp) (by simpa using hx)
      simpa using this
    · have :=
          hs (i + 1) (by simpa using h) (by simpa using h') (by simpa using hi)
      simpa using this
  · rintro ⟨hxy, hl, hs⟩
    refine ⟨by simpa using hl, fun i h h' hi => ?_⟩
    cases i with
    | zero => simpa using hxy (by simpa using hi)
    | succ j => simpa using hs j (by simpa using h) (by simpa using h')
                 (by simpa using hi)

theorem sub_length {a b : T} (h : sub_ a b = true) : a.length = b.length :=
  ((sub_iff a b).1 h).1

theorem sub_allN (part : T) : sub_ part (allN part.length) := by
  rw [allN_eq, sub_iff]
  exact ⟨by simp, fun _ _ _ _ => by simp⟩

theorem less_eq (part1 : T) (part2 : T) (h : sub_ part1 part2) :
    count part1 ≤ count part2 := by
  induction part1 generalizing part2 with
  | nil => simp [count_nil]
  | cons x a ih =>
    cases part2 with
    | nil => simpa using sub_length h
    | cons y b =>
      obtain ⟨hxy, hs⟩ := (sub_cons x y a b).1 h
      have := ih b hs
      rw [count_cons, count_cons]
      cases x <;> cases y <;> simp at hxy ⊢ <;> omega

theorem less (part1 : T) (part2 : T) (h1 : sub_ part1 part2)
    (h2 : part1 ≠ part2) : count part1 < count part2 := by
  induction part1 generalizing part2 with
  | nil =>
    cases part2 with
    | nil => exact absurd rfl h2
    | cons y b => simpa using sub_length h1
  | cons x a ih =>
    cases part2 with
    | nil => simpa using sub_length h1
    | cons y b =>
      obtain ⟨hxy, hs⟩ := (sub_cons x y a b).1 h1
      have hle := less_eq a b hs
      rw [count_cons, count_cons]
      by_cases hab : a = b
      · subst hab
        cases x <;> cases y <;> simp at hxy h2 ⊢
      · have := ih b hs hab
        cases x <;> cases y <;> simp at hxy ⊢ <;> omega

def compl_ (partsub : T) (part : T) : T :=
  if h : sub_ partsub part then
    Dafny.Seq.gen part.length (fun i : Fin part.length =>
      !(partsub[i.val]'(by
        have := i.isLt
        simp only [sub_, Bool.and_eq_true, decide_eq_true_eq] at h
        omega)) && part[i.val])
  else
    []

theorem compl_eq {partsub part : T} (h : sub_ partsub part = true) :
    compl_ partsub part = List.zipWith (fun a b => !a && b) partsub part := by
  have hl := sub_length h
  rw [compl_]
  simp only [h, ↓reduceDIte]
  apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2
    simp

theorem sub_zipWith_compl {a b : T} (hl : a.length = b.length) :
    sub_ (List.zipWith (fun x y => !x && y) a b) b = true := by
  rw [sub_iff]
  refine ⟨by simp [hl], fun i h h' hi => ?_⟩
  simp at hi
  exact hi.2

theorem count_zipWith_compl {a b : T} (h : sub_ a b = true) :
    count a + count (List.zipWith (fun x y => !x && y) a b) = count b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp [count_nil]
    | cons y b => simpa using sub_length h
  | cons x a ih =>
    cases b with
    | nil => simpa using sub_length h
    | cons y b =>
      obtain ⟨hxy, hs⟩ := (sub_cons x y a b).1 h
      have := ih hs
      simp only [List.zipWith_cons_cons, count_cons]
      cases x <;> cases y <;> simp at hxy ⊢ <;> omega

theorem compl_spec (partsub : T) (part : T) :
    (sub_ partsub part → (compl_ partsub part).length = part.length) ∧
    (sub_ partsub part → sub_ (compl_ partsub part) part) := by
  constructor
  · intro h
    rw [compl_eq h]
    simp [sub_length h]
  · intro h
    rw [compl_eq h]
    exact sub_zipWith_compl (sub_length h)

theorem negate (partsub : T) (part : T) (h : sub_ partsub part) :
    sub_ (compl_ partsub part) part ∧
    count partsub + count (compl_ partsub part) = count part := by
  refine ⟨(compl_spec partsub part).2 h, ?_⟩
  rw [compl_eq h]
  exact count_zipWith_compl h

def noneN (n : Nat) : T :=
  List.replicate n false

theorem noneN_spec (n : Nat) : (noneN n).length = n := by
  simp [noneN]

theorem noneN_eq (n : Nat) : noneN n = List.replicate n false := rfl

theorem count_none (part : T) : part = noneN part.length ↔ count part = 0 := by
  rw [noneN_eq]
  induction part with
  | nil => simp [count_nil]
  | cons a l ih =>
    rw [count_cons, List.length_cons, List.replicate_succ, List.cons.injEq]
    cases a
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, true_and]
      exact ih
    · simp

def and_ (part1 : T) (part2 : T) : T :=
  if h : part1.length = part2.length then
    Dafny.Seq.gen part1.length (fun i : Fin part1.length =>
      part1[i.val] && part2[i.val]'(by have := i.isLt; omega))
  else
    []

theorem and_eq {part1 part2 : T} (h : part1.length = part2.length) :
    and_ part1 part2 = List.zipWith (· && ·) part1 part2 := by
  rw [and_]
  simp only [h, ↓reduceDIte]
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    simp

theorem and_spec (part1 : T) (part2 : T) :
    (part1.length = part2.length → (and_ part1 part2).length = part1.length) ∧
    (part1.length = part2.length → sub_ (and_ part1 part2) part1) ∧
    (part1.length = part2.length → sub_ (and_ part1 part2) part2) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [and_eq h]; simp [h]
  · rw [and_eq h, sub_iff]
    refine ⟨by simp [h], fun i h1 h2 hi => ?_⟩
    simp at hi
    exact hi.1
  · rw [and_eq h, sub_iff]
    refine ⟨by simp [h], fun i h1 h2 hi => ?_⟩
    simp at hi
    exact hi.2

theorem and_sub (part1 : T) (part2 : T) (h : part1.length = part2.length) :
    sub_ (and_ part1 part2) part1 ∧ sub_ (and_ part1 part2) part2 :=
  ⟨(and_spec part1 part2).2.1 h, (and_spec part1 part2).2.2 h⟩

theorem sub_trans {a b c : T} (h1 : sub_ a b = true) (h2 : sub_ b c = true) :
    sub_ a c = true := by
  rw [sub_iff] at *
  refine ⟨h1.1.trans h2.1, fun i h h' hi => ?_⟩
  have hb : i < b.length := h1.1 ▸ h
  exact h2.2 i hb h' (h1.2 i h hb hi)

theorem count_four {p1 p2 p : T} (h1 : sub_ p1 p = true)
    (h2 : sub_ p2 p = true) : count p = count (List.zipWith (· && ·) p1 p2) +
      count (List.zipWith (· && ·) (List.zipWith (fun x y => !x && y) p1 p)
        (List.zipWith (fun x y => !x && y) p2 p)) + count
        (List.zipWith (fun x y => !x && y) (List.zipWith (· && ·) p1 p2) p1) +
      count (List.zipWith (fun x y => !x && y)
          (List.zipWith (· && ·) p1 p2) p2) := by
  induction p generalizing p1 p2 with
  | nil =>
    cases p1 with
    | nil => cases p2 with
      | nil => simp [count_nil]
      | cons _ _ => simpa using sub_length h2
    | cons _ _ => simpa using sub_length h1
  | cons z p ih =>
    cases p1 with
    | nil => simpa using sub_length h1
    | cons x a =>
      cases p2 with
      | nil => simpa using sub_length h2
      | cons y b =>
        obtain ⟨hxz, hs1⟩ := (sub_cons x z a p).1 h1
        obtain ⟨hyz, hs2⟩ := (sub_cons y z b p).1 h2
        have := ih hs1 hs2
        simp only [List.zipWith_cons_cons, count_cons]
        cases x <;> cases y <;> cases z <;> simp at hxz hyz ⊢ <;> omega

theorem multiply (part1 : T) (part2 : T) (part : T) (h1 : sub_ part1 part)
    (h2 : sub_ part2 part) : sub_ (and_ part1 part2) part ∧
    sub_ (and_ (compl_ part1 part) (compl_ part2 part)) part ∧
    count part1 = count (and_ part1 part2) +
      count (compl_ (and_ part1 part2) part1) ∧
    count part2 = count (and_ part1 part2) +
      count (compl_ (and_ part1 part2) part2) ∧
    count part = count (and_ part1 part2) +
      count (and_ (compl_ part1 part) (compl_ part2 part)) +
      count (compl_ (and_ part1 part2) part1) +
        count (compl_ (and_ part1 part2) part2) := by
  have hl1 := sub_length h1
  have hl2 := sub_length h2
  have h12 : part1.length = part2.length := by omega
  have hA1 := (and_sub part1 part2 h12).1
  have hA2 := (and_sub part1 part2 h12).2
  have hC1 := (compl_spec part1 part).2 h1
  have hC2 := (compl_spec part2 part).2 h2
  have hC12 : (compl_ part1 part).length = (compl_ part2 part).length := by
    rw [(compl_spec part1 part).1 h1, (compl_spec part2 part).1 h2]
  refine ⟨?_, sub_trans (and_sub _ _ hC12).1 hC1, (negate _ _ hA1).2.symm,
    (negate _ _ hA2).2.symm, ?_⟩
  · exact sub_trans hA1 h1
  · rw [compl_eq hA1, compl_eq hA2, and_eq hC12, compl_eq h1,
        compl_eq h2, and_eq h12]
    exact count_four h1 h2

end Partition
