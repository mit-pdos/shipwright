import Lib4.LogManager.Spec

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

macro "lmfomega" : tactic =>
  `(tactic| ((try unfold ProtocolDefinitions.SeqNum at *) <;> (try unfold Runtime.Time at *) <;> omega))

namespace LMFetch

open AbstractLogManager

variable {Private : Type}

abbrev Pfx := Nat × Nat

abbrev less : Order.T Pfx := Orders.NatNat

theorem less_iff (x y : Pfx) :
    less x y ↔ x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2) :=
  Iff.rfl

def LessEq (x y : Pfx) : Prop := less x y ∨ x = y

def clockOf (st : State Private) (id : NodeID) : Time :=
  if h : id ∈ st.extra.clocks then st.extra.clocks.get id h else 0

def FetchActive (st : State Private) (asker holder : NodeID) : Prop :=
  st.stable = true ∧ (∃ n, HonestNode st.nodes asker n) ∧
    (∃ n, HonestNode st.nodes holder n)

def StableDue (st : State Private) (asker : NodeID) (num : SeqNum) : Prop :=
  ∃ T L, num < L ∧ st.extra.stablereach (asker, L) = some T

noncomputable def stableDueMin (st : State Private) (asker : NodeID)
    (num : SeqNum) (h : StableDue st asker num) : Time :=
  Nat.find h

def nodeOf (st : State Private) (id : NodeID) : Node := st.nodes[id]!.get!
def lowOf (st : State Private) (holder : NodeID) : SeqNum := (nodeOf st holder).ledger.low
def frOf (st : State Private) (asker holder : NodeID) (num : SeqNum) : Option Time :=
  st.extra.fetchreach (asker, holder, num)
def drOf (st : State Private) (asker holder : NodeID) (num : SeqNum) : Option Time :=
  if num ∈ (nodeOf st holder).fetched then
    st.extra.decreach (asker, num, (nodeOf st holder).fetched.get! num)
  else none
def MayOf (st : State Private) (asker holder : NodeID) : Prop :=
  MayAnswer (nodeOf st holder) st.extra.params asker (clockOf st holder)
def dueOf (st : State Private) (asker : NodeID) : Time :=
  (nodeOf st asker).sent + st.extra.params.duration + 1
def expiryOf (st : State Private) (asker holder : NodeID) : Time :=
  ((nodeOf st holder).answered.get! asker).2 + st.extra.params.duration + 1
def dueAtOf (st : State Private) (id : NodeID) (b : Time) : Nat :=
  (if clockOf st id > b + st.extra.params.duration then clockOf st id
    else b + st.extra.params.duration) + st.delay

noncomputable def fkey (st : State Private) (asker holder : NodeID) (num : SeqNum) : Pfx :=
  if num < lowOf st holder then
    if h : StableDue st asker num then (1, stableDueMin st asker num h + 1 - st.time)
    else if MayOf st asker holder then
      match frOf st asker holder num with
      | some T => (2, T + 1 - st.time)
      | none => (3, dueAtOf st asker (nodeOf st asker).sent + 1 - st.time)
    else (4, dueAtOf st holder ((nodeOf st holder).answered.get! asker).2 + 1 - st.time)
  else
    match drOf st asker holder num with
    | some T => (5, T + 1 - st.time)
    | none =>
      match frOf st asker holder num with
      | some T => (6, T + 1 - st.time)
      | none => (7, dueAtOf st asker (nodeOf st asker).sent + 1 - st.time)

noncomputable def fetchMeasure (st : State Private) (asker holder : NodeID)
    (num : SeqNum) : Pfx × EnumeratedNetwork.Task :=
  if FetchActive st asker holder then (fkey st asker holder num, .tickF)
  else ((0, 0), .stabilizeF)

theorem fetchMeasure_active (st : State Private) (asker holder : NodeID) (num : SeqNum)
    (hA : FetchActive st asker holder) :
    fetchMeasure st asker holder num = (fkey st asker holder num, .tickF) := by
  unfold fetchMeasure; rw [if_pos hA]

theorem stableDueMin_spec (st : State Private) (asker : NodeID) (num : SeqNum)
    (h : StableDue st asker num) :
    ∃ L, num < L ∧ st.extra.stablereach (asker, L) = some (stableDueMin st asker num h) :=
  Nat.find_spec h

theorem stableDueMin_le (st : State Private) (asker : NodeID) (num : SeqNum)
    (h : StableDue st asker num) (T L : Time) (hL : num < L)
    (hT : st.extra.stablereach (asker, L) = some T) :
    stableDueMin st asker num h ≤ T :=
  Nat.find_min' h ⟨L, hL, hT⟩

theorem sub_tick (x t : Nat) (h : t ≤ x) : x + 1 - (t + 1) < x + 1 - t := by omega

theorem le_dueAtOf (st : State Private) (id : NodeID) (b : Time) :
    clockOf st id + st.delay ≤ dueAtOf st id b := by
  unfold dueAtOf; split_ifs <;> lmfomega

structure TickFacts (st : State Private) (asker holder : NodeID) (num : SeqNum) :
    Prop where
  sr : ∀ L T, st.extra.stablereach (asker, L) = some T → st.time ≤ T
  fr : ∀ T, frOf st asker holder num = some T → st.time ≤ T
  dr : ∀ T, drOf st asker holder num = some T → st.time ≤ T
  clockA : st.time ≤ clockOf st asker + st.delay
  clockH : st.time ≤ clockOf st holder + st.delay

theorem fkey_tick_lt (st : State Private) (asker holder : NodeID) (num : SeqNum)
    (hf : TickFacts st asker holder num) :
    less (fkey { st with time := st.time + 1 } asker holder num)
      (fkey st asker holder num) := by
  have e1 : lowOf { st with time := st.time + 1 } holder = lowOf st holder := rfl
  have e2 : frOf { st with time := st.time + 1 } asker holder num =
    frOf st asker holder num := rfl
  have e3 : drOf { st with time := st.time + 1 } asker holder num =
    drOf st asker holder num := rfl
  have e4 : MayOf { st with time := st.time + 1 } asker holder = MayOf st asker holder := rfl
  have e9 : ∀ id b, dueAtOf { st with time := st.time + 1 } id b = dueAtOf st id b :=
    fun _ _ => rfl
  have e10 : ∀ id, nodeOf { st with time := st.time + 1 } id = nodeOf st id := fun _ => rfl
  have hc1 := (hf.clockA).trans (le_dueAtOf st asker (nodeOf st asker).sent)
  have hc2 := (hf.clockH).trans
    (le_dueAtOf st holder ((nodeOf st holder).answered.get! asker).2)
  unfold fkey
  rw [e1, e2, e3, e4]
  simp only [e9, e10]
  rw [less_iff]
  by_cases h1 : num < lowOf st holder
  · rw [if_pos h1, if_pos h1]
    by_cases h2 : StableDue st asker num
    · have h2' : StableDue { st with time := st.time + 1 } asker num := h2
      rw [dif_pos h2, dif_pos h2']
      have hm : stableDueMin { st with time := st.time + 1 } asker num h2' =
          stableDueMin st asker num h2 := rfl
      obtain ⟨L, -, hL⟩ := stableDueMin_spec st asker num h2
      have := hf.sr _ _ hL
      simp only [hm, true_and, Nat.lt_irrefl, false_or]; exact sub_tick _ _ this
    · have h2' : ¬ StableDue { st with time := st.time + 1 } asker num := h2
      rw [dif_neg h2, dif_neg h2']
      by_cases h3 : MayOf st asker holder
      · rw [if_pos h3, if_pos h3]
        rcases hfr : frOf st asker holder num with _ | T
        · simp only [true_and, Nat.lt_irrefl, false_or]; exact sub_tick _ _ (by assumption)
        · have := hf.fr T hfr
          simp only [true_and, Nat.lt_irrefl, false_or]; exact sub_tick _ _ (by assumption)
      · rw [if_neg h3, if_neg h3]
        simp only [true_and, Nat.lt_irrefl, false_or]; exact sub_tick _ _ (by assumption)
  · rw [if_neg h1, if_neg h1]
    rcases hdr : drOf st asker holder num with _ | T
    · rcases hfr : frOf st asker holder num with _ | T
      · simp only [true_and, Nat.lt_irrefl, false_or]; exact sub_tick _ _ (by assumption)
      · have := hf.fr T hfr
        simp only [true_and, Nat.lt_irrefl, false_or]; exact sub_tick _ _ (by assumption)
    · have := hf.dr T hdr
      simp only [true_and, Nat.lt_irrefl, false_or]; exact sub_tick _ _ (by assumption)

structure StepFacts (st st' : State Private) (asker holder : NodeID) (num : SeqNum)
    (Dlv : Prop) : Prop where
  time : st'.time = st.time
  delay : st'.delay = st.delay
  params : st'.extra.params = st.extra.params
  low : lowOf st holder ≤ lowOf st' holder
  fetched : num ∈ (nodeOf st holder).fetched → num ≥ lowOf st' holder →
    num ∈ (nodeOf st' holder).fetched ∧
      (nodeOf st' holder).fetched.get! num = (nodeOf st holder).fetched.get! num
  clockH : clockOf st holder ≤ clockOf st' holder
  sr : num < lowOf st holder → ∀ L T, num < L →
    st.extra.stablereach (asker, L) = some T →
    ∃ T', T' ≤ T ∧ st'.extra.stablereach (asker, L) = some T'
  ans : num < lowOf st holder → ¬ StableDue st' asker num →
    (asker ∈ (nodeOf st' holder).answered ↔ asker ∈ (nodeOf st holder).answered) ∧
      (nodeOf st' holder).answered.get! asker = (nodeOf st holder).answered.get! asker
  fr : ∀ T, frOf st asker holder num = some T →
    (∃ T', T' ≤ T ∧ frOf st' asker holder num = some T') ∨ Dlv
  dlvHi : Dlv → num ≥ lowOf st' holder → (drOf st' asker holder num).isSome = true
  dlvLo : Dlv → num < lowOf st holder → MayOf st asker holder → StableDue st' asker num
  dr : num ≥ lowOf st' holder → ∀ T, drOf st asker holder num = some T →
    ∃ T', T' ≤ T ∧ drOf st' asker holder num = some T'
  timer : frOf st asker holder num = none → frOf st' asker holder num = none →
    (nodeOf st' asker).sent = (nodeOf st asker).sent ∧
    (clockOf st' asker = clockOf st asker ∨
      (clockOf st asker < clockOf st' asker ∧ clockOf st' asker < dueOf st asker))

theorem mayOf_mono {st st' : State Private} {asker holder : NodeID} {num : SeqNum}
    {Dlv : Prop} (hf : StepFacts st st' asker holder num Dlv)
    (ha : (asker ∈ (nodeOf st' holder).answered ↔ asker ∈ (nodeOf st holder).answered) ∧
      (nodeOf st' holder).answered.get! asker = (nodeOf st holder).answered.get! asker)
    (h : MayOf st asker holder) : MayOf st' asker holder := by
  unfold MayOf MayAnswer at *
  rw [hf.params, ha.2]
  have h1 := hf.low
  have h2 := hf.clockH
  unfold lowOf at h1
  rcases h with h | h | h
  · exact Or.inl (fun h' => h (ha.1.1 h'))
  · exact Or.inr (Or.inl (by lmfomega))
  · exact Or.inr (Or.inr (by lmfomega))

theorem not_mayOf_lt {st : State Private} {asker holder : NodeID}
    (h : ¬ MayOf st asker holder) : clockOf st holder < expiryOf st asker holder := by
  unfold MayOf MayAnswer at h
  unfold expiryOf
  lmfomega

theorem due_le (st st' : State Private) (id : NodeID) (b : Time)
    (hd : st'.delay = st.delay) (ht : st'.time = st.time)
    (hp : st'.extra.params = st.extra.params)
    (h : clockOf st' id = clockOf st id ∨
      (clockOf st id ≤ clockOf st' id ∧
        clockOf st' id < b + st.extra.params.duration + 1)) (k : Nat) :
    LessEq (k, dueAtOf st' id b + 1 - st'.time) (k, dueAtOf st id b + 1 - st.time) := by
  right
  have e : dueAtOf st' id b = dueAtOf st id b := by
    unfold dueAtOf
    rw [hd, hp]
    rcases h with h | ⟨h1, h2⟩
    · rw [h]
    · split_ifs <;> lmfomega
  rw [e, ht]

theorem dl_le (k : Nat) {T T' tm tm' : Nat} (h : T' ≤ T) (ht : tm' = tm) :
    LessEq (k, T' + 1 - tm') (k, T + 1 - tm) := by
  subst ht
  rcases Nat.lt_or_ge (T' + 1 - tm') (T + 1 - tm') with h2 | h2
  · left; right; exact ⟨rfl, h2⟩
  · right; have : T' + 1 - tm' = T + 1 - tm' := by omega
    rw [this]

theorem lt_pfx {a b x y : Nat} (h : a < b) : LessEq (a, x) (b, y) :=
  Or.inl (Or.inl h)

theorem measure_local_le (st st' : State Private) (asker holder : NodeID)
    (num : SeqNum) (Dlv : Prop) (hf : StepFacts st st' asker holder num Dlv) :
    LessEq (fkey st' asker holder num) (fkey st asker holder num) := by
  unfold fkey
  by_cases hl' : num < lowOf st' holder
  · rw [if_pos hl']
    by_cases hl : num < lowOf st holder
    · rw [if_pos hl]
      by_cases hs : StableDue st asker num
      · obtain ⟨L, hL, hT⟩ := stableDueMin_spec st asker num hs
        obtain ⟨T', hT', hT'e⟩ := hf.sr hl L _ hL hT
        have hs' : StableDue st' asker num := ⟨T', L, hL, hT'e⟩
        rw [dif_pos hs, dif_pos hs']
        exact dl_le 1 ((stableDueMin_le st' asker num hs' T' L hL hT'e).trans hT') hf.time
      · rw [dif_neg hs]
        by_cases hs' : StableDue st' asker num
        · rw [dif_pos hs']
          by_cases hm : MayOf st asker holder
          · rw [if_pos hm]
            rcases frOf st asker holder num with _ | T <;> exact lt_pfx (by decide)
          · rw [if_neg hm]; exact lt_pfx (by decide)
        · rw [dif_neg hs']
          have ha := hf.ans hl hs'
          by_cases hm : MayOf st asker holder
          · rw [if_pos hm, if_pos (mayOf_mono hf ha hm)]
            rcases hfr : frOf st asker holder num with _ | T
            · rcases hfr' : frOf st' asker holder num with _ | T'
              · obtain ⟨hsent, hc⟩ := hf.timer hfr hfr'
                simp only
                rw [hsent]
                refine due_le st st' asker _ hf.delay hf.time hf.params ?_ 3
                rcases hc with hc | ⟨h1, h2⟩
                · exact Or.inl hc
                · exact Or.inr ⟨Nat.le_of_lt h1, by unfold dueOf at h2; lmfomega⟩
              · exact lt_pfx (by decide)
            · rcases hf.fr T hfr with ⟨T', hT', hfr'⟩ | hd
              · rw [hfr']; exact dl_le 2 hT' hf.time
              · exact absurd (hf.dlvLo hd hl hm) hs'
          · rw [if_neg hm]
            by_cases hm' : MayOf st' asker holder
            · rw [if_pos hm']
              rcases frOf st' asker holder num with _ | T' <;> exact lt_pfx (by decide)
            · rw [if_neg hm']
              have he : expiryOf st' asker holder = expiryOf st asker holder := by
                unfold expiryOf; rw [ha.2, hf.params]
              rw [ha.2]
              refine due_le st st' holder _ hf.delay hf.time hf.params ?_ 4
              have h2 := not_mayOf_lt hm'
              rw [he] at h2; unfold expiryOf at h2
              exact Or.inr ⟨hf.clockH, h2⟩
    · rw [if_neg hl]
      have hlt : ∀ (x : Pfx), x.1 ≤ 4 → ∀ y : Pfx, 5 ≤ y.1 → LessEq x y :=
        fun x hx y hy => Or.inl (Or.inl (by omega))
      apply hlt
      · split_ifs <;> (try (rcases frOf st' asker holder num with _ | T <;> simp))
      · rcases drOf st asker holder num with _ | T
        · rcases frOf st asker holder num with _ | T <;> simp
        · simp
  · rw [if_neg hl']
    have hl : ¬ num < lowOf st holder := fun h => hl' (Nat.lt_of_lt_of_le h hf.low)
    rw [if_neg hl]
    have hge : num ≥ lowOf st' holder := Nat.le_of_not_lt hl'
    rcases hdr : drOf st asker holder num with _ | T
    · rcases hdr' : drOf st' asker holder num with _ | T'
      · rcases hfr : frOf st asker holder num with _ | T
        · rcases hfr' : frOf st' asker holder num with _ | T'
          · obtain ⟨hsent, hc⟩ := hf.timer hfr hfr'
            simp only
            rw [hsent]
            refine due_le st st' asker _ hf.delay hf.time hf.params ?_ 7
            rcases hc with hc | ⟨h1, h2⟩
            · exact Or.inl hc
            · exact Or.inr ⟨Nat.le_of_lt h1, by unfold dueOf at h2; lmfomega⟩
          · exact lt_pfx (by decide)
        · rcases hf.fr T hfr with ⟨T', hT', hfr'⟩ | hd
          · rw [hfr']; exact dl_le 6 hT' hf.time
          · have := hf.dlvHi hd hge
            rw [hdr'] at this; exact absurd this (by simp)
      · rcases frOf st asker holder num with _ | T <;> exact lt_pfx (by decide)
    · obtain ⟨T', hT', hdr'⟩ := hf.dr hge T hdr
      rw [hdr']; exact dl_le 5 hT' hf.time

end LMFetch
