import Lib4.Core.Window.Heartbeat

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum ViewValue ViewProof ValueCertificate Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace CoreSH

variable {P2 Nonce : Type}

structure View (P2 : Type) where
  ex : AbstractCore.ExtraState P2
  nd : NodeID → AbstractCore.Node
  alive : NodeID → Bool
  size : Nat
  time : Time
  delay : Time

def max2 (a b : Nat) : Nat := if a > b then a else b

def min2 (a b : Nat) : Nat := if a < b then a else b

noncomputable def gMin (xs : Finset Nat) : Nat :=
  if xs = ∅ then 0
  else if h : ∃ x, x ∈ xs ∧ ∀ y, y ∈ xs → x ≤ y then Classical.choose h
  else 0

theorem gMin_spec (xs : Finset Nat) : (xs = ∅ → gMin xs = 0) ∧
    (xs ≠ ∅ → gMin xs ∈ xs ∧ ∀ y, y ∈ xs → gMin xs ≤ y) := by
  refine ⟨fun h => by simp [gMin, h], fun h => ?_⟩
  have hne : xs.Nonempty := Finset.nonempty_iff_ne_empty.mpr h
  have hl : ∃ x, x ∈ xs ∧ ∀ y, y ∈ xs → x ≤ y :=
    ⟨xs.min' hne, xs.min'_mem hne, fun y hy => xs.min'_le y hy⟩
  unfold gMin
  simp only [h, hl, ↓reduceIte, ↓reduceDIte]
  exact Classical.choose_spec hl

theorem max2_eq (a b : Nat) : max2 a b = max a b := by
  simp only [max2]; split <;> omega

theorem min2_eq (a b : Nat) : min2 a b = min a b := by
  simp only [min2]; split <;> omega

theorem gMin_ge (xs : Finset Nat) (t : Nat) (hne : xs ≠ ∅)
    (h : ∀ y, y ∈ xs → t ≤ y) : t ≤ gMin xs :=
  h _ ((gMin_spec xs).2 hne).1

theorem max_image_ge {α : Type} [DecidableEq α] (s : Finset α)
    (f : α → Nat) (t : Nat) :
    ∀ y, y ∈ s.image (fun a => max2 (f a) t) → t ≤ y := by
  intro y hy
  simp only [Finset.mem_image] at hy
  obtain ⟨a, -, rfl⟩ := hy
  simp only [max2]; split <;> omega

theorem gMin_mono (xs ys : Finset Nat) (h1 : xs ≠ ∅)
    (h2 : ∀ x, x ∈ xs → ∃ y, y ∈ ys ∧ y ≤ x) : ys ≠ ∅ ∧ gMin ys ≤ gMin xs := by
  obtain ⟨hxm, hxl⟩ := (gMin_spec xs).2 h1
  obtain ⟨y, hy, hyx⟩ := h2 _ hxm
  have hne : ys ≠ ∅ := by rintro rfl; simp at hy
  exact ⟨hne, le_trans (((gMin_spec ys).2 hne).2 y hy) hyx⟩

def period (v : View P2) : SeqNum := v.ex.params.period

def gp (v : View P2) : Nat := v.ex.params.duration + 2 * v.delay + 3

def cm (v : View P2) : Nat := v.ex.params.duration + 2 * v.delay + 3

def cf (v : View P2) : Nat := gp v + cm v + 1

def askmax (v : View P2) : Nat := gp v + cm v + period v * cf v + 1

def tshmax (v : View P2) : Nat :=
  v.ex.params.duration + 2 * v.delay + 3 + askmax v

def dueBound (v : View P2) (x : NodeID) : Nat :=
  CoreWindow.dueBoundOf v.ex.clocks x (v.nd x).sent v.ex.params.duration v.delay

def rLo (v : View P2) (L : NodeID) : Nat := (v.nd L).ledger.low

def rb (v : View P2) (L : NodeID) : Nat := rLo v L + period v

def cop (v : View P2) (L h : NodeID) : Nat :=
  let k := (L, h, rb v L)
  max2 (if Dafny.IMap.Mem v.ex.ckreach k then (v.ex.ckreach k).get! + 1
    else dueBound v L + v.delay + 2) v.time

def vCop (v : View P2) (L h : NodeID) : Nat :=
  let k := (h, L, rb v L)
  max2 (if Dafny.IMap.Mem v.ex.ckreach k then (v.ex.ckreach k).get! + 1
    else dueBound v h + v.delay + 2) v.time

def AnsAny (v : View P2) (L : NodeID) (th : Nat) : Prop :=
  ∃ x : Nat, x ≥ th ∧ Dafny.IMap.Mem v.ex.stablereach (L, x)

def AnsIs (v : View P2) (L : NodeID) (th w : Nat) : Prop :=
  let sr := v.ex.stablereach
  (∃ x : Nat, x ≥ th ∧ Dafny.IMap.Mem sr (L, x) ∧ (sr (L, x)).get! = w) ∧
  (∀ x : Nat, x ≥ th ∧ Dafny.IMap.Mem sr (L, x) → w ≤ (sr (L, x)).get!)

noncomputable def ans (v : View P2) (L : NodeID) (th : Nat) : Nat :=
  if AnsAny v L th then
    if h : ∃ w : Nat, AnsIs v L th w then Classical.choose h else 0
  else
    0

def rLh (v : View P2) (L h : NodeID) : Nat :=
  let a := (v.nd h).answered
  if L ∈ a ∧ (a.get! L).1 ≥ (v.nd h).ledger.low then
    (a.get! L).2 + v.ex.params.duration + v.delay + 2
  else 0

noncomputable def fAsks (v : View P2) (L h : NodeID) : Finset Nat :=
  let fr := v.ex.fetchreach
  ((Finset.range (v.nd h).ledger.low).filter
      (fun s => Dafny.IMap.Mem fr (L, h, s))).image
    (fun s => max2 ((fr (L, h, s)).get! + 1) v.time)

def LAsks (v : View P2) (L : NodeID) : Prop :=
  let ml := v.nd L
  ml.held.size > 0 ∨ ml.ledger.hi > ml.ledger.exec

noncomputable def nextAskA (v : View P2) (L : NodeID) (g : Nat) : Nat :=
  let xl := (v.nd L).ledger
  let rest := if xl.exec < rb v L then rb v L - xl.exec else 0
  (if LAsks v L then dueBound v L + v.delay + 2 else g + cm v) + rest * cf v

noncomputable def askX (v : View P2) (L : NodeID) (g : Nat) (h : NodeID) :
    Nat :=
  let xl := (v.nd L).ledger
  let nxt := if xl.exec ≥ rb v L then cop v L h else nextAskA v L g
  let fa := fAsks v L h
  if fa ≠ ∅ then min2 (gMin fa) nxt else nxt

noncomputable def ts (v : View P2) (L : NodeID) (g : Nat) (h : NodeID) : Nat :=
  max2 (askX v L g h) (rLh v L h + askmax v) + v.delay + 1

def cands (v : View P2) (th : Nat) : Finset NodeID :=
  (Finset.range v.size).filter (fun h =>
    v.alive h = true ∧ (v.nd h).ledger.low ≥ th)

noncomputable def tSs (v : View P2) (L : NodeID) (g : Nat) (th : Nat) :
    Finset Nat :=
  (cands v th).image (fun h => ts v L g h)

noncomputable def tsh (v : View P2) (L : NodeID) (g : Nat) (th : Nat) : Nat :=
  let c := gMin (tSs v L g th)
  if AnsAny v L th then min2 (max2 (ans v L th + 1) v.time) c else c

theorem dueBound_in (v : View P2) (x : NodeID)
    (hc : x ∈ v.ex.clocks) (hcf : v.time ≤ v.ex.clocks.get! x + v.delay + 1)
    (hcl : v.ex.clocks.get! x ≤ v.time) (hs : (v.nd x).sent ≤ v.time) :
    v.time ≤ dueBound v x + 1 ∧
    dueBound v x ≤ v.time + v.ex.params.duration + v.delay :=
  CoreWindow.dueBoundOf_in _ _ _ _ _ _ hc hcf hcl hs

theorem cop_in (v : View P2) (L h : NodeID)
    (hd : v.time ≤ dueBound v L + 1 ∧
      dueBound v L ≤ v.time + v.ex.params.duration + v.delay)
    (hk : Dafny.IMap.Mem v.ex.ckreach (L, h, rb v L) →
      (v.ex.ckreach (L, h, rb v L)).get! ≤ v.time + v.delay) :
    v.time ≤ cop v L h ∧ cop v L h ≤ v.time + cm v := by
  simp only [cop, max2, cm]
  unfold Time at *
  split_ifs <;> simp_all <;> omega

theorem vCop_in (v : View P2) (L h : NodeID)
    (hd : v.time ≤ dueBound v h + 1 ∧
      dueBound v h ≤ v.time + v.ex.params.duration + v.delay)
    (hk : Dafny.IMap.Mem v.ex.ckreach (h, L, rb v L) →
      (v.ex.ckreach (h, L, rb v L)).get! ≤ v.time + v.delay) :
    v.time ≤ vCop v L h ∧ vCop v L h ≤ v.time + cm v := by
  simp only [vCop, max2, cm]
  unfold Time at *
  split_ifs <;> simp_all <;> omega

theorem nextAskA_in (v : View P2) (L : NodeID) (g : Nat)
    (hx : rLo v L ≤ (v.nd L).ledger.exec)
    (hd : v.time ≤ dueBound v L + 1 ∧
      dueBound v L ≤ v.time + v.ex.params.duration + v.delay)
    (hN : v.time ≤ g ∧ g ≤ v.time + gp v) :
    v.time ≤ nextAskA v L g ∧ nextAskA v L g + 1 ≤ v.time + askmax v := by
  have hr : (if (v.nd L).ledger.exec < rb v L then
      rb v L - (v.nd L).ledger.exec else 0) ≤ period v := by
    by_cases hc : (v.nd L).ledger.exec < rb v L <;>
      simp only [hc, ↓reduceIte] <;> simp only [rb] at hc ⊢ <;> omega
  have hm := Nat.mul_le_mul_right (cf v) hr
  simp only [nextAskA, askmax, cm, gp] at *
  unfold Time at *
  split_ifs at hm ⊢ <;> omega

theorem askX_in (v : View P2) (L : NodeID) (g : Nat) (h : NodeID)
    (hc : v.time ≤ cop v L h ∧ cop v L h ≤ v.time + cm v)
    (hA : v.time ≤ nextAskA v L g ∧ nextAskA v L g + 1 ≤ v.time + askmax v) :
    v.time ≤ askX v L g h ∧ askX v L g h ≤ v.time + askmax v := by
  have hfa : fAsks v L h ≠ ∅ → v.time ≤ gMin (fAsks v L h) := fun hne =>
    gMin_ge _ _ hne (max_image_ge _ _ _)
  simp only [askmax, cm] at hA hc ⊢
  simp only [askX, min2]
  unfold Time at *
  by_cases he : fAsks v L h = ∅
  · simp only [he, ne_eq, not_true_eq_false, ↓reduceIte]
    split <;> omega
  · have := hfa he
    simp only [ne_eq, he, not_false_eq_true, ↓reduceIte]
    split <;> split <;> omega

theorem ts_in (v : View P2) (L : NodeID) (g : Nat) (h : NodeID)
    (hA : v.time ≤ askX v L g h ∧ askX v L g h ≤ v.time + askmax v)
    (hans : L ∈ (v.nd h).answered → ((v.nd h).answered.get! L).2 ≤ v.time) :
    v.time + v.delay + 1 ≤ ts v L g h ∧ ts v L g h ≤ v.time + tshmax v := by
  have hR : rLh v L h ≤ v.time + v.ex.params.duration + v.delay + 2 := by
    simp only [rLh]
    split
    · rename_i hc; have := hans hc.1; unfold Time at *; omega
    · omega
  simp only [ts, tshmax, max2]
  unfold Time at *
  split <;> omega

theorem tsh_in (v : View P2) (L : NodeID) (g : Nat) (th : Nat)
    (hT : ∀ x, x ∈ cands v th →
      v.time + v.delay + 1 ≤ ts v L g x ∧ ts v L g x ≤ v.time + tshmax v)
    (h2 : cands v th ≠ ∅) :
    v.time ≤ tsh v L g th ∧ tsh v L g th ≤ v.time + tshmax v := by
  obtain ⟨x0, hgm⟩ := Finset.nonempty_iff_ne_empty.mpr h2
  have hT0 := hT x0 hgm
  have hin : ts v L g x0 ∈ tSs v L g th := Finset.mem_image_of_mem _ hgm
  have hne : tSs v L g th ≠ ∅ := by rintro he; rw [he] at hin; simp at hin
  have hle := ((gMin_spec _).2 hne).2 _ hin
  have hge : v.time ≤ gMin (tSs v L g th) := by
    apply gMin_ge _ _ hne
    intro y hy
    simp only [tSs, Finset.mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have := hT x hx
    unfold Time at *
    omega
  simp only [tsh, min2, max2]
  unfold Time at *
  split_ifs <;> omega

theorem budgets_eq (v v' : View P2) (hd : v'.delay = v.delay)
    (hp : v'.ex.params = v.ex.params) :
    period v' = period v ∧ cm v' = cm v ∧ gp v' = gp v ∧ cf v' = cf v ∧
      askmax v' = askmax v ∧ tshmax v' = tshmax v := by
  have hPer : period v' = period v := by simp only [period, hp]
  have hCM : cm v' = cm v := by simp only [cm, hp, hd]
  have hGP : gp v' = gp v := by simp only [gp, hp, hd]
  have hCF : cf v' = cf v := by simp only [cf, hGP, hCM]
  have hASK : askmax v' = askmax v := by simp only [askmax, hGP, hCM, hPer, hCF]
  exact ⟨hPer, hCM, hGP, hCF, hASK, by simp only [tshmax, hASK, hp, hd]⟩

theorem fAsks_mono (v v' : View P2) (L L' : NodeID) (hL : L' = L) (h : NodeID) (h3 : v'.time = v.time)
    (h4 : (v'.nd h).ledger.low ≥ (v.nd h).ledger.low)
    (h5 : ∀ s : Nat, s < (v.nd h).ledger.low ∧
      Dafny.IMap.Mem v.ex.fetchreach (L, h, s) →
      Dafny.IMap.Mem v'.ex.fetchreach (L, h, s) ∧
        (v'.ex.fetchreach (L, h, s)).get! ≤ (v.ex.fetchreach (L, h, s)).get!) :
    fAsks v L h ≠ ∅ → fAsks v' L' h ≠ ∅ ∧
      gMin (fAsks v' L' h) ≤ gMin (fAsks v L h) := by
  subst L'
  intro hne
  apply gMin_mono _ _ hne
  intro x hx
  simp only [fAsks, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hx
  obtain ⟨s, ⟨hs, hm⟩, rfl⟩ := hx
  obtain ⟨hm', hle⟩ := h5 s ⟨hs, hm⟩
  refine ⟨max2 ((v'.ex.fetchreach (L, h, s)).get! + 1) v'.time, ?_, ?_⟩
  · simp only [fAsks, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    exact ⟨s, ⟨lt_of_lt_of_le hs h4, hm'⟩, rfl⟩
  · simp only [max2_eq, h3]; unfold Time at hle; omega

theorem ts_mono_pure (v v' : View P2) (L L' : NodeID) (hL : L' = L) (g g' : Nat) (h : NodeID)
    (h3 : (v'.nd L).ledger = (v.nd L).ledger)
    (h4 : (v'.nd L).held = (v.nd L).held)
    (h5 : v'.time = v.time ∧ v'.delay = v.delay ∧ v'.ex.params = v.ex.params)
    (h6 : (v'.nd h).ledger.low ≥ (v.nd h).ledger.low)
    (h7 : rLh v' L' h ≤ rLh v L h)
    (h8 : (v.nd L).ledger.exec ≥ rb v L ∨ LAsks v L →
      dueBound v' L ≤ dueBound v L)
    (h9 : g' ≤ g)
    (h10 : let kv := (L, h, rb v L)
      (Dafny.IMap.Mem v.ex.ckreach kv →
            Dafny.IMap.Mem v'.ex.ckreach kv ∧
            (v'.ex.ckreach kv).get! ≤ (v.ex.ckreach kv).get!) ∧
      (¬ Dafny.IMap.Mem v.ex.ckreach kv ∧ Dafny.IMap.Mem v'.ex.ckreach kv →
          (v'.ex.ckreach kv).get! ≤ v.time + v.delay))
    (h11 : ∀ s : Nat, s < (v.nd h).ledger.low ∧
      Dafny.IMap.Mem v.ex.fetchreach (L, h, s) →
      Dafny.IMap.Mem v'.ex.fetchreach (L, h, s) ∧
        (v'.ex.fetchreach (L, h, s)).get! ≤ (v.ex.fetchreach (L, h, s)).get!)
    (h12 : v.time ≤ dueBound v L + 1) :
    ts v' L' g' h ≤ ts v L g h := by
  subst L'
  obtain ⟨ht, hd, hp⟩ := h5
  obtain ⟨hPer, hCM, -, hCF, hASK, -⟩ := budgets_eq v v' hd hp
  have hRLo : rLo v' L = rLo v L := by simp only [rLo, h3]
  have hRB : rb v' L = rb v L := by simp only [rb, hRLo, hPer]
  have hLA : LAsks v' L ↔ LAsks v L := by simp only [LAsks, h3, h4]
  have hCop : (v.nd L).ledger.exec ≥ rb v L → cop v' L h ≤ cop v L h := by
    intro hx
    have hdb := h8 (Or.inl hx)
    obtain ⟨hk1, hk2⟩ := h10
    simp only [cop, hRB, ht, hd, max2_eq]
    unfold Time at *
    by_cases hm : Dafny.IMap.Mem v.ex.ckreach (L, h, rb v L)
    · obtain ⟨hm', hle⟩ := hk1 hm
      simp only [hm, hm', ↓reduceIte]; omega
    · by_cases hm' : Dafny.IMap.Mem v'.ex.ckreach (L, h, rb v L)
      · have := hk2 ⟨hm, hm'⟩
        simp only [hm, hm', ↓reduceIte]; omega
      · simp only [hm, hm', ↓reduceIte]; omega
  have hNA : (v.nd L).ledger.exec < rb v L →
      nextAskA v' L g' ≤ nextAskA v L g := by
    intro hx
    simp only [nextAskA, h3, hRB, hCF, hCM, hd]
    by_cases ha : LAsks v L
    · have := h8 (Or.inr ha)
      simp only [ha, hLA, ↓reduceIte]; omega
    · simp only [ha, hLA, ↓reduceIte]; omega
  have hnxt : (if (v'.nd L).ledger.exec ≥ rb v' L then cop v' L h
      else nextAskA v' L g') ≤
      (if (v.nd L).ledger.exec ≥ rb v L then cop v L h
      else nextAskA v L g) := by
    simp only [h3, hRB]
    by_cases hx : (v.nd L).ledger.exec ≥ rb v L
    · simp only [hx, ↓reduceIte]; exact hCop hx
    · simp only [hx, ↓reduceIte]; exact hNA (Nat.lt_of_not_le hx)
  have hfa := fAsks_mono v v' L L rfl h ht h6 h11
  have hAX : askX v' L g' h ≤ askX v L g h := by
    simp only [askX]
    by_cases he : fAsks v L h = ∅
    · simp only [he, ne_eq, not_true_eq_false, ↓reduceIte]
      split
      · simp only [min2_eq]; omega
      · exact hnxt
    · obtain ⟨he', hg⟩ := hfa he
      simp only [he, he', ne_eq, not_false_eq_true, ↓reduceIte, min2_eq]
      omega
  simp only [ts, max2_eq, hASK, hd]
  omega

theorem ts_limited (v v' : View P2) (L L' : NodeID) (g g' : Nat) (h : NodeID)
    (h3 : v'.time = v.time ∧ v'.delay = v.delay ∧ v'.ex.params = v.ex.params)
    (h4 : v.time < rLh v L h ∧ rLh v' L' h ≤ rLh v L h)
    (hA : v'.time ≤ askX v' L' g' h ∧ askX v' L' g' h ≤ v'.time + askmax v') :
    ts v' L' g' h ≤ ts v L g h := by
  obtain ⟨ht, hd, hp⟩ := h3
  obtain ⟨-, -, -, -, hASK, -⟩ := budgets_eq v v' hd hp
  simp only [ts, max2_eq, hASK, hd]
  rw [hASK, ht] at hA
  unfold Time at *
  omega

theorem least_exists {α : Type} (p : α → Prop) (f : α → Nat)
    (h : ∃ a, p a) : ∃ w, (∃ a, p a ∧ f a = w) ∧ ∀ a, p a → w ≤ f a := by
  have hex : ∃ n, ∃ a, p a ∧ f a = n := by
    obtain ⟨a, ha⟩ := h; exact ⟨f a, a, ha, rfl⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, fun a ha => ?_⟩
  exact Nat.find_min' hex ⟨a, ha, rfl⟩

theorem ans_spec (v : View P2) (L : NodeID) (th : Nat) (h : AnsAny v L th) :
    AnsIs v L th (ans v L th) := by
  have hv : ∃ w : Nat, AnsIs v L th w := by
    obtain ⟨w, ⟨y, hy, hw⟩, hmin⟩ := least_exists (fun y => y ≥ th ∧
      Dafny.IMap.Mem v.ex.stablereach (L, y))
      (fun y => (v.ex.stablereach (L, y)).get!) h
    exact ⟨w, ⟨y, hy.1, hy.2, hw⟩, hmin⟩
  simp only [ans, h, ↓reduceIte, hv, ↓reduceDIte]
  exact Classical.choose_spec hv

theorem ans_mono (v v' : View P2) (L L' : NodeID) (hL : L' = L) (th : Nat)
    (h2 : ∀ x : Nat, x ≥ th ∧ Dafny.IMap.Mem v.ex.stablereach (L, x) →
      Dafny.IMap.Mem v'.ex.stablereach (L, x) ∧
      (v'.ex.stablereach (L, x)).get! ≤ (v.ex.stablereach (L, x)).get!)
    (h3 : AnsAny v L th) : AnsAny v' L' th ∧ ans v' L' th ≤ ans v L th := by
  subst L'
  obtain ⟨⟨x0, hx0, hm0, hv0⟩, -⟩ := ans_spec v L th h3
  obtain ⟨hm', hle⟩ := h2 x0 ⟨hx0, hm0⟩
  have ha' : AnsAny v' L th := ⟨x0, hx0, hm'⟩
  refine ⟨ha', ?_⟩
  have := (ans_spec v' L th ha').2 x0 ⟨hx0, hm'⟩
  unfold Time at *
  omega

theorem tsh_combine (v v' : View P2) (L L' : NodeID) (g g' : Nat) (th : Nat)
    (h2 : v'.time = v.time)
    (h3 : cands v th ≠ ∅ ∧ cands v th ⊆ cands v' th)
    (h4 : ∀ h, h ∈ cands v th → ts v' L' g' h ≤ ts v L g h ∨
        (AnsAny v' L' th ∧ max2 (ans v' L' th + 1) v'.time ≤ ts v L g h))
    (h5 : AnsAny v L th → AnsAny v' L' th ∧ ans v' L' th ≤ ans v L th) :
    tsh v' L' g' th ≤ tsh v L g th := by
  obtain ⟨hne, hsub⟩ := h3
  have hxne : tSs v L g th ≠ ∅ := by
    obtain ⟨h0, hh0⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    intro he
    have : ts v L g h0 ∈ tSs v L g th := Finset.mem_image_of_mem _ hh0
    rw [he] at this; simp at this
  obtain ⟨hcm, -⟩ := (gMin_spec _).2 hxne
  obtain ⟨x, hx, hgc⟩ :=
      Finset.mem_image.mp (show _ ∈ (cands v th).image _ from hcm)
  have hg' : ts v' L' g' x ∈ tSs v' L' g' th :=
      Finset.mem_image_of_mem _ (hsub hx)
  have hxne' : tSs v' L' g' th ≠ ∅ := by rintro he; rw [he] at hg'; simp at hg'
  have hc' := ((gMin_spec _).2 hxne').2 _ hg'
  have hcase := h4 x hx
  simp only [tsh, min2_eq, max2_eq, h2]
  rw [h2] at hcase
  simp only [max2_eq] at hcase
  by_cases ha : AnsAny v L th
  · obtain ⟨ha', hle⟩ := h5 ha
    simp only [ha, ha', ↓reduceIte]
    rcases hcase with hc | ⟨-, hc⟩ <;> omega
  · simp only [ha, ↓reduceIte]
    rcases hcase with hc | ⟨ha', hc⟩
    · split <;> omega
    · simp only [ha', ↓reduceIte]; omega

theorem ts_tick_pure (v v' : View P2) (L L' : NodeID) (hL : L' = L) (g g' : Nat) (h : NodeID)
    (h3 : (v'.nd L).ledger = (v.nd L).ledger)
    (h4 : (v'.nd L).held = (v.nd L).held)
    (h5 : v'.time = v.time ∧ v'.delay = v.delay ∧ v'.ex.params = v.ex.params)
    (h6 : (v'.nd h).ledger.low ≥ (v.nd h).ledger.low)
    (h7 : rLh v' L' h ≤ rLh v L h) (h8 : g' ≤ g)
    (h9 : let kv := (L, h, rb v L)
      (Dafny.IMap.Mem v.ex.ckreach kv →
           Dafny.IMap.Mem v'.ex.ckreach kv ∧
           (v'.ex.ckreach kv).get! ≤ (v.ex.ckreach kv).get!) ∧
      (¬ Dafny.IMap.Mem v.ex.ckreach kv ∧ Dafny.IMap.Mem v'.ex.ckreach kv →
          (v'.ex.ckreach kv).get! ≤ v.time + v.delay))
    (h10 : ∀ s : Nat, s < (v.nd h).ledger.low ∧
      Dafny.IMap.Mem v.ex.fetchreach (L, h, s) →
      Dafny.IMap.Mem v'.ex.fetchreach (L, h, s) ∧
        (v'.ex.fetchreach (L, h, s)).get! ≤ (v.ex.fetchreach (L, h, s)).get!)
    (h11 : v.time ≤ dueBound v L + 1)
    (h12 : let xl := (v.nd L).ledger
      let kv := (L, h, rb v L)
      xl.exec ≥ rb v L → Dafny.IMap.Mem v'.ex.ckreach kv ∧
        (v'.ex.ckreach kv).get! ≤ v.time + v.delay)
    (h13 : let xl := (v.nd L).ledger
      let kf := (L, h, xl.exec)
      xl.exec < rb v L ∧ LAsks v L →
        xl.exec < (v.nd h).ledger.low ∧
        Dafny.IMap.Mem v'.ex.fetchreach kf ∧
          (v'.ex.fetchreach kf).get! ≤ v.time + v.delay) :
    ts v' L' g' h ≤ ts v L g h := by
  subst L'
  obtain ⟨ht, hd, hp⟩ := h5
  obtain ⟨hPer, hCM, -, hCF, hASK, -⟩ := budgets_eq v v' hd hp
  have hRLo : rLo v' L = rLo v L := by simp only [rLo, h3]
  have hRB : rb v' L = rb v L := by simp only [rb, hRLo, hPer]
  have hLA : LAsks v' L ↔ LAsks v L := by simp only [LAsks, h3, h4]
  obtain ⟨hk1, hk2⟩ := h9
  have hfa := fAsks_mono v v' L L rfl h ht h6 h10
  have hNA : (v.nd L).ledger.exec < rb v L →
      ¬ LAsks v L → nextAskA v' L g' ≤ nextAskA v L g := by
    intro hx ha
    have ha' : ¬ LAsks v' L := fun h => ha (hLA.mp h)
    simp only [nextAskA, h3, hRB, hCF, hCM, ha, ha', ↓reduceIte]
    omega
  have hAX : askX v' L g' h ≤ askX v L g h := by
    simp only [askX, h3, hRB]
    by_cases hx : (v.nd L).ledger.exec ≥ rb v L
    · obtain ⟨hm', hle'⟩ := h12 hx
      have hc' : cop v' L h ≤ v.time + v.delay + 1 := by
        simp only [cop, hRB, hm', ↓reduceIte, max2_eq, ht]
        unfold Time at *; omega
      have hc : cop v' L h ≤ cop v L h := by
        simp only [cop, hRB, hm', ↓reduceIte, max2_eq, ht]
        unfold Time at *
        by_cases hm : Dafny.IMap.Mem v.ex.ckreach (L, h, rb v L)
        · obtain ⟨-, hle⟩ := hk1 hm
          simp only [hm, ↓reduceIte]; omega
        · simp only [hm, ↓reduceIte]; omega
      simp only [hx, ↓reduceIte, min2_eq]
      by_cases he : fAsks v L h = ∅
      · simp only [he, ne_eq, not_true_eq_false, ↓reduceIte]; split <;> omega
      · obtain ⟨he', hg⟩ := hfa he
        simp only [he, he', ne_eq, not_false_eq_true, ↓reduceIte]; omega
    · have hx' : (v.nd L).ledger.exec < rb v L := Nat.lt_of_not_le hx
      simp only [hx, ↓reduceIte, min2_eq]
      by_cases ha : LAsks v L
      · obtain ⟨hlow, hm', hle'⟩ := h13 ⟨hx', ha⟩
        have hin : max2 ((v'.ex.fetchreach (L, h,
            (v.nd L).ledger.exec)).get! + 1) v'.time ∈ fAsks v' L h := by
          simp only [fAsks, Finset.mem_image, Finset.mem_filter,
              Finset.mem_range]
          exact ⟨_, ⟨lt_of_lt_of_le hlow h6, hm'⟩, rfl⟩
        have hne' : fAsks v' L h ≠ ∅ := by rintro he; rw [he] at hin; simp at hin
        have hg' := ((gMin_spec _).2 hne').2 _ hin
        have hNA : v.time + v.delay + 1 ≤ nextAskA v L g := by
          simp only [nextAskA, ha, ↓reduceIte]; unfold Time at *; omega
        simp only [max2_eq, ht] at hg'
        simp only [hne', ne_eq, not_false_eq_true, ↓reduceIte]
        unfold Time at *
        by_cases he : fAsks v L h = ∅
        · simp only [he, not_true_eq_false, ↓reduceIte]; omega
        · obtain ⟨-, hg⟩ := hfa he
          simp only [he, not_false_eq_true, ↓reduceIte]; omega
      · have := hNA hx' ha
        by_cases he : fAsks v L h = ∅
        · simp only [he, ne_eq, not_true_eq_false, ↓reduceIte]; split <;> omega
        · obtain ⟨he', hg⟩ := hfa he
          simp only [he, he', ne_eq, not_false_eq_true, ↓reduceIte]; omega
  simp only [ts, max2_eq, hASK, hd]
  omega

theorem mul_pred (a c : Nat) (h1 : a > 0) : (a - 1) * c + c = a * c := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  simp [Nat.add_mul]

theorem nextAskA_pure (v v' : View P2) (L L' : NodeID) (hL : L' = L) (g g' : Nat)
    (h2 : v'.time = v.time ∧ v'.delay = v.delay ∧ v'.ex.params = v.ex.params)
    (h3 : (v'.nd L).ledger.low = (v.nd L).ledger.low)
    (h4 : (v.nd L).ledger.exec ≤ (v'.nd L).ledger.exec ∧
        (v'.nd L).ledger.exec < rb v L)
    (h5 : dueBound v' L = dueBound v L)
    (h6 : v.time ≤ dueBound v L + 1)
    (h7 : dueBound v L ≤ v.time + v.ex.params.duration + v.delay)
    (h8 : v.time ≤ g ∧ g' ≤ v.time + gp v)
    (h9 : LAsks v L ∧ ¬ LAsks v' L' → (v'.nd L).ledger.exec > (v.nd L).ledger.exec)
    (h10 : ¬ LAsks v L ∧ ¬ LAsks v' L' → g' ≤ g) :
    nextAskA v' L' g' ≤ nextAskA v L g := by
  subst L'
  obtain ⟨ht, hd, hp⟩ := h2
  obtain ⟨hPer, hCM, hGP, hCF, -, -⟩ := budgets_eq v v' hd hp
  have hRB : rb v' L = rb v L := by simp only [rb, rLo, hPer, h3]
  obtain ⟨hx, hx'⟩ := h4
  have hx0 : (v.nd L).ledger.exec < rb v L := lt_of_le_of_lt hx hx'
  have hm := Nat.mul_le_mul_right (cf v)
    (Nat.sub_le_sub_left hx (rb v L))
  simp only [nextAskA, hRB, hCF, hd, hCM, hx0, hx', ↓reduceIte, h5]
  have hcf : cf v = gp v + cm v + 1 := rfl
  have hcm : cm v = v.ex.params.duration + 2 * v.delay + 3 := rfl
  have hgp : gp v = v.ex.params.duration + 2 * v.delay + 3 := rfl
  unfold Time at *
  by_cases ha : LAsks v L <;> by_cases ha' :
      LAsks v' L <;> simp only [ha, ha', ↓reduceIte]
  · omega
  · have hgt : @LT.lt Nat _ (v.nd L).ledger.exec (v'.nd L).ledger.exec :=
      h9 ⟨ha, ha'⟩
    have hxn' : @LT.lt Nat _ (v'.nd L).ledger.exec (rb v L) := hx'
    have hm2 := Nat.mul_le_mul_right (cf v)
      (show rb v L - (v'.nd L).ledger.exec ≤ rb v L - (v.nd L).ledger.exec - 1 by
        omega)
    have hp2 := mul_pred (rb v L - (v.nd L).ledger.exec) (cf v) (by omega)
    omega
  · omega
  · have := h10 ⟨ha, ha'⟩; omega

theorem askX_msg_pure (v v' : View P2) (L L' : NodeID) (hL : L' = L) (g g' : Nat) (h : NodeID)
    (h3 : v'.nd h = v.nd h)
    (h4 : v'.time = v.time ∧ v'.delay = v.delay ∧ v'.ex.params = v.ex.params)
    (h5 : (v'.nd L).ledger.low = (v.nd L).ledger.low)
    (h6 : (v.nd L).ledger.exec ≤ (v'.nd L).ledger.exec)
    (h7 : dueBound v' L = dueBound v L)
    (h8 : v.time ≤ dueBound v L + 1)
    (h9 : let kv := (L, h, rb v L)
      (Dafny.IMap.Mem v.ex.ckreach kv →
           Dafny.IMap.Mem v'.ex.ckreach kv ∧
           (v'.ex.ckreach kv).get! ≤ (v.ex.ckreach kv).get!) ∧
      (¬ Dafny.IMap.Mem v.ex.ckreach kv ∧ Dafny.IMap.Mem v'.ex.ckreach kv →
          (v'.ex.ckreach kv).get! ≤ v.time + v.delay))
    (h10 : fAsks v L h ≠ ∅ → fAsks v' L' h ≠ ∅ ∧ gMin (fAsks v' L' h) ≤
        gMin (fAsks v L h))
    (h11 : let kv := (L, h, rb v L)
      (v.nd L).ledger.exec < rb v L ∧ rb v L ≤ (v'.nd L).ledger.exec →
        Dafny.IMap.Mem v'.ex.ckreach kv ∧
          (v'.ex.ckreach kv).get! ≤ v.time + v.delay)
    (h12 : (v'.nd L).ledger.exec < rb v L → nextAskA v' L' g' ≤ nextAskA v L g)
    (hg : v.time ≤ g) :
    ts v' L' g' h ≤ ts v L g h := by
  subst L'
  obtain ⟨ht, hd, hp⟩ := h4
  obtain ⟨hPer, hCM, -, hCF, hASK, -⟩ := budgets_eq v v' hd hp
  have hRLo : rLo v' L = rLo v L := by simp only [rLo, h5]
  have hRB : rb v' L = rb v L := by simp only [rb, hRLo, hPer]
  have hRLh : rLh v' L h = rLh v L h := by simp only [rLh, h3, hp, hd]
  have hcm : cm v = v.ex.params.duration + 2 * v.delay + 3 := rfl
  obtain ⟨hk1, hk2⟩ := h9
  have hCop : cop v' L h ≤ cop v L h := by
    simp only [cop, hRB, ht, hd, max2_eq, h7]
    unfold Time at *
    by_cases hm : Dafny.IMap.Mem v.ex.ckreach (L, h, rb v L)
    · obtain ⟨hm', hle⟩ := hk1 hm
      simp only [hm, hm', ↓reduceIte]; omega
    · by_cases hm' : Dafny.IMap.Mem v'.ex.ckreach (L, h, rb v L)
      · have := hk2 ⟨hm, hm'⟩
        simp only [hm, hm', ↓reduceIte]; omega
      · simp only [hm, hm', ↓reduceIte]; omega
  have hNA : v.time + v.delay + 1 ≤ nextAskA v L g := by
    simp only [nextAskA]
    unfold Time at *
    split <;> omega
  have hnxt : (if (v'.nd L).ledger.exec ≥ rb v' L then cop v' L h
      else nextAskA v' L g') ≤
      (if (v.nd L).ledger.exec ≥ rb v L then cop v L h
      else nextAskA v L g) := by
    simp only [hRB]
    by_cases hx : (v.nd L).ledger.exec ≥ rb v L
    · have hx' : (v'.nd L).ledger.exec ≥ rb v L := le_trans hx h6
      simp only [hx, hx', ↓reduceIte]; exact hCop
    · by_cases hx' : (v'.nd L).ledger.exec ≥ rb v L
      · simp only [hx, hx', ↓reduceIte]
        obtain ⟨hm', hle⟩ := h11 ⟨Nat.lt_of_not_le hx, hx'⟩
        have : cop v' L h ≤ v.time + v.delay + 1 := by
          simp only [cop, hRB, hm', ↓reduceIte, max2_eq, ht]
          unfold Time at *; omega
        unfold Time at *; omega
      · simp only [hx, hx', ↓reduceIte]; exact h12 (Nat.lt_of_not_le hx')
  have hAX : askX v' L g' h ≤ askX v L g h := by
    simp only [askX]
    by_cases he : fAsks v L h = ∅
    · simp only [he, ne_eq, not_true_eq_false, ↓reduceIte]
      split
      · simp only [min2_eq]; omega
      · exact hnxt
    · obtain ⟨he', hg⟩ := h10 he
      simp only [he, he', ne_eq, not_false_eq_true, ↓reduceIte, min2_eq]
      omega
  simp only [ts, max2_eq, hASK, hd, hRLh]
  omega

theorem ts_tick (v v' : View P2) (L L' : NodeID) (hL : L' = L) (g g' : Nat) (h : NodeID)
    (hn : v'.nd = v.nd) (hc : v'.ex = v.ex) (hd : v'.delay = v.delay)
    (ht : v'.time = v.time + 1)
    (hck : ∀ k, Dafny.IMap.Mem v.ex.ckreach k → v.time ≤ (v.ex.ckreach k).get!)
    (hfr : ∀ k, Dafny.IMap.Mem v.ex.fetchreach k →
      v.time ≤ (v.ex.fetchreach k).get!)
    (h5 : v.time ≤ dueBound v L + 1)
    (h6 : dueBound v' L = dueBound v L)
    (h7 : g' = g) : ts v' L' g' h = ts v L g h := by
  subst L'
  have hp : v'.ex.params = v.ex.params := by rw [hc]
  obtain ⟨hPer, hCM, -, hCF, hASK, -⟩ := budgets_eq v v' hd hp
  have hRB : rb v' L = rb v L := by simp only [rb, rLo, hn, hPer]
  have hRLh : rLh v' L h = rLh v L h := by simp only [rLh, hn, hp, hd]
  have hCop : cop v' L h = cop v L h := by
    simp only [cop, hRB, hc, hd, ht, h6, max2_eq]
    unfold Time at *
    by_cases hm : Dafny.IMap.Mem v.ex.ckreach (L, h, rb v L)
    · have := hck _ hm; simp only [hm, ↓reduceIte]; omega
    · simp only [hm, ↓reduceIte]; omega
  have hLA : LAsks v' L ↔ LAsks v L := by simp only [LAsks, hn]
  have hNA : nextAskA v' L g' = nextAskA v L g := by
    simp only [nextAskA, hn, hRB, hCF, hCM, hd, h6, h7, hLA]
  have hFA : fAsks v' L h = fAsks v L h := by
    simp only [fAsks, hn, hc]
    apply Finset.image_congr
    intro s hs
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hs
    have := hfr _ hs.2
    simp only [max2_eq, ht]; unfold Time at *; omega
  have hAX : askX v' L g' h = askX v L g h := by
    simp only [askX, hn, hRB, hCop, hNA, hFA]
  simp only [ts, hAX, hRLh, hASK, hd]

theorem tsh_tick (v v' : View P2) (L L' : NodeID) (hL : L' = L) (g g' : Nat) (th : Nat)
    (hn : v'.nd = v.nd) (hal : v'.alive = v.alive) (hsz : v'.size = v.size)
    (hc : v'.ex = v.ex) (ht : v'.time = v.time + 1)
    (hsr : ∀ k, Dafny.IMap.Mem v.ex.stablereach k →
      v.time ≤ (v.ex.stablereach k).get!)
    (hTS : ∀ h, h ∈ cands v th → ts v' L' g' h = ts v L g h) :
    tsh v' L' g' th = tsh v L g th := by
  subst L'
  have hCa : cands v' th = cands v th := by simp only [cands, hn, hal, hsz]
  have hTSs : tSs v' L g' th = tSs v L g th := by
    simp only [tSs, hCa]
    exact Finset.image_congr (fun h hh => hTS h hh)
  have hAny : AnsAny v' L th ↔ AnsAny v L th := by simp only [AnsAny, hc]
  have hIs : AnsIs v' L th = AnsIs v L th := by
    funext w; simp only [AnsIs, hc]
  have hAns : ans v' L th = ans v L th := by simp only [ans, hAny, hIs]
  simp only [tsh, hTSs, hAny, hAns, ht]
  split
  next ha =>
    obtain ⟨⟨x, hx, hm, hxv⟩, -⟩ := ans_spec v L th ha
    have := hsr _ hm
    rw [hxv] at this
    simp only [max2_eq, min2_eq]; unfold Time at *; omega
  · rfl

open Lean Elab Tactic Meta in
elab "sh_natify" : tactic => do
  let names : List Name := [``Time, ``NodeID, ``SeqNum, ``Counter]
  let fix (e : Expr) : Expr := e.replace fun x =>
    match x with
    | .const n _ => if names.contains n then some (mkConst ``Nat) else none
    | _ => none
  liftMetaTactic fun g => do
    let mut g := g
    g ← g.replaceTargetDefEq (fix (← instantiateMVars (← g.getType)))
    for d in (← g.getDecl).lctx do
      if d.isImplementationDetail then continue
      let t := fix (← instantiateMVars d.type)
      if t != d.type then
        g ← g.replaceLocalDeclDefEq d.fvarId t
    return [g]

macro "sh_omega" : tactic => `(tactic| (sh_natify; omega))

theorem max2_ge_right (a b : Nat) : b ≤ max2 a b := by
  unfold max2; split_ifs <;> omega
theorem max2_le (a b c : Nat) (h1 : a ≤ c) (h2 : b ≤ c) : max2 a b ≤ c := by
  unfold max2; split_ifs <;> omega
theorem max2_mono (a b a' b' : Nat) (h1 : a ≤ a') (h2 : b ≤ b') :
    max2 a b ≤ max2 a' b' := by
  unfold max2; split_ifs <;> omega
theorem min2_le_left (a b : Nat) : min2 a b ≤ a := by
  unfold min2; split_ifs <;> omega
theorem min2_le_right (a b : Nat) : min2 a b ≤ b := by
  unfold min2; split_ifs <;> omega
theorem min2_ge (a b c : Nat) (h1 : c ≤ a) (h2 : c ≤ b) : c ≤ min2 a b := by
  unfold min2; split_ifs <;> omega
theorem max2_tick (x t : Nat) (h : t + 1 ≤ x) : max2 x (t + 1) = max2 x t := by
  unfold max2; split_ifs <;> omega

theorem max2_ge_left (a b : Nat) : a ≤ max2 a b := by
  unfold max2; split_ifs <;> omega

def tsgmax (v : View P2) : Nat := v.ex.params.duration + 2 * v.delay + 3 + cm v

noncomputable def vAsks (v : View P2) (L h : NodeID) : Finset Nat :=
  let ck := v.ex.ckreach
  ((Finset.range ((v.nd h).ledger.low + 1)).filter
      (fun c => 0 < c ∧ Dafny.IMap.Mem ck (L, h, c))).image
    (fun c => max2 ((ck (L, h, c)).get! + 1) v.time)

noncomputable def askG (v : View P2) (L h : NodeID) : Nat :=
  let nxt := dueBound v L + v.delay + 2
  let fa := fAsks v L h ∪ vAsks v L h
  if fa ≠ ∅ then min2 (gMin fa) nxt else nxt

noncomputable def tsg (v : View P2) (L h : NodeID) : Nat :=
  max2 (askG v L h) (rLh v L h + cm v) + v.delay + 1

noncomputable def tsGs (v : View P2) (L : NodeID) (th : Nat) : Finset Nat :=
  (cands v th).image (fun h => tsg v L h)

noncomputable def tshg (v : View P2) (L : NodeID) (th : Nat) : Nat :=
  let c := gMin (tsGs v L th)
  if AnsAny v L th then min2 (max2 (ans v L th + 1) v.time) c else c

def AsksKept (v v' : View P2) (L h : NodeID) : Prop :=
  let lo := (v.nd h).ledger.low
  (∀ c : Nat, 0 < c ∧ c ≤ lo ∧ Dafny.IMap.Mem v.ex.ckreach (L, h, c) →
    Dafny.IMap.Mem v'.ex.ckreach (L, h, c) ∧
    (v'.ex.ckreach (L, h, c)).get! ≤ (v.ex.ckreach (L, h, c)).get!) ∧
  (∀ s : Nat, s < lo ∧ Dafny.IMap.Mem v.ex.fetchreach (L, h, s) →
    Dafny.IMap.Mem v'.ex.fetchreach (L, h, s) ∧
    (v'.ex.fetchreach (L, h, s)).get! ≤ (v.ex.fetchreach (L, h, s)).get!)

theorem asks_above_time (v : View P2) (L h : NodeID) :
    ∀ y, y ∈ fAsks v L h ∪ vAsks v L h → v.time ≤ y := by
  intro y hy
  simp only [fAsks, vAsks, Finset.mem_union, Finset.mem_image] at hy
  rcases hy with ⟨s, _, rfl⟩ | ⟨c, _, rfl⟩ <;> exact max2_ge_right _ _

theorem askG_in (v : View P2) (L h : NodeID)
    (hD : v.time ≤ dueBound v L + 1 ∧
      dueBound v L ≤ v.time + v.ex.params.duration + v.delay) :
    v.time ≤ askG v L h ∧ askG v L h + 1 ≤ v.time + cm v := by
  have hD1 : @LE.le Nat _ v.time (dueBound v L + 1) := hD.1
  have hD2 : @LE.le Nat _ (dueBound v L)
    (v.time + v.ex.params.duration + v.delay) := hD.2
  have hfa := asks_above_time v L h
  unfold askG cm
  simp only
  split_ifs with hne
  · have hm := (gMin_spec _).2 hne
    have h5 := hfa _ hm.1
    have h6 := min2_le_right (gMin (fAsks v L h ∪ vAsks v L h))
        (dueBound v L + v.delay + 2)
    have h7 := min2_ge _ (dueBound v L + v.delay + 2) v.time
        h5 (by sh_omega)
    constructor <;> omega
  · constructor
    · sh_omega
    · omega

theorem rLh_le (v : View P2) (L h : NodeID)
    (hN : L ∈ (v.nd h).answered → ((v.nd h).answered.get! L).2 ≤ v.time) :
    rLh v L h ≤ v.time + v.ex.params.duration + v.delay + 2 := by
  unfold rLh
  simp only
  split_ifs with hc
  · have := hN hc.1
    sh_omega
  · omega

theorem tsg_in (v : View P2) (L h : NodeID)
    (hD : v.time ≤ dueBound v L + 1 ∧
      dueBound v L ≤ v.time + v.ex.params.duration + v.delay)
    (hN : L ∈ (v.nd h).answered → ((v.nd h).answered.get! L).2 ≤ v.time) :
    v.time + v.delay + 1 ≤ tsg v L h ∧ tsg v L h ≤ v.time + tsgmax v := by
  have hA := askG_in v L h hD
  have hR := rLh_le v L h hN
  have h4 := max2_ge_left (askG v L h) (rLh v L h + cm v)
  have h5 := max2_le (askG v L h) (rLh v L h + cm v)
    (v.time + v.ex.params.duration + v.delay + 2 + cm v)
      (by sh_omega) (by sh_omega)
  unfold tsg tsgmax
  constructor <;> sh_omega

theorem tshg_in (v : View P2) (L : NodeID) (th : Nat)
    (hT : ∀ x, x ∈ cands v th →
      v.time + v.delay + 1 ≤ tsg v L x ∧ tsg v L x ≤ v.time + tsgmax v)
    (h3 : cands v th ≠ ∅) :
    v.time ≤ tshg v L th ∧ tshg v L th ≤ v.time + tsgmax v := by
  have hne : tsGs v L th ≠ ∅ := by
    obtain ⟨h0, h0m⟩ := Finset.nonempty_iff_ne_empty.mpr h3
    exact Finset.nonempty_iff_ne_empty.mp ⟨_, Finset.mem_image_of_mem _ h0m⟩
  have hm := (gMin_spec _).2 hne
  obtain ⟨x, hx, hgx⟩ := Finset.mem_image.mp hm.1
  have hTg := hT x hx
  have hlo : v.time ≤ gMin (tsGs v L th) := by rw [← hgx]; sh_omega
  have hhi : gMin (tsGs v L th) ≤ v.time + tsgmax v := by rw [← hgx]; sh_omega
  unfold tshg
  simp only
  split_ifs
  · have := min2_le_right (max2 (ans v L th + 1) v.time) (gMin (tsGs v L th))
    have :=
      min2_ge (max2 (ans v L th + 1) v.time) (gMin (tsGs v L th)) v.time
      (max2_ge_right _ _) hlo
    constructor <;> sh_omega
  · exact ⟨hlo, hhi⟩

theorem ask_sets_mono (v v' : View P2) (L L' : NodeID) (hL : L' = L)
    (h : NodeID) (h3 : v'.time = v.time)
    (h4 : (v'.nd h).ledger.low ≥ (v.nd h).ledger.low)
    (h5 : AsksKept v v' L h) :
    let fa := fAsks v L h ∪ vAsks v L h
    let fa' := fAsks v' L' h ∪ vAsks v' L' h
    fa ≠ ∅ → fa' ≠ ∅ ∧ gMin fa' ≤ gMin fa := by
  subst L'
  intro fa fa' hne
  obtain ⟨hk1, hk2⟩ := h5
  apply gMin_mono fa fa' hne
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · simp only [fAsks, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
        at hx
    obtain ⟨s, ⟨hs, hm⟩, rfl⟩ := hx
    obtain ⟨hm', hle⟩ := hk2 s ⟨hs, hm⟩
    refine ⟨max2 ((v'.ex.fetchreach (L, h, s)).get! + 1) v'.time, ?_, ?_⟩
    · apply Finset.mem_union_left
      simp only [fAsks, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      exact ⟨s, ⟨by sh_omega, hm'⟩, rfl⟩
    · rw [h3]; exact max2_mono _ _ _ _ (by sh_omega) le_rfl
  · simp only [vAsks, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
        at hx
    obtain ⟨c, ⟨hc, hc0, hm⟩, rfl⟩ := hx
    obtain ⟨hm', hle⟩ := hk1 c ⟨hc0, by sh_omega, hm⟩
    refine ⟨max2 ((v'.ex.ckreach (L, h, c)).get! + 1) v'.time, ?_, ?_⟩
    · apply Finset.mem_union_right
      simp only [vAsks, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      exact ⟨c, ⟨by sh_omega, hc0, hm'⟩, rfl⟩
    · rw [h3]; exact max2_mono _ _ _ _ (by sh_omega) le_rfl

theorem askG_le_nxt (v : View P2) (L h : NodeID) :
    askG v L h ≤ dueBound v L + v.delay + 2 := by
  unfold askG; simp only
  split_ifs
  · exact min2_le_right _ _
  · exact le_rfl

theorem askG_le_gMin (v : View P2) (L h : NodeID)
    (hne : fAsks v L h ∪ vAsks v L h ≠ ∅) :
    askG v L h ≤ gMin (fAsks v L h ∪ vAsks v L h) := by
  unfold askG; simp only
  split_ifs
  · exact min2_le_left _ _

theorem le_askG (v : View P2) (L h : NodeID) (y : Nat)
    (h1 : y ≤ dueBound v L + v.delay + 2)
    (h2 : fAsks v L h ∪ vAsks v L h ≠ ∅ → y ≤ gMin (fAsks v L h ∪ vAsks v L h)) :
    y ≤ askG v L h := by
  unfold askG; simp only
  split_ifs with hne
  · exact min2_ge _ _ _ (h2 hne) h1
  · exact h1

theorem tsg_mono_of (v v' : View P2) (L L' h : NodeID)
    (h3 : v'.time = v.time ∧ v'.delay = v.delay ∧ v'.ex.params = v.ex.params)
    (h5 : rLh v' L' h ≤ rLh v L h) (hA : askG v' L' h ≤ askG v L h) :
    tsg v' L' h ≤ tsg v L h := by
  unfold tsg cm
  rw [h3.2.1, h3.2.2]
  have := max2_mono (askG v' L' h)
    (rLh v' L' h + (v.ex.params.duration + 2 * v.delay + 3))
    (askG v L h) (rLh v L h + (v.ex.params.duration + 2 * v.delay + 3))
      hA (by sh_omega)
  sh_omega

theorem tsg_mono_pure (v v' : View P2) (L L' : NodeID) (hL : L' = L)
    (h : NodeID)
    (h3 : v'.time = v.time ∧ v'.delay = v.delay ∧ v'.ex.params = v.ex.params)
    (h4 : (v'.nd h).ledger.low ≥ (v.nd h).ledger.low)
    (h5 : rLh v' L' h ≤ rLh v L h)
    (h6 : dueBound v' L ≤ dueBound v L)
    (h7 : AsksKept v v' L h) : tsg v' L' h ≤ tsg v L h := by
  have hA := ask_sets_mono v v' L L' hL h h3.1 h4 h7
  simp only at hA
  apply tsg_mono_of v v' L L' h h3 h5
  apply le_askG
  · have := askG_le_nxt v' L' h
    have := h3.2.1
    subst L'
    sh_omega
  · intro hne
    exact le_trans (askG_le_gMin v' L' h (hA hne).1) (hA hne).2

theorem tsg_armed (v v' : View P2) (L L' : NodeID) (hL : L' = L)
    (h : NodeID) (x : Nat)
    (h3 : v'.time = v.time ∧ v'.delay = v.delay ∧ v'.ex.params = v.ex.params)
    (h4 : (v'.nd h).ledger.low ≥ (v.nd h).ledger.low)
    (h5 : rLh v' L' h ≤ rLh v L h) (h6 : AsksKept v v' L h)
    (h7 : v.time ≤ dueBound v L + 1)
    (h8 : x ∈ fAsks v' L' h ∪ vAsks v' L' h ∧ x ≤ v.time + v.delay + 1) :
    tsg v' L' h ≤ tsg v L h := by
  have hA := ask_sets_mono v v' L L' hL h h3.1 h4 h6
  simp only at hA
  have hne' : fAsks v' L' h ∪ vAsks v' L' h ≠ ∅ := Finset.ne_empty_of_mem h8.1
  have hx := ((gMin_spec _).2 hne').2 x h8.1
  have hy := askG_le_gMin v' L' h hne'
  apply tsg_mono_of v v' L L' h h3 h5
  apply le_askG
  · sh_omega
  · intro hne
    exact le_trans hy (hA hne).2

theorem tsg_limited (v v' : View P2) (L L' h : NodeID)
    (h3 : v'.time = v.time ∧ v'.delay = v.delay ∧ v'.ex.params = v.ex.params)
    (h4 : v.time < rLh v L h ∧ rLh v' L' h ≤ rLh v L h)
    (hA : v'.time ≤ askG v' L' h ∧ askG v' L' h + 1 ≤ v'.time + cm v') :
    tsg v' L' h ≤ tsg v L h := by
  unfold tsg cm at *
  simp only [h3.1, h3.2.1, h3.2.2] at hA ⊢
  have := max2_le (askG v' L' h)
    (rLh v' L' h + (v.ex.params.duration + 2 * v.delay + 3))
    (rLh v L h + (v.ex.params.duration + 2 * v.delay + 3))
      (by sh_omega) (by sh_omega)
  have := max2_ge_right (askG v L h)
      (rLh v L h + (v.ex.params.duration + 2 * v.delay + 3))
  sh_omega

theorem rLh_step (v v' : View P2) (L h : NodeID) (hD : v'.delay = v.delay)
    (hP : v'.ex.params = v.ex.params)
    (hlow : (v'.nd h).ledger.low ≥ (v.nd h).ledger.low)
    (hA : L ∈ (v'.nd h).answered →
      L ∈ (v.nd h).answered ∧
      (v'.nd h).answered.get! L = (v.nd h).answered.get! L) :
    rLh v' L h ≤ rLh v L h := by
  unfold rLh
  simp only [hD, hP]
  split_ifs with h1 h2
  · obtain ⟨_, he⟩ := hA h1.1
    rw [he]
  · obtain ⟨hm, he⟩ := hA h1.1
    exact absurd ⟨hm, by rw [← he]; sh_omega⟩ h2
  · exact Nat.zero_le _
  · exact le_rfl

theorem tsg_tick_pure (v v' : View P2) (L L' : NodeID) (hL : L' = L)
    (h : NodeID) (x : Nat)
    (h3 : v'.time = v.time ∧ v'.delay = v.delay ∧ v'.ex.params = v.ex.params)
    (h4 : (v'.nd h).ledger.low = (v.nd h).ledger.low)
    (h5 : rLh v' L' h ≤ rLh v L h) (h6 : AsksKept v v' L h)
    (h7 : v.time ≤ dueBound v L + 1)
    (h8 : let hl := (v.nd h).ledger.low
      (x < hl ∧ Dafny.IMap.Mem v'.ex.fetchreach (L, h, x) ∧
        (v'.ex.fetchreach (L, h, x)).get! ≤ v.time + v.delay) ∨
      (0 < x ∧ x ≤ hl ∧ Dafny.IMap.Mem v'.ex.ckreach (L, h, x) ∧
        (v'.ex.ckreach (L, h, x)).get! ≤ v.time + v.delay)) :
    tsg v' L' h ≤ tsg v L h := by
  dsimp only at h8
  rcases h8 with ⟨hx, hm, hle⟩ | ⟨hx0, hx, hm, hle⟩
  · apply tsg_armed v v' L L' hL h
      (max2 ((v'.ex.fetchreach (L, h, x)).get! + 1) v'.time) h3
      (le_of_eq h4.symm) h5 h6 h7
    refine ⟨Finset.mem_union_left _ ?_, ?_⟩
    · subst L'
      simp only [fAsks, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      exact ⟨x, ⟨by rw [h4]; exact hx, hm⟩, rfl⟩
    · exact max2_le _ _ _ (by sh_omega) (by rw [h3.1]; sh_omega)
  · apply tsg_armed v v' L L' hL h
      (max2 ((v'.ex.ckreach (L, h, x)).get! + 1) v'.time) h3
      (le_of_eq h4.symm) h5 h6 h7
    refine ⟨Finset.mem_union_right _ ?_, ?_⟩
    · subst L'
      simp only [vAsks, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      exact ⟨x, ⟨by rw [h4]; sh_omega, hx0, hm⟩, rfl⟩
    · exact max2_le _ _ _ (by sh_omega) (by rw [h3.1]; sh_omega)

theorem tshg_le_c (v : View P2) (L : NodeID) (th : Nat) :
    tshg v L th ≤ gMin (tsGs v L th) := by
  unfold tshg; simp only
  split_ifs
  · exact min2_le_right _ _
  · exact le_rfl

theorem tshg_le_ans (v : View P2) (L : NodeID) (th : Nat)
    (hA : AnsAny v L th) : tshg v L th ≤ max2 (ans v L th + 1) v.time := by
  unfold tshg; simp only
  split_ifs
  exact min2_le_left _ _

theorem le_tshg (v : View P2) (L : NodeID) (th : Nat) (y : Nat)
    (h1 : y ≤ gMin (tsGs v L th))
    (h2 : AnsAny v L th → y ≤ max2 (ans v L th + 1) v.time) :
    y ≤ tshg v L th := by
  unfold tshg; simp only
  split_ifs with hA
  · exact min2_ge _ _ _ (h2 hA) h1
  · exact h1

theorem tshg_combine (v v' : View P2) (L L' : NodeID) (th : Nat)
    (h2 : v'.time = v.time)
    (h3 : cands v th ≠ ∅ ∧ cands v th ⊆ cands v' th)
    (h4 : ∀ h, h ∈ cands v th →
      (tsg v' L' h ≤ tsg v L h ∨
        (AnsAny v' L' th ∧ max2 (ans v' L' th + 1) v'.time ≤ tsg v L h)))
    (h5 : AnsAny v L th → AnsAny v' L' th ∧ ans v' L' th ≤ ans v L th) :
    tshg v' L' th ≤ tshg v L th := by
  obtain ⟨h0, h0m⟩ := Finset.nonempty_iff_ne_empty.mpr h3.1
  have hne : tsGs v L th ≠ ∅ :=
    Finset.nonempty_iff_ne_empty.mp ⟨_, Finset.mem_image_of_mem _ h0m⟩
  have hm := (gMin_spec _).2 hne
  obtain ⟨x, hx, hgx⟩ := Finset.mem_image.mp hm.1
  have hg' : tsg v' L' x ∈ tsGs v' L' th := Finset.mem_image_of_mem _ (h3.2 hx)
  have hne' : tsGs v' L' th ≠ ∅ := Finset.ne_empty_of_mem hg'
  have hc' := ((gMin_spec _).2 hne').2 _ hg'
  have hc : tshg v' L' th ≤ gMin (tsGs v L th) := by
    rcases h4 x hx with ha | ⟨hA', hb⟩
    · exact le_trans (tshg_le_c v' L' th) (by rw [← hgx]; exact le_trans hc' ha)
    · exact le_trans (tshg_le_ans v' L' th hA') (by rw [← hgx]; exact hb)
  apply le_tshg v L th _ hc
  intro hA
  obtain ⟨hA', hle⟩ := h5 hA
  refine le_trans (tshg_le_ans v' L' th hA') ?_
  rw [h2]
  exact max2_mono _ _ _ _ (by omega) le_rfl

theorem tick_tsg (v : View P2) (L h : NodeID)
    (hck : ∀ k, Dafny.IMap.Mem v.ex.ckreach k → v.time ≤ (v.ex.ckreach k).get!)
    (hfr : ∀ k, Dafny.IMap.Mem v.ex.fetchreach k →
      v.time ≤ (v.ex.fetchreach k).get!) :
    tsg { v with time := v.time + 1 } L h = tsg v L h := by
  have hF : fAsks { v with time := v.time + 1 } L h = fAsks v L h := by
    unfold fAsks
    apply Finset.image_congr
    intro s hs
    have := hfr _ (Finset.mem_filter.mp hs).2
    exact max2_tick _ _ (by dsimp only; sh_omega)
  have hV : vAsks { v with time := v.time + 1 } L h = vAsks v L h := by
    unfold vAsks
    apply Finset.image_congr
    intro c hc
    have := hck _ (Finset.mem_filter.mp hc).2.2
    exact max2_tick _ _ (by dsimp only; sh_omega)
  have hA : askG { v with time := v.time + 1 } L h = askG v L h := by
    unfold askG; simp only [hF, hV]; rfl
  unfold tsg; rw [hA]; rfl

theorem tshg_tick (v : View P2) (L : NodeID) (th : Nat)
    (hck : ∀ k, Dafny.IMap.Mem v.ex.ckreach k → v.time ≤ (v.ex.ckreach k).get!)
    (hfr : ∀ k, Dafny.IMap.Mem v.ex.fetchreach k →
      v.time ≤ (v.ex.fetchreach k).get!)
    (hsr : ∀ k, Dafny.IMap.Mem v.ex.stablereach k →
      v.time ≤ (v.ex.stablereach k).get!) :
    tshg { v with time := v.time + 1 } L th = tshg v L th := by
  have hTSGs : tsGs { v with time := v.time + 1 } L th = tsGs v L th := by
    unfold tsGs
    apply Finset.image_congr
    intro h _
    exact tick_tsg v L h hck hfr
  have hAny : AnsAny { v with time := v.time + 1 } L th = AnsAny v L th := rfl
  have hAns : ans { v with time := v.time + 1 } L th = ans v L th := rfl
  unfold tshg
  simp only [hTSGs, hAny, hAns]
  split_ifs with hA
  · obtain ⟨⟨x, hx, hm, he⟩, -⟩ := ans_spec v L th hA
    have := hsr _ hm
    show min2 (max2 (ans v L th + 1) (v.time + 1)) _ = _
    rw [max2_tick]
    rw [← he]; sh_omega
  · rfl

def NAnsAny (v : View P2) (th : Nat) : Prop :=
  ∃ d x : Nat, d < v.size ∧ v.alive d = true ∧ x ≥ th ∧
    Dafny.IMap.Mem v.ex.stablereach (d, x)

def NAnsIs (v : View P2) (th w : Nat) : Prop :=
  let sr := v.ex.stablereach
  (∃ d x : Nat, d < v.size ∧ v.alive d = true ∧ x ≥ th ∧
    Dafny.IMap.Mem sr (d, x) ∧ (sr (d, x)).get! = w) ∧
  (∀ d x : Nat, d < v.size ∧ v.alive d = true ∧ x ≥ th ∧
    Dafny.IMap.Mem sr (d, x) → w ≤ (sr (d, x)).get!)

noncomputable def nAns (v : View P2) (th : Nat) : Nat :=
  if NAnsAny v th then
    if h : ∃ w : Nat, NAnsIs v th w then Classical.choose h else 0
  else 0

noncomputable def dN (v : View P2) (L : NodeID) (th : Nat) : Nat :=
  let nxt := dueBound v L + v.delay + 2
  if NAnsAny v th then min2 (max2 (nAns v th + 1) v.time) nxt else nxt

theorem nAns_spec (v : View P2) (th : Nat) (h : NAnsAny v th) :
    NAnsIs v th (nAns v th) := by
  have hv : ∃ w : Nat, NAnsIs v th w := by
    obtain ⟨d0, x0, h0⟩ := h
    obtain ⟨w, ⟨⟨d, x⟩, hy, hw⟩, hmin⟩ := least_exists
      (fun a : Nat × Nat => a.1 < v.size ∧ v.alive a.1 = true ∧ a.2 ≥ th ∧
        Dafny.IMap.Mem v.ex.stablereach (a.1, a.2))
      (fun a => (v.ex.stablereach (a.1, a.2)).get!) ⟨(d0, x0), h0⟩
    exact ⟨w, ⟨d, x, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2, hw⟩,
      fun d' x' hd' => hmin (d', x') hd'⟩
  simp only [nAns, h, ↓reduceIte, hv, ↓reduceDIte]
  exact Classical.choose_spec hv

theorem nAns_mono (v v' : View P2) (th : Nat)
    (h1 : v'.size = v.size ∧ ∀ d, d < v.size → v'.alive d = v.alive d)
    (h2 : ∀ d x : Nat, d < v.size ∧ v.alive d = true ∧ x ≥ th ∧
      Dafny.IMap.Mem v.ex.stablereach (d, x) →
      Dafny.IMap.Mem v'.ex.stablereach (d, x) ∧
      (v'.ex.stablereach (d, x)).get! ≤ (v.ex.stablereach (d, x)).get!)
    (h3 : NAnsAny v th) : NAnsAny v' th ∧ nAns v' th ≤ nAns v th := by
  obtain ⟨⟨d0, x0, hd0, ha0, hx0, hm0, hv0⟩, -⟩ := nAns_spec v th h3
  obtain ⟨hm', hle⟩ := h2 d0 x0 ⟨hd0, ha0, hx0, hm0⟩
  have hd' : d0 < v'.size := by rw [h1.1]; exact hd0
  have ha' : v'.alive d0 = true := by rw [h1.2 d0 hd0]; exact ha0
  have hA' : NAnsAny v' th := ⟨d0, x0, hd', ha', hx0, hm'⟩
  refine ⟨hA', ?_⟩
  have := (nAns_spec v' th hA').2 d0 x0 ⟨hd', ha', hx0, hm'⟩
  unfold Time at *
  omega

theorem nAns_le (v : View P2) (th d x : Nat)
    (h : d < v.size ∧ v.alive d = true ∧ x ≥ th ∧
      Dafny.IMap.Mem v.ex.stablereach (d, x)) :
    NAnsAny v th ∧ nAns v th ≤ (v.ex.stablereach (d, x)).get! := by
  have hA : NAnsAny v th := ⟨d, x, h⟩
  exact ⟨hA, (nAns_spec v th hA).2 d x h⟩

theorem dN_in (v : View P2) (L : NodeID) (th : Nat)
    (hD : v.time ≤ dueBound v L + 1 ∧
      dueBound v L ≤ v.time + v.ex.params.duration + v.delay) :
    v.time ≤ dN v L th ∧ dN v L th + 1 ≤ v.time + cm v := by
  have hD1 : @LE.le Nat _ v.time (dueBound v L + 1) := hD.1
  have hD2 : @LE.le Nat _ (dueBound v L)
    (v.time + v.ex.params.duration + v.delay) := hD.2
  unfold dN cm
  simp only
  split_ifs with hne
  · have h6 := min2_le_right (max2 (nAns v th + 1) v.time)
        (dueBound v L + v.delay + 2)
    have h7 := min2_ge (max2 (nAns v th + 1) v.time)
        (dueBound v L + v.delay + 2) v.time (max2_ge_right _ _) (by sh_omega)
    constructor <;> sh_omega
  · constructor <;> sh_omega

theorem dN_mono_pure (v v' : View P2) (L L' : NodeID) (hL : L' = L) (th : Nat)
    (h1 : v'.size = v.size ∧ ∀ d, d < v.size → v'.alive d = v.alive d)
    (h2 : v'.time = v.time ∧ v'.delay = v.delay)
    (h3 : dueBound v' L ≤ dueBound v L)
    (h4 : ∀ d x : Nat, d < v.size ∧ v.alive d = true ∧ x ≥ th ∧
      Dafny.IMap.Mem v.ex.stablereach (d, x) →
      Dafny.IMap.Mem v'.ex.stablereach (d, x) ∧
      (v'.ex.stablereach (d, x)).get! ≤ (v.ex.stablereach (d, x)).get!) :
    dN v' L' th ≤ dN v L th := by
  subst L'
  have hn : dueBound v' L + v'.delay + 2 ≤ dueBound v L + v.delay + 2 := by
    rw [h2.2]; sh_omega
  unfold dN
  simp only
  by_cases hA : NAnsAny v th
  · obtain ⟨hA', hle⟩ := nAns_mono v v' th h1 h4 hA
    simp only [hA, hA', ↓reduceIte]
    apply min2_ge
    · refine le_trans (min2_le_left _ _) ?_
      rw [h2.1]; exact max2_mono _ _ _ _ (by omega) le_rfl
    · exact le_trans (min2_le_right _ _) hn
  · simp only [hA, ↓reduceIte]
    split_ifs
    · exact le_trans (min2_le_right _ _) hn
    · exact hn

theorem dN_armed (v v' : View P2) (L L' : NodeID) (hL : L' = L) (th d x : Nat)
    (h1 : v'.size = v.size ∧ ∀ d, d < v.size → v'.alive d = v.alive d)
    (h2 : v'.time = v.time ∧ v'.delay = v.delay)
    (h3 : v.time ≤ dueBound v L + 1)
    (h4 : ∀ d x : Nat, d < v.size ∧ v.alive d = true ∧ x ≥ th ∧
      Dafny.IMap.Mem v.ex.stablereach (d, x) →
      Dafny.IMap.Mem v'.ex.stablereach (d, x) ∧
      (v'.ex.stablereach (d, x)).get! ≤ (v.ex.stablereach (d, x)).get!)
    (h5 : d < v.size ∧ v.alive d = true ∧ x ≥ th ∧
      Dafny.IMap.Mem v'.ex.stablereach (d, x) ∧
      (v'.ex.stablereach (d, x)).get! ≤ v.time + v.delay) :
    dN v' L' th ≤ dN v L th := by
  subst L'
  obtain ⟨hd, ha, hx, hm, hle⟩ := h5
  have hd' : d < v'.size := by rw [h1.1]; exact hd
  have ha' : v'.alive d = true := by rw [h1.2 d hd]; exact ha
  obtain ⟨hA', hn'⟩ := nAns_le v' th d x ⟨hd', ha', hx, hm⟩
  have hD' : dN v' L th ≤ max2 (nAns v' th + 1) v'.time := by
    unfold dN; simp only [hA', ↓reduceIte]; exact min2_le_left _ _
  have hB : max2 (nAns v' th + 1) v'.time ≤ v.time + v.delay + 1 :=
    max2_le _ _ _ (by sh_omega) (by rw [h2.1]; sh_omega)
  have hlo : dN v' L th ≤ dueBound v L + v.delay + 2 := by sh_omega
  unfold dN at hD' hlo ⊢
  simp only at hD' hlo ⊢
  by_cases hA : NAnsAny v th
  · obtain ⟨-, hle2⟩ := nAns_mono v v' th h1 h4 hA
    simp only [hA, ↓reduceIte]
    simp only [hA', ↓reduceIte] at hD' hlo ⊢
    apply min2_ge _ _ _ _ hlo
    refine le_trans hD' ?_
    rw [h2.1]; exact max2_mono _ _ _ _ (by omega) le_rfl
  · simp only [hA, ↓reduceIte]
    exact hlo

theorem dN_tick (v : View P2) (L : NodeID) (th : Nat)
    (hsr : ∀ k, Dafny.IMap.Mem v.ex.stablereach k →
      v.time ≤ (v.ex.stablereach k).get!) :
    dN { v with time := v.time + 1 } L th = dN v L th := by
  have hAny : NAnsAny { v with time := v.time + 1 } th = NAnsAny v th := rfl
  have hAns : nAns { v with time := v.time + 1 } th = nAns v th := rfl
  have hDB : dueBound { v with time := v.time + 1 } L = dueBound v L := rfl
  unfold dN
  simp only [hAny, hAns, hDB]
  split_ifs with hA
  · obtain ⟨⟨d, x, -, -, -, hm, he⟩, -⟩ := nAns_spec v th hA
    have := hsr _ hm
    show min2 (max2 (nAns v th + 1) (v.time + 1)) _ = _
    rw [max2_tick]
    rw [← he]; sh_omega
  · rfl

end CoreSH
