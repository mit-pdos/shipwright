import Framework.Netaux.SimpleNetwork
import Framework.Measures
import Framework.Std.Lemmas

open Runtime (NodeID Time)
open Classical

namespace CoreTimer

variable {N : Type}

def stepTime (st : EnumeratedNetwork.State N) (dest : Nat) : Time :=
  if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0

def measure (st : EnumeratedNetwork.State N) (src : NodeID) (send base : Nat) :
    (Nat × Nat) × EnumeratedNetwork.Task :=
  if st.sched.time < send + 1 then
    ((base + 2, send + 1 - st.sched.time), .tickF)
  else if src ∈ st.sched.donet ∧ st.sched.donet.get! src ≥ st.sched.time then
    ((base + 1, 2), .tickF)
  else
    let bit := if src ∈ st.sched.donet then 0 else 1
    let d := stepTime st src
    let left := if d < bit + send then bit + send - d else 0
    ((base + 1, left + 1), .timeoutF src)

macro "tomega" : tactic =>
  `(tactic| first | omega | ((try unfold Time at *) <;> (try unfold NodeID at *) <;>
    omega))

theorem measure_eq (st S : EnumeratedNetwork.State N) (src : NodeID) (send base : Nat)
    (ht : S.sched.time = st.sched.time)
    (hm : src ∈ S.sched.donet ↔ src ∈ st.sched.donet)
    (hg : src ∈ st.sched.donet → S.sched.donet.get! src =
        st.sched.donet.get! src) :
    measure S src send base = measure st src send base := by
  unfold measure stepTime
  rw [ht]
  by_cases h : src ∈ st.sched.donet
  · simp only [hm, h, hg h, true_and, ite_true]
  · simp only [hm, h, false_and, ite_false]

theorem fair_tick {C Nonce : Type} (st : EnumeratedNetwork.State N)
    (tr : EnumeratedNetwork.Transition C Nonce) :
    SimpleNetwork.Fair .tickF st tr ↔
      (tr = .global .tick ∧ EnumeratedNetwork.TickOk st.sched st.nodes.length) := by
  rcases tr with g | ⟨_, _, _⟩
  · cases g <;> simp [SimpleNetwork.Fair]
  · simp [SimpleNetwork.Fair]

theorem measure_a (st : EnumeratedNetwork.State N) (src : NodeID) (send base : Nat)
    (h : st.sched.time < send + 1) :
    measure st src send base = ((base + 2, send + 1 - st.sched.time), .tickF) := by
  simp only [measure, h, ite_true]

theorem measure_b (st : EnumeratedNetwork.State N) (src : NodeID) (send base : Nat)
    (h : ¬ st.sched.time < send + 1)
    (hb : src ∈ st.sched.donet ∧ st.sched.donet.get! src ≥ st.sched.time) :
    measure st src send base = ((base + 1, 2), .tickF) := by
  simp only [measure, h, ite_false]
  rw [ite_eq_left_iff.mpr (fun h' => absurd hb h')]

theorem measure_c (st : EnumeratedNetwork.State N) (src : NodeID) (send base : Nat)
    (h : ¬ st.sched.time < send + 1)
    (hb : ¬ (src ∈ st.sched.donet ∧ st.sched.donet.get! src ≥ st.sched.time)) :
    measure st src send base = ((base + 1,
          (if stepTime st src < (if src ∈ st.sched.donet then 0 else 1) + send then
        (if src ∈ st.sched.donet then 0 else 1) + send - stepTime st src
        else 0) + 1), .timeoutF src) := by
  simp only [measure, h, ite_false]
  rw [ite_eq_right_iff.mpr (fun h' => absurd h' hb)]

theorem measure_fst (st : EnumeratedNetwork.State N) (src : NodeID) (send base : Nat) :
    base + 1 ≤ (measure st src send base).1.1 := by
  by_cases hA : st.sched.time < send + 1
  · rw [measure_a st src send base hA]; simp
  · by_cases hB : src ∈ st.sched.donet ∧ st.sched.donet.get! src ≥ st.sched.time
    · rw [measure_b st src send base hA hB]
    · rw [measure_c st src send base hA hB]

theorem timer_step {C Nonce : Type} (st S : EnumeratedNetwork.State N)
    (tr : EnumeratedNetwork.Transition C Nonce) (src : NodeID) (send send' base : Nat)
    (hsrcl : src < st.nodes.length)
    (hdle : src ∈ st.sched.donet → st.sched.donet.get! src ≤ st.sched.time)
    (htime' : S.sched.time =
      (if tr = .global .tick ∧ EnumeratedNetwork.TickOk st.sched st.nodes.length then
        st.sched.time + 1 else st.sched.time))
    (hdon : ∀ id : Nat,
      ¬ (match tr with
         | .local_ dest _ (.timeout time) => dest = id ∧ time ≤ st.sched.time
         | _ => False) →
      (id ∈ S.sched.donet ↔ id ∈ st.sched.donet) ∧
      (id ∈ st.sched.donet → S.sched.donet.get! id = st.sched.donet.get! id))
    (hdonT : match tr with
     | .local_ dest _ (.timeout time) =>
       time ≤ st.sched.time → S.sched.donet =
           (if dest ∉ st.sched.donet ∨ time > st.sched.donet.get! dest then
             st.sched.donet.insert dest time
           else st.sched.donet)
     | _ => True)
    (hsend : send' = send)
    (hto : match tr with
      | .local_ dest _ (.timeout ltime) =>
        dest = src ∧ ltime ≤ st.sched.time ∧
          (src ∈ st.sched.donet → ltime > st.sched.donet.get! src) →
          ltime ≤ send
      | _ => True) :
    let (amu, ctask) := measure st src send base
    let (amu', ctask') := measure S src send' base
    Orders.NatNat amu' amu ∨
        (¬ SimpleNetwork.Fair ctask st tr ∧ amu = amu' ∧ ctask = ctask') := by
  subst send'
  have key : Orders.NatNat (measure S src send base).1 (measure st src send base).1 ∨
      (¬ SimpleNetwork.Fair (measure st src send base).2 st tr ∧
        (measure st src send base).1 = (measure S src send base).1 ∧
        (measure st src send base).2 = (measure S src send base).2) := by
    have hpre :
        ¬ (src ∈ st.sched.donet ∧ st.sched.donet.get! src ≥ st.sched.time) →
        src < st.nodes.length ∧
          (src ∈ st.sched.donet → st.sched.time > st.sched.donet.get! src) :=
      fun hB =>
        ⟨hsrcl, fun hm => by have := hdle hm; by_contra hc; exact hB
                              ⟨hm, by tomega⟩⟩
    by_cases htick : tr = .global .tick ∧
        EnumeratedNetwork.TickOk st.sched st.nodes.length
    · obtain ⟨rfl, htok⟩ := htick
      have ht' : S.sched.time = st.sched.time + 1 := by rw [htime']; simp [htok]
      obtain ⟨hd1, hd2⟩ := hdon src (by simp)
      by_cases hA : st.sched.time < send + 1
      · rw [measure_a st src send base hA]
        by_cases hA' : S.sched.time < send + 1
        · rw [measure_a S src send base hA']
          left; right; refine ⟨rfl, ?_⟩
          show send + 1 - S.sched.time < send + 1 - st.sched.time
          tomega
        · left; left
          by_cases hB' : src ∈ S.sched.donet ∧
              S.sched.donet.get! src ≥ S.sched.time
          · rw [measure_b S src send base hA' hB'];
                show base + 1 < base + 2; omega
          · rw [measure_c S src send base hA' hB'];
                show base + 1 < base + 2; omega
      · have hA' : ¬ S.sched.time < send + 1 := by tomega
        by_cases hB : src ∈ st.sched.donet ∧
            st.sched.donet.get! src ≥ st.sched.time
        · have hB' :
              ¬ (src ∈ S.sched.donet ∧ S.sched.donet.get! src ≥ S.sched.time) :=
              by
            rintro ⟨_, h⟩; rw [hd2 hB.1] at h; have := hdle hB.1; tomega
          have hdT : st.sched.donet.get! src =
              st.sched.time := by have := hdle hB.1; tomega
          rw [measure_b st src send base hA hB, measure_c S src send base hA' hB']
          left; right; refine ⟨rfl, ?_⟩
          simp only [stepTime, hd1, hB.1, ite_true, hd2 hB.1, hdT]
          split_ifs <;> tomega
        · have hB' :
              ¬ (src ∈ S.sched.donet ∧ S.sched.donet.get! src ≥ S.sched.time) :=
              by
            rintro ⟨h1, h⟩; rw [hd1] at h1; rw [hd2 h1] at h; have :=
                                                               hdle h1; tomega
          rw [measure_c st src send base hA hB, measure_c S src send base hA' hB']
          right
          refine ⟨?_, ?_, rfl⟩
          · simp only [SimpleNetwork.Fair]
            intro h
            exact h (hpre hB)
          · simp only [stepTime, hd1]
            by_cases hm : src ∈ st.sched.donet
            · simp only [hm, ite_true, hd2 hm]
            · simp only [hm, ite_false]
    · have ht' : S.sched.time = st.sched.time := by
        rw [htime', ite_eq_right_iff.mpr (fun h => absurd h htick)]
      have hnf : ¬ SimpleNetwork.Fair .tickF st tr :=
          fun h => htick ((fair_tick st tr).mp h)
      by_cases hto' : ∃ ctx ltime, tr = .local_ src ctx (.timeout ltime) ∧
          ltime ≤ st.sched.time
      · obtain ⟨ctx, ltime, rfl, hle⟩ := hto'
        have hdT := hdonT hle
        by_cases hA : st.sched.time < send + 1
        · have hA' : S.sched.time < send + 1 := by rw [ht']; exact hA
          rw [measure_a st src send base hA, measure_a S src send base hA']
          right; refine ⟨hnf, ?_, rfl⟩
          rw [ht']
        · have hA' : ¬ S.sched.time < send + 1 := by rw [ht']; exact hA
          by_cases hB : src ∈ st.sched.donet ∧
              st.sched.donet.get! src ≥ st.sched.time
          · have hnoins :
                ¬ (src ∉ st.sched.donet ∨ ltime > st.sched.donet.get! src) := by
              rintro (h | h)
              · exact h hB.1
              · have := hB.2; tomega
            rw [ite_eq_right_iff.mpr (fun h => absurd h hnoins)] at hdT
            rw [measure_eq st S src send base ht' (by rw [hdT])
              (fun _ => by rw [hdT]), measure_b st src send base hA hB]
            right; exact ⟨hnf, rfl, rfl⟩
          · rw [measure_c st src send base hA hB]
            by_cases hins : src ∉ st.sched.donet ∨
                ltime > st.sched.donet.get! src
            · rw [ite_eq_left_iff.mpr (fun h => absurd hins h)] at hdT
              have hle2 : ltime ≤ send := by
                apply hto
                refine ⟨rfl, hle, fun hm => ?_⟩
                rcases hins with h | h
                · exact absurd hm h
                · exact h
              have hB' : ¬ (src ∈ S.sched.donet ∧ S.sched.donet.get! src ≥
                  S.sched.time) := by
                rintro ⟨_, h⟩
                rw [hdT, Dafny.Map.get!_insert_self, ht'] at h
                tomega
              rw [measure_c S src send base hA' hB']
              left; right; refine ⟨rfl, ?_⟩
              simp only [stepTime, ite_true, hdT,
                Dafny.Map.get!_insert_self, Dafny.Map.mem_insert, true_or]
              by_cases hm : src ∈ st.sched.donet
              · have hgt : ltime > st.sched.donet.get! src := by
                  rcases hins with h | h
                  · exact absurd hm h
                  · exact h
                simp only [hm, ite_true]
                split_ifs <;> tomega
              · simp only [hm, ite_false]
                split_ifs <;> tomega
            · have hnoins := hins
              rw [ite_eq_right_iff.mpr (fun h => absurd h hnoins)] at hdT
              rw [measure_eq st S src send base ht' (by rw [hdT])
                (fun _ => by rw [hdT]), measure_c st src send base hA hB]
              right; refine ⟨?_, rfl, rfl⟩
              simp only [SimpleNetwork.Fair]
              intro h
              have hm : src ∈ st.sched.donet := by
                by_contra hm; exact hins (Or.inl hm)
              have hgt := (h (hpre hB)).2.2 hm
              exact hins (Or.inr hgt)
      · have hnd := hdon src (by
          rcases tr with g | ⟨dest, ctx, l⟩
          · simp
          · cases l with
            | timeout ltime =>
              simp only
              rintro ⟨rfl, h⟩
              exact hto' ⟨ctx, ltime, rfl, h⟩
            | _ => simp)
        rw [measure_eq st S src send base ht' hnd.1 hnd.2]
        right; refine ⟨?_, rfl, rfl⟩
        by_cases hA : st.sched.time < send + 1
        · rw [measure_a st src send base hA]; exact hnf
        · by_cases hB : src ∈ st.sched.donet ∧
              st.sched.donet.get! src ≥ st.sched.time
          · rw [measure_b st src send base hA hB]; exact hnf
          · rw [measure_c st src send base hA hB]
            simp only [SimpleNetwork.Fair]
            intro h
            have h' := h (hpre hB)
            rcases tr with g | ⟨dest, ctx, l⟩
            · exact h'
            · cases l with
              | timeout ltime =>
                obtain ⟨hd, hlt, _⟩ := h'
                subst hd
                exact hto' ⟨ctx, ltime, rfl, hlt⟩
              | _ => exact h'
  revert key
  rcases measure st src send base with ⟨amu, ctask⟩
  rcases measure S src send base with ⟨amu', ctask'⟩
  exact id

end CoreTimer
