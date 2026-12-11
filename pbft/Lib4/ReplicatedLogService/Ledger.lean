import Lib4.ReplicatedLogService.Defs

open Runtime (NodeID)
open ProtocolDefinitions (SeqNum ViewValue)
open Classical
open CoreStep

namespace ReplicatedLogServiceRestriction

theorem fold_step (wf : Runtime.Message → Bool)
    (log : SeqNum → Option ViewValue)
    (size : Nat) (k : SeqNum) : fold wf log size (k + 1) =
      (if Dafny.IMap.Mem log k then applyValue wf size
                                     (fold wf log size k) (log k).get!
       else fold wf log size k) := by
  rfl

theorem fold_agree (wf : Runtime.Message → Bool) (log1 log2 : SeqNum →
        Option ViewValue) (size : Nat)
    (k : SeqNum) (h : LogsAgreeBelow log1 log2 k) :
    fold wf log1 size k = fold wf log2 size k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h' : LogsAgreeBelow log1 log2 k := fun n hn => h n (by omega)
    rw [fold_step, fold_step, ih h']
    obtain ⟨hm, hv⟩ := h k (by omega)
    by_cases hk : Dafny.IMap.Mem log1 k
    · have hk2 := hm.1 hk
      simp only [hk, hk2, ↓reduceIte, hv hk]
    · have hk2 : ¬ Dafny.IMap.Mem log2 k := fun h2 => hk (hm.2 h2)
      simp only [hk, hk2, ↓reduceIte]

theorem fold_size (wf : Runtime.Message → Bool)
    (log : SeqNum → Option ViewValue) (size : Nat) (k : SeqNum) :
    (fold wf log size k).done.length = size := by
  induction k with
  | zero => simp [fold, initLogged]
  | succ k ih =>
    rw [fold_step]
    split
    · rw [applyValue_length, ih]
    · exact ih

theorem applyCV_prefix (wf : Runtime.Message → Bool) (size : Nat) (l : Tally)
    (cv : ClientValueCodec.ClientValue) (src : Nat) :
    ∃ t, (applyCV wf size l cv).done[src]! = l.done[src]! ++ t := by
  unfold applyCV
  split
  next hA =>
    obtain ⟨_, hlt, _, _⟩ := hA
    simp only [getElem!_def, List.getElem?_set]
    by_cases he : cv.src = src
    · subst he
      refine ⟨[cv.pay], ?_⟩
      simp [hlt]
    · exact ⟨[], by simp [he]⟩
  · exact ⟨[], by simp⟩

theorem applyValue_prefix (wf : Runtime.Message → Bool) (size : Nat) (l : Tally)
    (v : ViewValue) (src : Nat) :
    ∃ t, (applyValue wf size l v).done[src]! = l.done[src]! ++ t := by
  unfold applyValue
  split
  · exact ⟨[], by simp⟩
  · generalize ClientValueCodec.decodeBatch _ = cvs
    induction cvs generalizing l with
    | nil => exact ⟨[], by simp⟩
    | cons cv cvs ih =>
      obtain ⟨t1, h1⟩ := applyCV_prefix wf size l cv src
      obtain ⟨t2, h2⟩ := ih (applyCV wf size l cv)
      exact ⟨t1 ++ t2, by rw [List.foldl_cons, h2, h1, List.append_assoc]⟩

theorem foldl_applyCV_prefix (wf : Runtime.Message → Bool) (size : Nat)
    (cvs : List ClientValueCodec.ClientValue) (l : Tally) (src : Nat) :
    ∃ t, (cvs.foldl (applyCV wf size) l).done[src]! = l.done[src]! ++ t := by
  induction cvs generalizing l with
  | nil => exact ⟨[], by simp⟩
  | cons cv cvs ih =>
    obtain ⟨t1, h1⟩ := applyCV_prefix wf size l cv src
    obtain ⟨t2, h2⟩ := ih (applyCV wf size l cv)
    exact ⟨t1 ++ t2, by rw [List.foldl_cons, h2, h1, List.append_assoc]⟩

theorem appliesKey_grows (wf : Runtime.Message → Bool) (size : Nat) (f : Tally)
    (v : ViewValue) (src : NodeID) (cnt : Nat)
    (h : AppliesKey wf size f v src cnt) : src < size ∧ src < f.done.length ∧
      (f.done[src]!).length ≤ cnt ∧
      cnt + 1 ≤ ((applyValue wf size f v).done[src]!).length := by
  obtain ⟨x, pre, cv, post, rfl, hb, hs, hc, hA⟩ := h
  subst hs hc
  obtain ⟨hsz, hlt, hcnt, _⟩ := hA
  have hlen : (pre.foldl (applyCV wf size) f).done.length = f.done.length := by
    clear hb hlt hcnt
    induction pre generalizing f with
    | nil => rfl
    | cons p pre ih => rw [List.foldl_cons, ih, applyCV_length]
  refine ⟨hsz, by rw [← hlen]; exact hlt, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := foldl_applyCV_prefix wf size pre f cv.src
    rw [hcnt, ht]; simp
  · simp only [applyValue, hb, List.foldl_append, List.foldl_cons]
    obtain ⟨t, ht⟩ := foldl_applyCV_prefix wf size post
      (applyCV wf size (pre.foldl (applyCV wf size) f) cv) cv.src
    rw [ht]
    have hA : AppliesCV wf size (pre.foldl (applyCV wf size) f) cv :=
      ⟨hsz, hlt, hcnt, by assumption⟩
    simp only [applyCV, hA, ↓reduceIte]
    rw [getElem!_pos _ _ (by simpa using hlt), List.getElem_set_self]
    simp only [List.length_append, List.length_cons, List.length_nil]
    rw [← hcnt]
    omega

theorem appliesCV_cnt {wf : Runtime.Message → Bool} {size : Nat} {l : Tally}
    {cv : ClientValueCodec.ClientValue} (h : AppliesCV wf size l cv) :
    cv.cnt = (l.done[cv.src]!).length := h.2.2.1

theorem applyCV_count (wf : Runtime.Message → Bool) (size : Nat) (l : Tally)
    (cv : ClientValueCodec.ClientValue) (s : Nat) :
    ((applyCV wf size l cv).done[s]!).length =
      if AppliesCV wf size l cv ∧ cv.src = s then (l.done[s]!).length + 1
      else (l.done[s]!).length := by
  unfold applyCV
  by_cases hA : AppliesCV wf size l cv
  · rw [ite_eq_left hA]
    by_cases hs : cv.src = s
    · subst hs
      rw [ite_eq_left ⟨hA, rfl⟩, getElem!_pos _ _ (by simpa using hA.2.1),
        List.getElem_set_self]
      simp
    · rw [ite_eq_right (fun h => hs h.2)]
      simp only [getElem!_def, List.getElem?_set_ne hs]
  · rw [ite_eq_right hA, ite_eq_right (fun h => hA h.1)]

theorem batch_crossing (wf : Runtime.Message → Bool) (size : Nat) (s : Nat)
    (j : Nat) : ∀ (cvs : List ClientValueCodec.ClientValue) (l : Tally),
    (l.done[s]!).length ≤ j →
    j < ((cvs.foldl (applyCV wf size) l).done[s]!).length →
    ∃ pre cv post, cvs = pre ++ cv :: post ∧ cv.src = s ∧ cv.cnt = j ∧
      AppliesCV wf size (pre.foldl (applyCV wf size) l) cv := by
  intro cvs
  induction cvs with
  | nil => intro l h1 h2; exact absurd h2 (Nat.not_lt.2 h1)
  | cons cv cvs ih =>
    intro l h1 h2
    rw [List.foldl_cons] at h2
    by_cases hj : j < ((applyCV wf size l cv).done[s]!).length
    · rw [applyCV_count] at hj
      split at hj
      · next hc =>
        obtain ⟨hA, hs⟩ := hc
        refine ⟨[], cv, cvs, rfl, hs, ?_, hA⟩
        have := appliesCV_cnt hA
        subst hs
        rw [this]
        exact (Nat.le_antisymm (Nat.lt_succ_iff.mp hj) h1).symm
      · omega
    · obtain ⟨pre, cv', post, hc, hs, hcn, hA⟩ := ih _ (by omega) h2
      exact ⟨cv :: pre, cv', post, by rw [hc]; rfl, hs, hcn, hA⟩

theorem foldl_passes (wf : Runtime.Message → Bool) (size : Nat)
    (cv : ClientValueCodec.ClientValue) (hsz : cv.src < size)
    (hwf : wf cv.pay = true) :
    ∀ (cvs : List ClientValueCodec.ClientValue) (t : Tally),
      cv ∈ cvs → t.done.length = size → ((t.done[cv.src]!).length ≥ cv.cnt) →
      ((cvs.foldl (applyCV wf size) t).done[cv.src]!).length > cv.cnt := by
  intro cvs
  induction cvs with
  | nil => intro t h; simp at h
  | cons c cvs ih =>
    intro t hm hlen ht
    rw [List.foldl_cons]
    have hlen' : (applyCV wf size t c).done.length = size := by
      rw [applyCV_length, hlen]
    rcases List.mem_cons.1 hm with rfl | hm
    ·
      obtain ⟨u, hu⟩ := foldl_applyCV_prefix wf size cvs
        (applyCV wf size t cv) cv.src
      rw [hu, List.length_append]
      have h1 : ((applyCV wf size t cv).done[cv.src]!).length > cv.cnt := by
        rw [applyCV_count]
        by_cases he : (t.done[cv.src]!).length = cv.cnt
        · have hA : AppliesCV wf size t cv :=
            ⟨hsz, by rw [hlen]; exact hsz, he.symm, hwf⟩
          rw [ite_eq_left ⟨hA, rfl⟩]; omega
        · split <;> omega
      omega
    · refine ih _ hm hlen' ?_
      obtain ⟨u, hu⟩ := applyCV_prefix wf size t c cv.src
      rw [hu, List.length_append]
      omega

theorem fold_prefix (wf : Runtime.Message → Bool)
    (log : SeqNum → Option ViewValue)
    (size : Nat) (j k : SeqNum) (h : j ≤ k) (src : Nat) :
    ∃ t, (fold wf log size k).done[src]! =
      (fold wf log size j).done[src]! ++ t := by
  induction k with
  | zero => exact ⟨[], by rw [Nat.le_zero.mp h]; simp⟩
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le h with hlt | heq
    · obtain ⟨t, ht⟩ := ih (Nat.lt_succ_iff.mp hlt)
      rw [fold_step]
      split
      · obtain ⟨t2, ht2⟩ :=
            applyValue_prefix wf size (fold wf log size k) (log k).get! src
        exact ⟨t ++ t2, by rw [ht2, ht, List.append_assoc]⟩
      · exact ⟨t, ht⟩
    · exact ⟨[], by rw [heq]; simp⟩

theorem fold_monotone (wf : Runtime.Message → Bool)
    (log : SeqNum → Option ViewValue) (size : Nat) (j k : SeqNum) (h : j ≤ k) :
    let lj := fold wf log size j
    let lk := fold wf log size k
    lj.done.length = size ∧ lk.done.length = size ∧
    ∀ src : Nat, src < size → (lj.done[src]!).length ≤ (lk.done[src]!).length ∧
      (lk.done[src]!).take (lj.done[src]!).length = lj.done[src]! := by
  refine ⟨fold_size wf log size j, fold_size wf log size k, fun src _ => ?_⟩
  obtain ⟨t, ht⟩ := fold_prefix wf log size j k h src
  rw [ht]
  simp

theorem execOk_extend (wf : Runtime.Message → Bool)
    (lg lg' : SeqNum → Option ViewValue)
    (size : Nat) (xn : ExecutionLedger.Ledger) (h1 : ExecOk wf lg size xn)
    (h2 : LogExtends lg lg') : ExecOk wf lg' size xn := by
  obtain ⟨hlen, hlog, hlow, hle, hrange, hlg, hcnt⟩ := h1
  have hagree : LogsAgreeBelow lg lg' xn.exec := by
    intro n hn
    have hm := hlg n hn
    exact ⟨⟨fun _ => (h2 n hm).1, fun _ => hm⟩, fun hm' => (h2 n hm').2.symm⟩
  have hf := fold_agree wf lg lg' size xn.exec hagree
  refine ⟨?_, ?_, hlow, hle, hrange, fun n hn => (h2 n (hlg n hn)).1, ?_⟩
  · show (fold wf lg' size xn.exec).done.length = size
    rw [← hf]; exact hlen
  · intro n hn
    obtain ⟨hm, hv⟩ := hlog n hn
    exact ⟨(h2 n hm).1, by rw [hv, (h2 n hm).2]⟩
  · intro src hs
    show _ = ((fold wf lg' size xn.exec).done[src]!).length
    rw [← hf]; exact hcnt src hs

theorem executeOne_shape (wf : Runtime.Message → Bool) (size : Nat)
    (xn : ExecutionLedger.Ledger) (h : xn.exec ∈ xn.log) :
    let xn' := (ExecutionLedger.executeOne wf size xn).1
    xn'.exec = xn.exec + 1 ∧
    xn'.log = xn.log := by
  have _ := h
  exact ⟨(ExecutionLedger.executeOne_fields wf size xn).2.2.1,
    (ExecutionLedger.executeOne_fields wf size xn).1⟩

theorem ledger_expected_eq (l : ExecutionLedger.Ledger) (src : NodeID) :
    ExecutionLedger.expected l src = (l.cnts.get? src).getD 0 := by
  unfold ExecutionLedger.expected
  split
  · rename_i h; rw [NatMap.get_eq_get? _ _ h]; rfl
  · rename_i h; rw [(NatMap.get?_eq_none_iff _ _).mpr h]; rfl

theorem executeBatch_ok (wf : Runtime.Message → Bool) (size : Nat)
    (xn : ExecutionLedger.Ledger) (f : Tally)
    (cvs : List ClientValueCodec.ClientValue) (hlen : f.done.length = size)
    (hcnt : ∀ src : Nat, src < size → ExecutionLedger.expected xn src =
      (f.done[src]!).length) :
    ∀ src : Nat, src < size →
      ExecutionLedger.expected (ExecutionLedger.executeBatch wf size xn cvs).1
        src = ((cvs.foldl (applyCV wf size) f).done[src]!).length := by
  induction cvs generalizing xn f with
  | nil => exact hcnt
  | cons cv cvs ih =>
    rw [ExecutionLedger.executeBatch, List.foldl_cons]
    split
    next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      obtain ⟨⟨hsrc, hcn⟩, hwf⟩ := hc
      have hA : AppliesCV wf size f cv := by
        refine ⟨hsrc, by rw [hlen]; exact hsrc, ?_, hwf⟩
        rw [hcn]; exact hcnt _ hsrc
      apply ih
      · rw [applyCV_length, hlen]
      · intro src hs
        simp only [applyCV, hA, ↓reduceIte]
        rw [ledger_expected_eq]
        simp only [NatMap.get?_insert_eq]
        simp only [getElem!_def, List.getElem?_set]
        by_cases he : cv.src = src
        · subst he
          rw [hlen]
          simp only [hsrc, ↓reduceIte, Option.getD_some, List.length_append,
            List.length_cons, List.length_nil, hcn]
          have := hcnt _ hsrc
          rw [getElem!_def] at this
          simp_all
        · have := hcnt src hs
          rw [ledger_expected_eq, getElem!_def] at this
          have he' : src ≠ cv.src := fun h => he h.symm
          simp only [he, he', ↓reduceIte]
          exact this
    next hc =>
      have hNA : ¬ AppliesCV wf size f cv := by
        rintro ⟨hsrc, _, hcn, hwf⟩
        apply hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        refine ⟨⟨hsrc, ?_⟩, hwf⟩
        rw [hcn, hcnt _ hsrc]
      have : applyCV wf size f cv = f := by simp [applyCV, hNA]
      rw [this]
      exact ih xn f hlen hcnt

theorem executeOne_ok (wf : Runtime.Message → Bool)
    (lg : SeqNum → Option ViewValue)
    (size : Nat) (xn : ExecutionLedger.Ledger) (h1 : ExecOk wf lg size xn)
    (h2 : xn.exec ∈ xn.log) :
    let xn' := (ExecutionLedger.executeOne wf size xn).1
    ExecOk wf lg size xn' ∧
    xn'.exec = xn.exec + 1 ∧
    xn'.log = xn.log := by
  obtain ⟨hlen, hlog, hlow, hle, hrange, hlg, hcnt⟩ := h1
  obtain ⟨hm, hv⟩ := hlog _ h2
  obtain ⟨fl, -, fe, -, flow⟩ := ExecutionLedger.executeOne_fields wf size xn
  have hF : fold wf lg size (xn.exec + 1) =
      applyValue wf size (fold wf lg size xn.exec) (lg xn.exec).get! := by
    rw [fold_step]; simp only [hm, ↓reduceIte]
  have hle' : xn.low ≤ xn.exec + 1 := Nat.le_succ_of_le hle
  have hrange' : ∀ n : Nat, xn.low ≤ n ∧ n < xn.exec + 1 → n ∈ xn.log := by
    intro n ⟨hn1, hn⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hn) with h | h
    · exact hrange n ⟨hn1, h⟩
    · rw [h]; exact h2
  have hlg' : ∀ n : Nat, n < xn.exec + 1 → Dafny.IMap.Mem lg n := by
    intro n hn
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hn) with h | h
    · exact hlg n h
    · rw [h]; exact hm
  have hlen' : (fold wf lg size (xn.exec + 1)).done.length = size :=
      fold_size _ _ _ _
  refine ⟨⟨by rw [fe]; exact hlen', by rw [fl]; exact hlog,
    by rw [fl, flow]; exact hlow, by rw [fe, flow]; exact hle',
    by rw [fl, fe, flow]; exact hrange', by rw [fe]; exact hlg', ?_⟩, fe, fl⟩
  intro src hs
  show _ = ((fold wf lg size
      (ExecutionLedger.executeOne wf size xn).1.exec).done[src]!).length
  rw [fe, hF]
  unfold ExecutionLedger.executeOne
  simp only [hv]
  generalize (lg xn.exec).get! = v
  unfold applyValue
  cases v with
  | none => exact hcnt src hs
  | some x =>
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
      Option.get!_some]
    exact executeBatch_ok wf size { xn with exec := xn.exec + 1 } _ _ hlen
      hcnt src hs

theorem execute_fst (wf : Runtime.Message → Bool) (size : Nat)
    (xn : ExecutionLedger.Ledger) (budget : Nat) (stop : SeqNum) :
    (ExecutionLedger.execute wf size xn budget stop).1 =
      if budget = 0 ∨ xn.exec ∉ xn.log ∨ xn.exec ≥ stop then xn
      else (ExecutionLedger.execute wf size
                                                              (ExecutionLedger.executeOne wf size xn).1
        (budget - 1) stop).1 := by
  rw [ExecutionLedger.execute]
  split
  · rfl
  · rcases h1 : ExecutionLedger.executeOne wf size xn with ⟨l1, cs, ks⟩
    rcases h2 :
        ExecutionLedger.execute wf size l1 (budget - 1) stop with ⟨l2, cs', ks'⟩
    simp only [h2]

theorem execute_ok (wf : Runtime.Message → Bool)
    (lg : SeqNum → Option ViewValue)
    (size : Nat) (xn : ExecutionLedger.Ledger) (budget : Nat)
    (stop : SeqNum) (h : ExecOk wf lg size xn) :
    let xn' := (ExecutionLedger.execute wf size xn budget stop).1
    ExecOk wf lg size xn' ∧
    xn'.exec ≥ xn.exec ∧
    xn'.log = xn.log := by
  induction budget generalizing xn with
  | zero => rw [execute_fst]; simp only [true_or, ↓reduceIte]; exact
             ⟨h, le_refl _, by simp⟩
  | succ b ih =>
    rw [execute_fst]
    by_cases hm : xn.exec ∈ xn.log ∧ xn.exec < stop
    · have hc : ¬ (b + 1 = 0 ∨ xn.exec ∉ xn.log ∨ xn.exec ≥ stop) := by
        simp only [not_or, not_not, not_le]; exact
            ⟨Nat.succ_ne_zero _, hm.1, hm.2⟩
      simp only [hc, ↓reduceIte, Nat.add_sub_cancel]
      obtain ⟨h1', he1, hl1⟩ := executeOne_ok wf lg size xn h hm.1
      obtain ⟨h2', he2, hl2⟩ := ih _ h1'
      refine ⟨h2', ?_, hl2.trans hl1⟩
      exact le_trans (by rw [he1]; exact Nat.le_succ _) he2
    · have hc : b + 1 = 0 ∨ xn.exec ∉ xn.log ∨ xn.exec ≥ stop := by
        by_cases h' : xn.exec ∈ xn.log
        · exact Or.inr (Or.inr (Nat.le_of_not_lt fun h'' => hm ⟨h', h''⟩))
        · exact Or.inr (Or.inl h')
      simp only [hc, ↓reduceIte]
      exact ⟨h, le_refl _, by simp⟩

theorem pending_executeOne (wf : Runtime.Message → Bool) (size : Nat)
    (xn : ExecutionLedger.Ledger) (h : xn.exec ∈ xn.log) : (pending xn).card =
      (pending (ExecutionLedger.executeOne wf size xn).1).card + 1 := by
  obtain ⟨he, hl⟩ := executeOne_shape wf size xn h
  have hmem : xn.exec ∈ pending xn := by
    simp only [pending, Finset.mem_filter, Dafny.Map.mem_keys];
        exact ⟨h, le_refl _⟩
  have hp : pending (ExecutionLedger.executeOne wf size xn).1 =
      (pending xn).erase xn.exec := by
    ext k
    simp only [pending, Finset.mem_filter, Dafny.Map.mem_keys,
        Finset.mem_erase, he, hl]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h1, by omega⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, by omega⟩
  rw [hp, Finset.card_erase_of_mem hmem]
  have := Finset.card_pos.mpr ⟨_, hmem⟩
  omega

theorem execute_runs (wf : Runtime.Message → Bool) (size : Nat)
    (xn : ExecutionLedger.Ledger) (budget : Nat) (stop : SeqNum)
    (h : budget ≥ (pending xn).card) :
    let xn' := (ExecutionLedger.execute wf size xn budget stop).1
    xn'.exec ∉ xn'.log ∨ xn'.exec ≥ stop := by
  induction budget generalizing xn with
  | zero =>
    simp only [execute_fst, true_or, ↓reduceIte]
    left
    intro hm
    have hmem : xn.exec ∈ pending xn := by
      simp only [pending, Finset.mem_filter, Dafny.Map.mem_keys]; exact
          ⟨hm, le_refl _⟩
    have := Finset.card_pos.mpr ⟨_, hmem⟩
    omega
  | succ b ih =>
    rw [execute_fst]
    by_cases hm : xn.exec ∈ xn.log ∧ xn.exec < stop
    · have hc : ¬ (b + 1 = 0 ∨ xn.exec ∉ xn.log ∨ xn.exec ≥ stop) := by
        simp only [not_or, not_not, not_le]; exact
            ⟨Nat.succ_ne_zero _, hm.1, hm.2⟩
      simp only [hc, ↓reduceIte, Nat.add_sub_cancel]
      apply ih
      have := pending_executeOne wf size xn hm.1
      omega
    · have hc : b + 1 = 0 ∨ xn.exec ∉ xn.log ∨ xn.exec ≥ stop := by
        by_cases h' : xn.exec ∈ xn.log
        · exact Or.inr (Or.inr (Nat.le_of_not_lt fun h'' => hm ⟨h', h''⟩))
        · exact Or.inr (Or.inl h')
      simp only [hc, ↓reduceIte]
      by_cases h' : xn.exec ∈ xn.log
      · exact Or.inr (Nat.le_of_not_lt fun h'' => hm ⟨h', h''⟩)
      · exact Or.inl h'

theorem pending_bound (xn : ExecutionLedger.Ledger) :
    (pending xn).card ≤ xn.log.size :=
  Finset.card_filter_le _ _

theorem recordOk (wf : Runtime.Message → Bool) (lg : SeqNum → Option ViewValue)
    (size : Nat) (xn : ExecutionLedger.Ledger) (d : ExecutionLedger.Decision)
    (h1 : ExecOk wf lg size xn)
    (h3 : d.isSome = true ∧ d.get!.1 ∉ xn.log ∧ d.get!.1 ≥ xn.low →
      Dafny.IMap.Mem lg d.get!.1 ∧ (lg d.get!.1).get! = d.get!.2) :
    let xn0 := ExecutionLedger.record xn d
    ExecOk wf lg size xn0 ∧
    (∀ n, n ∈ xn0.log ↔ n ∈ xn.log ∨
        (d.isSome = true ∧ n = d.get!.1 ∧ n ≥ xn.low)) ∧
    xn0.exec = xn.exec ∧ xn0.low = xn.low ∧ xn0.cnts = xn.cnts ∧
    xn.log.keys ⊆ xn0.log.keys := by
  obtain ⟨hlen, hl, hlow, hle, hrange, hlg, hcnt⟩ := h1
  unfold ExecutionLedger.record
  by_cases hc : d.isSome = true ∧ d.get!.1 ≥ xn.low ∧ d.get!.1 ∉ xn.log
  · have hc' :
        (d.isSome && decide (d.get!.1 ≥ xn.low) && !xn.log.contains d.get!.1) =
        true := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      refine ⟨⟨hc.1, hc.2.1⟩, ?_⟩
      have := hc.2.2; rw [Dafny.Map.mem_iff_contains] at this; simpa using this
    simp only [hc', ↓reduceIte]
    obtain ⟨hm3, hv3⟩ := h3 ⟨hc.1, hc.2.2, hc.2.1⟩
    refine ⟨⟨hlen, ?_, ?_, hle, ?_, hlg, hcnt⟩, ?_, trivial,
        trivial, trivial, ?_⟩
    · intro n hn
      simp only [Dafny.Map.mem_insert] at hn
      by_cases he : n = d.get!.1
      · subst he
        refine ⟨hm3, ?_⟩
        simp only [Dafny.Map.get!, Dafny.Map.get?_insert, Option.get!_some]
        exact hv3.symm
      · have hn' : n ∈ xn.log := by tauto
        obtain ⟨a, b⟩ := hl n hn'
        refine ⟨a, ?_⟩
        simp only [Dafny.Map.get!, Dafny.Map.get?_insert_of_ne _ _ _ _ he]
        exact b
    · intro n hn
      simp only [Dafny.Map.mem_insert] at hn
      rcases hn with h | h
      · rw [h]; exact hc.2.1
      · exact hlow n h
    · intro n hn
      simp only [Dafny.Map.mem_insert]
      exact Or.inr (hrange n hn)
    · intro n
      simp only [Dafny.Map.mem_insert]
      constructor
      · rintro (h | h)
        · exact Or.inr ⟨hc.1, h, h ▸ hc.2.1⟩
        · exact Or.inl h
      · rintro (h | h)
        · exact Or.inr h
        · exact Or.inl h.2.1
    · intro n hn
      simp only [Dafny.Map.mem_keys, Dafny.Map.mem_insert] at hn ⊢
      exact Or.inr hn
  · have hc' :
        (d.isSome && decide (d.get!.1 ≥ xn.low) && !xn.log.contains d.get!.1) =
        false := by
      simp only [Bool.and_eq_false_iff, Bool.not_eq_false',
          decide_eq_false_iff_not]
      by_cases hs : d.isSome = true
      · by_cases hlo : d.get!.1 ≥ xn.low
        · right
          have : d.get!.1 ∈ xn.log := by tauto
          rwa [Dafny.Map.mem_iff_contains] at this
        · left; right; exact hlo
      · left; left; simpa using hs
    simp only [hc', Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨hlen, hl, hlow, hle, hrange, hlg, hcnt⟩, ?_, trivial, trivial,
        trivial, fun _ h => h⟩
    intro n
    constructor
    · exact Or.inl
    · rintro (h | ⟨hs, he, hlo⟩)
      · exact h
      · subst he
        by_contra hn
        exact hc ⟨hs, hlo, hn⟩

theorem stepOk (wf : Runtime.Message → Bool)
    (lg lg' : SeqNum → Option ViewValue) (size : Nat) (period : SeqNum)
    (xn : ExecutionLedger.Ledger) (d : ExecutionLedger.Decision) (run : Bool)
    (h1 : ExecOk wf lg size xn) (h2 : LogExtends lg lg')
    (h3 : d.isSome = true ∧ d.get!.1 ∉ xn.log ∧ d.get!.1 ≥ xn.low →
      Dafny.IMap.Mem lg' d.get!.1 ∧ (lg' d.get!.1).get! = d.get!.2) :
    let xn' := (ExecutionLedger.step wf size period xn d run).1
    ExecOk wf lg' size xn' ∧
    (∀ n, n ∈ xn'.log ↔ n ∈ xn.log ∨
        (d.isSome = true ∧ n = d.get!.1 ∧ n ≥ xn.low)) := by
  have hok' := execOk_extend wf lg lg' size xn h1 h2
  obtain ⟨hok0, hmem0, -⟩ := recordOk wf lg' size xn d hok' h3
  unfold ExecutionLedger.step
  cases run
  · exact ⟨hok0, hmem0⟩
  · simp only [↓reduceIte, ExecutionLedger.run]
    obtain ⟨hok1, -, hl1⟩ :=
      execute_ok wf lg' size (ExecutionLedger.record xn d)
      (ExecutionLedger.record xn d).log.size
      (ExecutionLedger.boundary (ExecutionLedger.record xn d).exec period
        (ExecutionLedger.record xn d).log.size) hok0
    refine ⟨hok1, ?_⟩
    intro n; rw [hl1]; exact hmem0 n

theorem install_ok (wf : Runtime.Message → Bool)
    (lg : SeqNum → Option ViewValue)
    (size : Nat) (xn : ExecutionLedger.Ledger) (h : SeqNum)
    (cnts : List ExecutionLedger.Counter) (h1 : ExecOk wf lg size xn)
    (h2 : cnts.length = size) (h3 : ∀ n : Nat, n < h → Dafny.IMap.Mem lg n)
    (h4 : (ReplicatedLogServiceRestriction.fold wf lg size h).done.length =
        size)
    (h5 : ∀ src : Nat, src < size → cnts[src]! =
        ((ReplicatedLogServiceRestriction.fold wf lg size h).done[src]!).length)
      :
    let xn' := ExecutionLedger.install xn h cnts
    ExecOk wf lg size xn' ∧
    xn'.exec ≥ xn.exec ∧
    xn'.exec = (if h > xn.exec then h else xn.exec) ∧
    xn'.low = (if h > xn.low then h else xn.low) ∧
    (∀ n, n ∈ xn'.log → n ∈ xn.log ∧ xn'.log.get! n = xn.log.get! n) ∧
    (∀ n, n ∈ xn.log ∧ n ≥ h → n ∈ xn'.log) ∧
    (∀ src : Nat, src < size →
      ExecutionLedger.expected xn' src ≥ ExecutionLedger.expected xn src) := by
  have _ := h4
  obtain ⟨hlen, hl, hlow, hle, hrange, hlg, hcnt⟩ := h1
  have hfs := fold_size wf lg size h
  have hget : ∀ n, n ≥ h →
      (xn.log.filter (fun n => decide (n ≥ h))).get! n = xn.log.get! n := by
    intro n hn
    simp only [Dafny.Map.get!, Dafny.Map.get?_filter, decide_eq_true_eq,
        hn, ↓reduceIte]
  unfold ExecutionLedger.install
  by_cases hx : h > xn.exec
  · have hlo : h > xn.low := Nat.lt_of_le_of_lt hle hx
    simp only [hx, ↓reduceIte, ExecutionLedger.compact, hlo]
    have hExp : ∀ src : Nat, src < size → ExecutionLedger.expected
          { xn with exec := h, cnts := ExecutionLedger.ofCounters cnts,
                    log := xn.log.filter (fun n => decide (n ≥ h)),
                    count := ⟨_, rfl⟩, low := h,
                    hi := if h > xn.hi then h else xn.hi,
                    bounded := ExecutionLedger.bounded_filter
                      { xn with exec := h,
                                cnts := ExecutionLedger.ofCounters cnts } h }
                      src =
                      cnts[src]! := by
      intro src hs
      rw [ledger_expected_eq]
      show ((ExecutionLedger.ofCounters cnts).get? src).getD 0 = _
      unfold ExecutionLedger.ofCounters
      rw [NatMap.get?_ofFn]
      simp [h2, hs]
    refine ⟨⟨hfs, ?_, ?_, le_refl _, ?_, h3, ?_⟩, Nat.le_of_lt hx, trivial,
        trivial, ?_, ?_, ?_⟩
    · intro n hn
      simp only [Dafny.Map.mem_filter, decide_eq_true_eq] at hn
      refine ⟨(hl n hn.1).1, ?_⟩
      show (xn.log.filter (fun n => decide (n ≥ h))).get! n = _
      rw [hget n hn.2]; exact (hl n hn.1).2
    · intro n hn
      simp only [Dafny.Map.mem_filter, decide_eq_true_eq] at hn
      exact hn.2
    · intro n hn
      exact absurd hn.2 (Nat.not_lt.mpr hn.1)
    · intro src hs
      rw [hExp src hs, h5 src hs]
    · intro n hn
      simp only [Dafny.Map.mem_filter, decide_eq_true_eq] at hn
      exact ⟨hn.1, hget n hn.2⟩
    · intro n hn
      simp only [Dafny.Map.mem_filter, decide_eq_true_eq]
      exact hn
    · intro src hs
      rw [hExp src hs, h5 src hs, hcnt src hs]
      exact
          ((fold_monotone wf lg size xn.exec h (Nat.le_of_lt hx)).2.2 src hs).1
  · simp only [hx, ↓reduceIte, ExecutionLedger.compact]
    by_cases hlo : h > xn.low
    · simp only [hlo, ↓reduceIte]
      refine ⟨⟨hlen, ?_, ?_, Nat.le_of_not_lt hx, ?_, hlg, hcnt⟩, le_refl _,
        trivial, trivial, ?_, ?_, ?_⟩
      · intro n hn
        simp only [Dafny.Map.mem_filter, decide_eq_true_eq] at hn
        refine ⟨(hl n hn.1).1, ?_⟩
        show (xn.log.filter (fun n => decide (n ≥ h))).get! n = _
        rw [hget n hn.2]; exact (hl n hn.1).2
      · intro n hn
        simp only [Dafny.Map.mem_filter, decide_eq_true_eq] at hn
        exact hn.2
      · intro n hn
        simp only [Dafny.Map.mem_filter, decide_eq_true_eq]
        exact ⟨hrange n ⟨Nat.le_trans (Nat.le_of_lt hlo) hn.1, hn.2⟩, hn.1⟩
      · intro n hn
        simp only [Dafny.Map.mem_filter, decide_eq_true_eq] at hn
        exact ⟨hn.1, hget n hn.2⟩
      · intro n hn
        simp only [Dafny.Map.mem_filter, decide_eq_true_eq]
        exact hn
      · intro src _
        exact le_refl _
    · simp only [hlo, ↓reduceIte]
      refine ⟨⟨hlen, hl, hlow, hle, hrange, hlg, hcnt⟩, le_refl _,
        trivial, trivial,
        fun n hn => ⟨hn, trivial⟩, fun n hn => hn.1, fun _ _ => le_refl _⟩

theorem castFold_extend (wf : Runtime.Message → Bool)
    (lg lg' : SeqNum → Option ViewValue) (size : Nat)
    (c : SeqNum × List ExecutionLedger.Counter ×
        Runtime.Message) (h1 : CastFold wf lg size c) (h2 : LogExtends lg lg') :
    CastFold wf lg' size c := by
  obtain ⟨hlen, hlg, hcnt⟩ := h1
  have hagree : LogsAgreeBelow lg lg' c.1 := by
    intro n hn
    have hm := hlg n hn
    exact ⟨⟨fun _ => (h2 n hm).1, fun _ => hm⟩, fun hm' => (h2 n hm').2.symm⟩
  have hf := fold_agree wf lg lg' size c.1 hagree
  refine ⟨hlen, fun n hn => (h2 n (hlg n hn)).1, ?_⟩
  intro src hs
  rw [← hf]; exact hcnt src hs

theorem execute_gap_aux (wf : Runtime.Message → Bool) (size : Nat)
    (xn : ExecutionLedger.Ledger) (budget : Nat) (stop : SeqNum) :
    let xn' := (ExecutionLedger.execute wf size xn budget stop).1
    xn'.exec ≥ xn.exec ∧
    (xn'.exec = xn.exec ∨ xn'.exec ≤ stop) ∧
    xn'.log = xn.log ∧
    (∀ n : Nat, xn.exec ≤ n ∧ n < xn'.exec → n ∈ xn.log) := by
  induction budget generalizing xn with
  | zero =>
    simp only [execute_fst, true_or, ↓reduceIte]
    exact ⟨le_refl _, trivial, trivial, fun n hn => absurd hn.2
        (Nat.not_lt.mpr hn.1)⟩
  | succ b ih =>
    rw [execute_fst]
    by_cases hm : xn.exec ∈ xn.log ∧ xn.exec < stop
    · have hc : ¬ (b + 1 = 0 ∨ xn.exec ∉ xn.log ∨ xn.exec ≥ stop) := by
        simp only [not_or, not_not, not_le]; exact
            ⟨Nat.succ_ne_zero _, hm.1, hm.2⟩
      simp only [hc, ↓reduceIte, Nat.add_sub_cancel]
      obtain ⟨he1, hl1⟩ := executeOne_shape wf size xn hm.1
      obtain ⟨g1, g3, g4, g5⟩ := ih (ExecutionLedger.executeOne wf size xn).1
      have hlt : xn.exec < stop := hm.2
      refine ⟨?_, ?_, g4.trans hl1, ?_⟩
      · rw [he1] at g1; exact Nat.le_of_succ_le g1
      · rcases g3 with g | g
        · right; rw [g, he1]; exact Nat.succ_le_of_lt hlt
        · exact Or.inr g
      · intro n hn
        by_cases hne : n = xn.exec
        · rw [hne]; exact hm.1
        · rw [← hl1]
          exact g5 n ⟨by rw [he1]; exact Nat.succ_le_of_lt
                          (Nat.lt_of_le_of_ne hn.1 (Ne.symm hne)),
            hn.2⟩
    · have hc : b + 1 = 0 ∨ xn.exec ∉ xn.log ∨ xn.exec ≥ stop := by
        by_cases h' : xn.exec ∈ xn.log
        · exact Or.inr (Or.inr (Nat.le_of_not_lt fun h'' => hm ⟨h', h''⟩))
        · exact Or.inr (Or.inl h')
      simp only [hc, ↓reduceIte]
      exact ⟨le_refl _, Or.inl trivial, trivial, fun n hn => absurd hn.2
          (Nat.not_lt.mpr hn.1)⟩

theorem execute_gap (wf : Runtime.Message → Bool) (size : Nat)
    (xn : ExecutionLedger.Ledger) (budget : Nat) (stop : SeqNum)
    (h : budget ≥ (pending xn).card) :
    let xn' := (ExecutionLedger.execute wf size xn budget stop).1
    xn'.exec ≥ xn.exec ∧
    (xn'.exec ∉ xn'.log ∨ xn'.exec ≥ stop) ∧
    (xn'.exec = xn.exec ∨ xn'.exec ≤ stop) ∧
    xn'.log = xn.log ∧
    (∀ n : Nat, xn.exec ≤ n ∧ n < xn'.exec → n ∈ xn.log) := by
  have hr := execute_runs wf size xn budget stop h
  obtain ⟨g1, g3, g4, g5⟩ := execute_gap_aux wf size xn budget stop
  exact ⟨g1, hr, g3, g4, g5⟩

theorem run_mono (wf : Runtime.Message → Bool) (lg : SeqNum → Option ViewValue)
    (size : Nat) (period : SeqNum) (xn : ExecutionLedger.Ledger)
    (d : ExecutionLedger.Decision) (h1 : ExecOk wf lg size xn)
    (h2 : d.isSome = true ∧ d.get!.1 ∉ xn.log ∧ d.get!.1 ≥ xn.low →
      Dafny.IMap.Mem lg d.get!.1 ∧ (lg d.get!.1).get! = d.get!.2) :
    let e0 := (exec0 wf size period xn).1
    let e1 := (runOf wf size period xn d).1
    e1.exec ≥ e0.exec ∧
    ∀ src : Nat, src < size →
      ExecutionLedger.expected e1 src ≥ ExecutionLedger.expected e0 src := by
  obtain ⟨hok0, -, hex0, -, -, hsub⟩ := recordOk wf lg size xn d h1 h2
  have hp := pending_bound xn
  have hp0 := pending_bound (ExecutionLedger.record xn d)
  have hsz : (ExecutionLedger.record xn d).log.size ≥ xn.log.size :=
      Finset.card_le_card hsub
  simp only [runOf, exec0, ExecutionLedger.run]
  generalize hB0 : ExecutionLedger.boundary xn.exec period xn.log.size = B0
  generalize hB1 :
    ExecutionLedger.boundary (ExecutionLedger.record xn d).exec period
    (ExecutionLedger.record xn d).log.size = B1
  have hB : B0 ≤ B1 := by
    rw [← hB0, ← hB1, hex0]
    unfold ExecutionLedger.boundary
    split
    · exact Nat.add_le_add_right (Nat.add_le_add_left hsz _) _
    · exact le_refl _
  obtain ⟨a1, a2, a3, a4, a5⟩ := execute_gap wf size xn xn.log.size B0 hp
  obtain ⟨b1, b2, b3, b4, b5⟩ :=
    execute_gap wf size (ExecutionLedger.record xn d)
      (ExecutionLedger.record xn d).log.size B1 hp0
  obtain ⟨c1, -, -⟩ := execute_ok wf lg size xn xn.log.size B0 h1
  obtain ⟨d1, -, -⟩ := execute_ok wf lg size (ExecutionLedger.record xn d)
    (ExecutionLedger.record xn d).log.size B1 hok0
  generalize he0 :
      (ExecutionLedger.execute wf size xn xn.log.size B0).1 = e0 at *
  generalize he1 :
    (ExecutionLedger.execute wf size (ExecutionLedger.record xn d)
    (ExecutionLedger.record xn d).log.size B1).1 = e1 at *
  rw [hex0] at b1
  have hge : e1.exec ≥ e0.exec := by
    apply Nat.le_of_not_lt
    intro hlt
    have hin : e1.exec ∈ xn.log := a5 _ ⟨b1, hlt⟩
    have hin0 : e1.exec ∈ (ExecutionLedger.record xn d).log := by
      have := hsub (by simpa using hin); simpa using this
    rw [b4] at b2
    rcases b2 with b2 | b2
    · exact b2 hin0
    · rcases a3 with a3 | a3
      · rw [a3] at hlt; exact absurd b1 (Nat.not_le.mpr hlt)
      · exact absurd
          (Nat.lt_of_lt_of_le hlt (Nat.le_trans a3 (Nat.le_trans hB b2)))
          (lt_irrefl _)
  refine ⟨hge, fun src hs => ?_⟩
  rw [c1.2.2.2.2.2.2 src hs, d1.2.2.2.2.2.2 src hs]
  exact ((fold_monotone wf lg size e0.exec e1.exec hge).2.2 src hs).1

end ReplicatedLogServiceRestriction
