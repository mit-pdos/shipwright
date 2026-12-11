import Lib4.ReplicatedLogService.Spec

open Runtime (NodeID)
open ProtocolDefinitions (SeqNum ViewValue Counter)
open Classical

namespace AbstractReplicatedLogService

theorem applyCV_done_length (wf : Runtime.Message → Bool) (size : Nat) (l : Tally)
    (cv : ClientValueCodec.ClientValue) :
    (applyCV wf size l cv).done.length = l.done.length := by
  unfold applyCV
  split <;> simp

theorem foldl_applyCV_length (wf : Runtime.Message → Bool) (size : Nat) :
    ∀ (cvs : List ClientValueCodec.ClientValue) (l : Tally),
    (cvs.foldl (applyCV wf size) l).done.length = l.done.length := by
  intro cvs
  induction cvs with
  | nil => intro l; rfl
  | cons cv cvs ih => intro l; rw [List.foldl_cons, ih, applyCV_done_length]

theorem fold_length (wf : Runtime.Message → Bool) (log : SeqNum → Option ViewValue)
    (size : Nat) : ∀ k : SeqNum, (fold wf log size k).done.length = size := by
  intro k
  induction k with
  | zero => simp [fold, initLogged]
  | succ k ih =>
    show (if Dafny.IMap.Mem log k then applyValue wf size (fold wf log size k)
      (log k).get! else fold wf log size k).done.length = size
    split
    · unfold applyValue
      split
      · exact ih
      · rw [foldl_applyCV_length, ih]
    · exact ih

theorem executeBatch_tally (wf : Runtime.Message → Bool) (size : Nat) :
    ∀ (cvs : List ClientValueCodec.ClientValue) (xn : ExecutionLedger.Ledger)
      (f : Tally), f.done.length = size →
    (∀ src : Nat, src < size → ExecutionLedger.expected xn src =
      (f.done[src]!).length) →
    (∀ src : Nat, src < size →
      ExecutionLedger.expected (ExecutionLedger.executeBatch wf size xn cvs).1 src =
        ((cvs.foldl (applyCV wf size) f).done[src]!).length) ∧
    (ExecutionLedger.executeBatch wf size xn cvs).2.1 = batchCmds wf size f cvs := by
  intro cvs
  induction cvs with
  | nil => intro xn f _ hcnt; exact ⟨hcnt, rfl⟩
  | cons cv cvs ih =>
    intro xn f hlen hcnt
    rw [ExecutionLedger.executeBatch, List.foldl_cons, batchCmds]
    have hiff : (decide (cv.src < size) && cv.cnt == ExecutionLedger.expected xn cv.src
        && wf cv.pay) = true ↔ AppliesCV wf size f cv := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      constructor
      · rintro ⟨⟨hs, hc⟩, hw⟩
        exact ⟨hs, by rw [hlen]; exact hs, by rw [hc, hcnt _ hs], hw⟩
      · rintro ⟨hs, -, hc, hw⟩
        exact ⟨⟨hs, by rw [hc, hcnt _ hs]⟩, hw⟩
    split
    next hc =>
      have hA := hiff.1 hc
      have hcnt' : ∀ src : Nat, src < size → ExecutionLedger.expected
          { xn with cnts := xn.cnts.insert cv.src (cv.cnt + 1) } src =
          ((applyCV wf size f cv).done[src]!).length := by
        intro src hs
        rw [ExecutionLedger.expected_insert]
        simp only [applyCV, hA, ↓reduceIte]
        simp only [getElem!_def, List.getElem?_set]
        by_cases he : src = cv.src
        · subst he
          rw [hlen]
          simp only [hs, ↓reduceIte, List.length_append,
            List.length_cons, List.length_nil, hA.2.2.1]
          have := hcnt _ hs
          rw [getElem!_def] at this
          simp_all
        · have := hcnt src hs
          rw [getElem!_def] at this
          have he' : cv.src ≠ src := fun h => he h.symm
          simp only [he, he', ↓reduceIte]
          exact this
      obtain ⟨i1, i2⟩ := ih _ _ (by rw [applyCV_done_length, hlen]) hcnt'
      refine ⟨i1, ?_⟩
      simp only [cmdCV, hA, ↓reduceIte, List.singleton_append, i2]
    next hc =>
      have hNA : ¬ AppliesCV wf size f cv := fun h => hc (hiff.2 h)
      have hf : applyCV wf size f cv = f := by simp [applyCV, hNA]
      obtain ⟨i1, i2⟩ := ih xn f hlen hcnt
      rw [hf]
      refine ⟨i1, ?_⟩
      simp only [cmdCV, hNA, ↓reduceIte, List.nil_append, i2]

theorem cmdsOf_nil (wf : Runtime.Message → Bool) (lg : SeqNum → Option ViewValue)
    (size : Nat) (a b : SeqNum) (h : b ≤ a) : cmdsOf wf lg size a b = [] := by
  rw [cmdsOf]
  simp [h]

theorem cmdsOf_cons (wf : Runtime.Message → Bool) (lg : SeqNum → Option ViewValue)
    (size : Nat) (a b : SeqNum) (h : a < b) :
    cmdsOf wf lg size a b = slotCmds wf lg size a ++ cmdsOf wf lg size (a + 1) b := by
  rw [cmdsOf]
  simp [Nat.not_le.2 h]

def ledgerOf (c : NodeID → Counter) (size : Nat) : ExecutionLedger.Ledger :=
  { ExecutionLedger.init with cnts := ExecutionLedger.ofCounters (counterList c size) }

theorem expected_ledgerOf (c : NodeID → Counter) (size : Nat) (src : NodeID)
    (h : src < size) : ExecutionLedger.expected (ledgerOf c size) src = c src := by
  rw [ExecutionLedger.expected_eq_get?]
  show ((ExecutionLedger.ofCounters (counterList c size)).get? src).getD 0 = _
  unfold ExecutionLedger.ofCounters counterList
  rw [NatMap.get?_ofFn]
  simp [h]

theorem slotCmds_eq (wf : Runtime.Message → Bool) (lg : SeqNum → Option ViewValue)
    (size : Nat) (k : SeqNum) :
    slotCmds wf lg size k =
      (ExecutionLedger.executeBatch wf size
        (ledgerOf (cntsAt wf lg size k) size)
        (if Dafny.IMap.Mem lg k then
          match (lg k).get! with
          | some x => ClientValueCodec.decodeBatch x
          | none => []
        else [])).2.1 := by
  have h := fun cvs => (executeBatch_tally wf size cvs (ledgerOf (cntsAt wf lg size k) size)
    (fold wf lg size k) (fold_length wf lg size k)
    (fun src hs => expected_ledgerOf _ size src hs)).2
  unfold slotCmds
  by_cases hm : Dafny.IMap.Mem lg k
  · rw [ite_eq_left hm, ite_eq_left hm]
    cases hv : (lg k).get! with
    | none => rfl
    | some x => exact (h _).symm
  · rw [ite_eq_right hm, ite_eq_right hm]
    rfl

theorem fold_congr (wf : Runtime.Message → Bool) (lg lg' : SeqNum → Option ViewValue)
    (size : Nat) : ∀ e : SeqNum, (∀ n : Nat, n < e → lg' n = lg n) →
    fold wf lg' size e = fold wf lg size e := by
  intro e
  induction e with
  | zero => intro _; rfl
  | succ e ih =>
    intro h
    show (if Dafny.IMap.Mem lg' e then applyValue wf size (fold wf lg' size e) (lg' e).get!
      else fold wf lg' size e) =
      (if Dafny.IMap.Mem lg e then applyValue wf size (fold wf lg size e) (lg e).get!
      else fold wf lg size e)
    have he : lg' e = lg e := h e (by omega)
    rw [ih (fun n hn => h n (by omega))]
    have hm : Dafny.IMap.Mem lg' e ↔ Dafny.IMap.Mem lg e := by
      unfold Dafny.IMap.Mem; rw [he]
    by_cases hx : Dafny.IMap.Mem lg e
    · rw [ite_eq_left hx, ite_eq_left (hm.2 hx), he]
    · rw [ite_eq_right hx, ite_eq_right (fun h => hx (hm.1 h))]

theorem cntsAt_congr (wf : Runtime.Message → Bool) (lg lg' : SeqNum → Option ViewValue)
    (size : Nat) (e : SeqNum) (h : ∀ n : Nat, n < e → lg' n = lg n) :
    cntsAt wf lg' size e = cntsAt wf lg size e := by
  unfold cntsAt; rw [fold_congr wf lg lg' size e h]

end AbstractReplicatedLogService
