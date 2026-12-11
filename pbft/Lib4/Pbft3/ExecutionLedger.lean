import Lib4.Pbft3.ClientValueCodec
import Lib4.Pbft3.NatMap

open Runtime (NodeID)
open ProtocolDefinitions (SeqNum ViewValue)

namespace ExecutionLedger

abbrev Counter := ProtocolDefinitions.Counter

abbrev Key := NodeID × Counter

abbrev Command := Key × Runtime.Message

abbrev Decision :=
    Option (SeqNum × ViewValue)

structure Ledger where
  log : Dafny.Map SeqNum ViewValue
  count : {n : Nat // n = log.size}
  exec : SeqNum
  cnts : NatMap Counter
  hi : SeqNum
  low : SeqNum
  bounded : ∀ k, k ∈ log → k < hi
  deriving DecidableEq, Repr

def Ledger.getQ (l : Ledger) (k : SeqNum) : Option ViewValue :=
  if k ≥ l.hi then none else l.log.get? k

theorem getQ_eq (l : Ledger) (k : SeqNum) : l.getQ k = l.log.get? k := by
  unfold Ledger.getQ
  split
  · next h =>
    exact ((Dafny.Map.get?_eq_none_iff _ _).2
      (fun hm => absurd (l.bounded k hm) (Nat.not_lt.2 h))).symm
  · rfl

def Ledger.containsQ (l : Ledger) (k : SeqNum) : Bool :=
  decide (k < l.hi) && l.log.contains k

theorem containsQ_eq (l : Ledger) (k : SeqNum) :
    l.containsQ k = l.log.contains k := by
  unfold Ledger.containsQ Dafny.Map.contains
  rw [← getQ_eq]
  unfold Ledger.getQ
  by_cases h : k ≥ l.hi
  · simp [h]
  · have hk : k < l.hi := by dsimp only [SeqNum] at *; omega
    simp [h, hk]

theorem bounded_insert (l : Ledger) (s : SeqNum) (v : ViewValue) :
    ∀ k, k ∈ l.log.insert s v → k < (if s + 1 > l.hi then s + 1 else l.hi) := by
  intro k hk
  rw [Dafny.Map.mem_insert] at hk
  rcases hk with rfl | hk
  · dsimp only [SeqNum] at *; split <;> omega
  · have := l.bounded k hk; dsimp only [SeqNum] at *; split <;> omega

theorem bounded_filter (l : Ledger) (h : SeqNum) :
    ∀ k, k ∈ l.log.filter (fun n => decide (n ≥ h)) →
      k < (if h > l.hi then h else l.hi) := by
  intro k hk
  rw [Dafny.Map.mem_filter] at hk
  have := l.bounded k hk.1; dsimp only [SeqNum] at *; split <;> omega

def init : Ledger :=
  { log := Dafny.Map.empty, count := ⟨0, rfl⟩, exec := 0,
      cnts := NatMap.empty, hi := 0, low := 0,
      bounded := fun k hk => absurd hk (Dafny.Map.not_mem_empty k) }

instance : Inhabited Ledger := ⟨init⟩

def expected (l : Ledger) (src : NodeID) : Counter :=
  if h : src ∈ l.cnts then l.cnts.get src h else 0

def expectedImpl (l : Ledger) (src : NodeID) : Counter :=
  l.cnts.getD src 0

@[csimp] theorem expected_eq_impl : @expected = @expectedImpl := by
  funext l src
  exact NatMap.dite_mem_get l.cnts src 0

def counters (l : Ledger) (size : NodeID) : List Counter :=
  Dafny.Seq.gen size (fun i : Fin size => expected l i)

def ofCounters (cnts : List Counter) : NatMap Counter :=
  NatMap.ofFn cnts.length (fun i => cnts[i]!)

def ofCountersImpl (cnts : List Counter) : NatMap Counter :=
  ⟨(cnts.map some).toArray, by
    cases h : cnts.reverse with
    | nil => simp [List.reverse_eq_nil_iff.mp h]
    | cons x xs =>
      have : cnts = (x :: xs).reverse := by rw [← h, List.reverse_reverse]
      subst this
      simp [Array.back?_eq_getElem?]⟩

theorem ofCounters_eq_impl_pt (cnts : List Counter) :
    ofCounters cnts = ofCountersImpl cnts := by
  apply NatMap.arr_injective
  simp only [ofCounters, ofCountersImpl, NatMap.ofFn]
  apply Array.ext
  · simp
  · intro i h1 h2
    simp at h1
    simp [h1]

@[csimp] theorem ofCounters_eq_impl : @ofCounters = @ofCountersImpl := by
  funext cnts
  exact ofCounters_eq_impl_pt cnts

def record (l : Ledger) (d : Decision) : Ledger :=
  if d.isSome && decide (d.get!.1 ≥ l.low) && !l.log.contains d.get!.1 then
    { l with log := l.log.insert d.get!.1 d.get!.2,
             count := ⟨_, rfl⟩,
             hi := if d.get!.1 + 1 > l.hi then d.get!.1 + 1 else l.hi,
             bounded := bounded_insert l _ _ }
  else
    l

def logInsertFresh (log : Dafny.Map SeqNum ViewValue)
    (k : SeqNum) (v : ViewValue) (h : k ∉ log) : Dafny.Map SeqNum ViewValue :=
  ⟨(⟨k, v⟩ : Σ _ : SeqNum, ViewValue) ::ₘ Finmap.entries log, by
    rw [← Finmap.entries_insert_of_notMem h]
    exact (Finmap.insert k v log).nodupKeys⟩

theorem logInsertFresh_eq (log : Dafny.Map SeqNum ViewValue)
    (k : SeqNum) (v : ViewValue)
    (h : k ∉ log) : logInsertFresh log k v h = log.insert k v :=
  Finmap.ext (Finmap.entries_insert_of_notMem (β := fun _ : SeqNum => ViewValue)
    h).symm

def recordImpl (l : Ledger) (d : Decision) : Ledger :=
  match d with
  | none => l
  | some (s, v) =>
    if s ≥ l.low then
      if h : (l.getQ s).isSome then l
      else
        { l with
          log := logInsertFresh l.log s v (fun hm => h (getQ_eq l s ▸
              (Dafny.Map.mem_iff_get?_isSome _ _).1 hm)),
          count := ⟨l.count.1 + 1, by
            rw [logInsertFresh_eq, Dafny.Map.size_insert_of_not_mem _ _ _
              (fun hm => h (getQ_eq l s ▸
                (Dafny.Map.mem_iff_get?_isSome _ _).1 hm)),
              l.count.2]⟩,
          hi := if s + 1 > l.hi then s + 1 else l.hi,
          bounded := by rw [logInsertFresh_eq]; exact bounded_insert l s v }
    else l

@[csimp] theorem record_eq_impl : @record = @recordImpl := by
  funext l d
  rcases d with _ | ⟨s, v⟩
  · rfl
  · by_cases hlow : s ≥ l.low
    · cases hg : l.log.get? s with
      | some w =>
        have hc : l.log.contains s = true := by simp [Dafny.Map.contains, hg]
        simp [record, recordImpl, hlow, hc, hg, getQ_eq]
      | none =>
        have hc : l.log.contains s = false := by simp [Dafny.Map.contains, hg]
        have hm : s ∉ l.log := (Dafny.Map.get?_eq_none_iff _ _).1 hg
        simp only [record, recordImpl, hlow, hc, hg, getQ_eq,
          Option.isSome_some, Option.get!_some, decide_true, Bool.not_false,
          Bool.and_self, ite_true, Option.isSome_none, Bool.false_eq_true,
          dite_false]
        congr 1
        · exact (logInsertFresh_eq _ _ _ _).symm
        · rw [Subtype.heq_iff_coe_eq (fun x => by rw [logInsertFresh_eq])]
          show (l.log.insert s v).size = l.count.1 + 1
          rw [Dafny.Map.size_insert_of_not_mem _ _ _ hm, l.count.2]
        · exact proof_irrel_heq _ _
    · simp [record, recordImpl, hlow]

def compact (l : Ledger) (h : SeqNum) : Ledger :=
  if h > l.low then
    { l with log := l.log.filter (fun n => decide (n ≥ h)), count := ⟨_, rfl⟩,
             low := h, hi := if h > l.hi then h else l.hi,
             bounded := bounded_filter l h }
  else
    l

def install (l : Ledger) (h : SeqNum) (cnts : List Counter) : Ledger :=
  if h > l.exec then
    compact { l with exec := h, cnts := ofCounters cnts } h
  else
    compact l h

def boundary (exec : SeqNum) (period : SeqNum) (budget : Nat) : SeqNum :=
  if period = 0 then exec + budget + 1 else exec + period - exec % period

def executeBatch (wf : Runtime.Message → Bool) (size : NodeID) (l : Ledger) :
    List ClientValueCodec.ClientValue → Ledger × List Command × List Key
  | [] => (l, [], [])
  | cv :: cvs =>
    if decide (cv.src < size) && cv.cnt == expected l cv.src && wf cv.pay then
      let r := executeBatch wf size
        { l with cnts := l.cnts.insert cv.src (cv.cnt + 1) } cvs
      (r.1, ((cv.src, cv.cnt), cv.pay) :: r.2.1, (cv.src, cv.cnt) :: r.2.2)
    else
      executeBatch wf size l cvs

def executeOne (wf : Runtime.Message → Bool)
    (size : NodeID) (l : Ledger) : Ledger × List Command × List Key :=
  let v := l.log.get! l.exec
  let l1 := { l with exec := l.exec + 1 }
  if v.isNone then
    (l1, [], [])
  else
    executeBatch wf size l1 (ClientValueCodec.decodeBatch v.get!)

def execute (wf : Runtime.Message → Bool) (size : NodeID)
    (l : Ledger) (budget : Nat)
    (stop : SeqNum) : Ledger × List Command × List Key :=
  if _h : budget = 0 ∨ l.exec ∉ l.log ∨ l.exec ≥ stop then
    (l, [], [])
  else
    let (l1, cs, ks) := executeOne wf size l
    let (l2, cs', ks') := execute wf size l1 (budget - 1) stop
    (l2, cs ++ cs', ks ++ ks')
termination_by budget
decreasing_by omega

def executeOneWith (wf : Runtime.Message → Bool)
    (size : NodeID) (l : Ledger) (v : ViewValue) :
    Ledger × List Command × List Key :=
  let l1 := { l with exec := l.exec + 1 }
  if v.isNone then
    (l1, [], [])
  else
    executeBatch wf size l1 (ClientValueCodec.decodeBatch v.get!)

theorem executeOne_eq_with (wf : Runtime.Message → Bool)
    (size : NodeID) (l : Ledger) (v : ViewValue)
    (h : l.log.get? l.exec = some v) :
    executeOne wf size l = executeOneWith wf size l v := by
  unfold executeOne executeOneWith Dafny.Map.get!
  rw [h]
  rfl

@[inline] def appendR {α : Type} (l m : List α) : List α :=
  match m with
  | [] => l
  | _ :: _ => l ++ m

@[simp] theorem appendR_eq {α : Type} (l m : List α) : appendR l m = l ++ m := by
  cases m <;> simp [appendR]

def executeImpl (wf : Runtime.Message → Bool) (size : NodeID)
    (l : Ledger) (budget : Nat)
    (stop : SeqNum) : Ledger × List Command × List Key :=
  match budget with
  | 0 => (l, [], [])
  | b + 1 =>
    if l.exec ≥ stop then (l, [], [])
    else
      match l.getQ l.exec with
      | none => (l, [], [])
      | some v =>
        let (l1, cs, ks) := executeOneWith wf size l v
        let (l2, cs', ks') := executeImpl wf size l1 b stop
        (l2, appendR cs cs', appendR ks ks')

@[csimp] theorem execute_eq_impl : @execute = @executeImpl := by
  funext wf size l budget stop
  induction budget generalizing l with
  | zero => rw [execute]; simp [executeImpl]
  | succ b ih =>
    rw [execute]
    by_cases hs : l.exec ≥ stop
    · simp [executeImpl, hs]
    · cases hg : l.log.get? l.exec with
      | none =>
        have hm : l.exec ∉ l.log := (Dafny.Map.get?_eq_none_iff _ _).1 hg
        simp [executeImpl, getQ_eq, hs, hm, hg]
      | some v =>
        have hm : l.exec ∈ l.log :=
          (Dafny.Map.mem_iff_get?_isSome _ _).2 (by simp [hg])
        have hd : ¬ (b + 1 = 0 ∨ l.exec ∉ l.log ∨ l.exec ≥ stop) := by
          simp [hm, hs]
        rw [dite_eq_right_of_eq_false (eq_false hd),
          executeOne_eq_with wf size l v hg]
        simp only [executeImpl, getQ_eq, hs, hg, ite_false, Nat.add_sub_cancel,
          ih, appendR_eq]

def run (wf : Runtime.Message → Bool) (size : NodeID) (period : SeqNum)
    (l : Ledger) : Ledger × List Command × List Key :=
  execute wf size l l.log.size
    (ExecutionLedger.boundary l.exec period l.log.size)

def above (log : Dafny.Map SeqNum ViewValue) (e : SeqNum) : Nat :=
  (log.keys.filter (fun k => e ≤ k)).card

theorem above_le_size (log : Dafny.Map SeqNum ViewValue) (e : SeqNum) :
    above log e ≤ log.size :=
  Finset.card_filter_le _ _

theorem above_succ (log : Dafny.Map SeqNum ViewValue) (e : SeqNum)
    (h : e ∈ log) : above log (e + 1) + 1 = above log e := by
  unfold above
  have hs : log.keys.filter (fun k => e ≤ k) =
      insert e (log.keys.filter (fun k => e + 1 ≤ k)) := by
    ext k
    simp only [Finset.mem_filter, Dafny.Map.mem_keys, Finset.mem_insert]
    constructor
    · intro ⟨hk, hle⟩
      by_cases hke : k = e
      · exact Or.inl hke
      · refine Or.inr ⟨hk, ?_⟩
        dsimp only [SeqNum] at *
        omega
    · rintro (hke | ⟨hk, hle⟩)
      · subst hke; exact ⟨h, Nat.le_refl _⟩
      · refine ⟨hk, ?_⟩
        dsimp only [SeqNum] at *
        omega
  rw [hs, Finset.card_insert_of_notMem (by simp)]

theorem above_zero (log : Dafny.Map SeqNum ViewValue) (e : SeqNum)
    (h : above log e = 0) : e ∉ log := by
  intro hm
  have := above_succ log e hm
  dsimp only [SeqNum] at *
  omega

theorem executeBatch_fields (wf : Runtime.Message → Bool) (size : NodeID)
    (l : Ledger) (cvs : List ClientValueCodec.ClientValue) :
    (executeBatch wf size l cvs).1.log = l.log ∧
    (executeBatch wf size l cvs).1.count.1 = l.count.1 ∧
    (executeBatch wf size l cvs).1.exec = l.exec ∧
    (executeBatch wf size l cvs).1.hi = l.hi ∧
    (executeBatch wf size l cvs).1.low = l.low := by
  induction cvs generalizing l with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cons cv cvs ih =>
    rw [executeBatch]
    by_cases hc : (decide (cv.src < size) && cv.cnt == expected l cv.src &&
        wf cv.pay) = true
    · rw [ite_eq_left hc]; exact ih _
    · rw [ite_eq_right hc]; exact ih _

theorem executeOneWith_fields (wf : Runtime.Message → Bool) (size : NodeID)
    (l : Ledger) (v : ViewValue) : (executeOneWith wf size l v).1.log = l.log ∧
    (executeOneWith wf size l v).1.count.1 = l.count.1 ∧
    (executeOneWith wf size l v).1.exec = l.exec + 1 ∧
    (executeOneWith wf size l v).1.hi = l.hi ∧
    (executeOneWith wf size l v).1.low = l.low := by
  unfold executeOneWith
  by_cases hv : v.isNone = true
  · rw [ite_eq_left hv]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rw [ite_eq_right hv]; exact executeBatch_fields wf size _ _

theorem executeOne_fields (wf : Runtime.Message → Bool) (size : NodeID)
    (l : Ledger) : (executeOne wf size l).1.log = l.log ∧
    (executeOne wf size l).1.count.1 = l.count.1 ∧
    (executeOne wf size l).1.exec = l.exec + 1 ∧
    (executeOne wf size l).1.hi = l.hi ∧
    (executeOne wf size l).1.low = l.low := by
  unfold executeOne
  by_cases hv : (l.log.get! l.exec).isNone = true
  · rw [ite_eq_left hv]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rw [ite_eq_right hv]; exact executeBatch_fields wf size _ _

theorem expected_eq_get? (l : Ledger) (src : NodeID) :
    expected l src = (l.cnts.get? src).getD 0 := by
  rw [expected_eq_impl]; rfl

theorem expected_insert (l : Ledger) (src : NodeID) (c : Counter) (s : NodeID) :
    expected { l with cnts := l.cnts.insert src c } s =
      if s = src then c else expected l s := by
  rw [expected_eq_get?, expected_eq_get?, NatMap.get?_insert_eq]
  split <;> rfl

theorem executeBatch_expected_mono (wf : Runtime.Message → Bool)
    (size : NodeID) (s : NodeID) :
    ∀ (cvs : List ClientValueCodec.ClientValue) (l : Ledger),
      expected (executeBatch wf size l cvs).1 s ≥ expected l s := by
  intro cvs
  induction cvs with
  | nil => intro l; exact Nat.le_refl _
  | cons cv cvs ih =>
    intro l
    rw [executeBatch]
    split
    next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      refine Nat.le_trans ?_ (ih _)
      rw [expected_insert]
      split
      · next hs => subst hs; rw [← hc.1.2]; exact Nat.le_succ _
      · exact Nat.le_refl _
    next => exact ih l

theorem executeBatch_keys_below (wf : Runtime.Message → Bool) (size : NodeID) :
    ∀ (cvs : List ClientValueCodec.ClientValue) (l : Ledger),
      ∀ k ∈ (executeBatch wf size l cvs).2.2,
        expected (executeBatch wf size l cvs).1 k.1 > k.2 := by
  intro cvs
  induction cvs with
  | nil => intro l k hk; simp [executeBatch] at hk
  | cons cv cvs ih =>
    intro l k hk
    rw [executeBatch] at hk ⊢
    split at hk
    next hc =>
      rw [ite_eq_left hc]
      rcases List.mem_cons.1 hk with rfl | hk
      · refine Nat.lt_of_lt_of_le ?_
          (executeBatch_expected_mono wf size cv.src cvs _)
        rw [expected_insert, ite_eq_left rfl]
        exact Nat.lt_succ_self _
      · exact ih _ k hk
    next hc =>
      rw [ite_eq_right hc]
      exact ih l k hk

theorem executeOneWith_log (wf : Runtime.Message → Bool) (size : NodeID)
    (l : Ledger) (v : ViewValue) : (executeOneWith wf size l v).1.log = l.log ∧
      (executeOneWith wf size l v).1.exec = l.exec + 1 :=
  ⟨(executeOneWith_fields wf size l v).1,
    (executeOneWith_fields wf size l v).2.2.1⟩

theorem executeImpl_budget (wf : Runtime.Message → Bool) (size : NodeID)
    (stop : SeqNum) : ∀ (b : Nat) (l : Ledger) (c : Nat), b ≤ c →
      (stop ≤ l.exec + b ∨ above l.log l.exec ≤ b) →
      executeImpl wf size l c stop = executeImpl wf size l b stop := by
  intro b
  induction b with
  | zero =>
    intro l c _ hb
    cases c with
    | zero => rfl
    | succ c =>
      by_cases hs : l.exec ≥ stop
      · simp [executeImpl, hs]
      · have hz : above l.log l.exec = 0 := by
          dsimp only [SeqNum] at *
          omega
        have hg : l.log.get? l.exec = none :=
          (Dafny.Map.get?_eq_none_iff _ _).2 (above_zero _ _ hz)
        simp [executeImpl, getQ_eq, hs, hg]
  | succ b ih =>
    intro l c hc hb
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    by_cases hs : l.exec ≥ stop
    · simp [executeImpl, hs]
    · cases hg : l.log.get? l.exec with
      | none => simp [executeImpl, getQ_eq, hs, hg]
      | some v =>
        have hm : l.exec ∈ l.log :=
          (Dafny.Map.mem_iff_get?_isSome _ _).2 (by simp [hg])
        obtain ⟨hlog, hexec⟩ := executeOneWith_log wf size l v
        have hsuff : stop ≤ (executeOneWith wf size l v).1.exec + b ∨
            above (executeOneWith wf size l v).1.log
              (executeOneWith wf size l v).1.exec ≤ b := by
          rw [hlog, hexec]
          have := above_succ l.log l.exec hm
          dsimp only [SeqNum] at *
          omega
        simp only [executeImpl, getQ_eq, hs, hg, ite_false,
          ih (executeOneWith wf size l v).1 c' (by omega) hsuff]

def runImpl (wf : Runtime.Message → Bool) (size : NodeID) (period : SeqNum)
    (l : Ledger) : Ledger × List Command × List Key :=
  if period = 0 then
    let n := l.count.1
    execute wf size l n (ExecutionLedger.boundary l.exec period n)
  else
    let stop := l.exec + period - l.exec % period
    execute wf size l (stop - l.exec) stop

@[csimp] theorem run_eq_impl : @run = @runImpl := by
  funext wf size period l
  by_cases hp : period = 0
  · simp only [run, runImpl, hp, ite_true, l.count.2]
  · have hb : ∀ n, ExecutionLedger.boundary l.exec period n =
        l.exec + period - l.exec % period := by
      intro n; simp [boundary, hp]
    simp only [run, runImpl, hp, ite_false, hb, execute_eq_impl]
    have hsz := above_le_size l.log l.exec
    rcases Nat.le_total l.log.size (l.exec + period - l.exec % period - l.exec)
      with h | h
    · exact (executeImpl_budget wf size _ _ l _ h (Or.inr hsz)).symm
    · refine executeImpl_budget wf size _ _ l _ h (Or.inl ?_)
      dsimp only [SeqNum] at *
      omega

def step (wf : Runtime.Message → Bool) (size : NodeID)
    (period : SeqNum) (l : Ledger)
    (d : Decision) (run : Bool) : Ledger × List Command × List Key :=
  let l0 := ExecutionLedger.record l d
  if run then ExecutionLedger.run wf size period l0 else (l0, [], [])

def reaches (l : Ledger) (l' : Ledger) (period : SeqNum) : Bool :=
  period > 0 && l'.exec > l.exec && l'.exec % period == 0

end ExecutionLedger
