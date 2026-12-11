import Lib4.Replica.Core

open Runtime (NodeID)
open ProtocolDefinitions (SeqNum ViewValue Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ReplicationServiceRestriction

def KeyedIn {T : ReplicationServiceAPI.ServiceType} (size : Nat)
    (f : ReplicationServiceAPI.Logged T)
    (L : List (ExecutorAPI.Key × T.Result)) : Prop :=
  ∀ kr ∈ L, kr.1.1 < size → (f.done[kr.1.1]!)[kr.1.2]? = some kr.2

def DoneExtends {T : ReplicationServiceAPI.ServiceType} (size : Nat)
    (f g : ReplicationServiceAPI.Logged T) : Prop :=
  ∀ src : Nat, src < size → (f.done[src]!).length ≤ (g.done[src]!).length ∧
    (g.done[src]!).take (f.done[src]!).length = f.done[src]!

theorem getElem?_take_of_lt {α : Type} (l : List α) (n c : Nat)
    (h : c < n) : (l.take n)[c]? = l[c]? := by
  simp [h]

theorem keyedIn_mono {T : ReplicationServiceAPI.ServiceType} (size : Nat)
    (f g : ReplicationServiceAPI.Logged T)
    (L : List (ExecutorAPI.Key × T.Result))
    (h1 : DoneExtends size f g) (h2 : KeyedIn size f L) : KeyedIn size g L := by
  intro kr hkr hs
  have a2 := h2 kr hkr hs
  have a1 : kr.1.2 < (f.done[kr.1.1]!).length :=
    (List.getElem?_eq_some_iff.mp a2).1
  obtain ⟨-, b2⟩ := h1 _ hs
  rw [← a2, ← b2, getElem?_take_of_lt _ _ _ a1]

theorem keyedIn_nil {T : ReplicationServiceAPI.ServiceType} (size : Nat)
    (f : ReplicationServiceAPI.Logged T) : KeyedIn size f [] :=
  fun _ h => absurd h List.not_mem_nil

theorem keyedIn_append {T : ReplicationServiceAPI.ServiceType} (size : Nat)
    (f : ReplicationServiceAPI.Logged T)
    (L1 L2 : List (ExecutorAPI.Key × T.Result))
    (h1 : KeyedIn size f L1) (h2 : KeyedIn size f L2) :
    KeyedIn size f (L1 ++ L2) := by
  intro kr hkr
  rcases List.mem_append.mp hkr with h | h
  · exact h1 kr h
  · exact h2 kr h

theorem doneExtends_refl {T : ReplicationServiceAPI.ServiceType} (size : Nat)
    (f : ReplicationServiceAPI.Logged T) : DoneExtends size f f :=
  fun _ _ => ⟨le_refl _, List.take_length⟩

theorem doneExtends_trans {T : ReplicationServiceAPI.ServiceType} (size : Nat)
    (f g k : ReplicationServiceAPI.Logged T)
    (h1 : DoneExtends size f g) (h2 : DoneExtends size g k) :
    DoneExtends size f k := by
  intro src hs
  obtain ⟨a1, a2⟩ := h1 src hs
  obtain ⟨b1, b2⟩ := h2 src hs
  refine ⟨a1.trans b1, ?_⟩
  calc (k.done[src]!).take (f.done[src]!).length
      = ((k.done[src]!).take (g.done[src]!).length).take
          (f.done[src]!).length := by rw [List.take_take, Nat.min_eq_left a1]
    _ = f.done[src]! := by rw [b2, a2]

theorem doneExtends_fold (A : ReplicationServiceAPI.App)
    (dir : Runtime.Directory) (lg : SeqNum → Option ViewValue) (size : Nat)
    (init : A.Machine) (j k : Nat) (h : j ≤ k) :
    DoneExtends size (fold A dir lg size init j) (fold A dir lg size init k) :=
  (fold_monotone A dir lg size init j k h).2.2

theorem doneExtends_foldlN (A : ReplicationServiceAPI.App)
    (dir : Runtime.Directory) (size N : Nat)
    (cvs : List ClientValueCodec.ClientValue)
    (f : ReplicationServiceAPI.Logged A.toServiceType) :
    DoneExtends N f (cvs.foldl (ReplicaAPI.applyCV A dir size) f) := by
  induction cvs generalizing f with
  | nil => exact doneExtends_refl N f
  | cons cv cvs ih =>
    rw [List.foldl_cons]
    exact doneExtends_trans N _ _ _
      (fun src _ => applyCV_prefix A dir size f cv src) (ih _)

theorem doneExtends_foldl (A : ReplicationServiceAPI.App)
    (dir : Runtime.Directory) (size : Nat)
    (cvs : List ClientValueCodec.ClientValue)
    (f : ReplicationServiceAPI.Logged A.toServiceType) :
    DoneExtends size f (cvs.foldl (ReplicaAPI.applyCV A dir size) f) := by
  induction cvs generalizing f with
  | nil => exact doneExtends_refl size f
  | cons cv cvs ih =>
    rw [List.foldl_cons]
    exact doneExtends_trans size _ _ _
      (fun src _ => applyCV_prefix A dir size f cv src) (ih _)

theorem applied_nil (A : ReplicationServiceAPI.App) (dir : Runtime.Directory)
    (mach : A.Machine) : ExecutorAPI.applied A dir mach [] = [] := by
  rw [ExecutorAPI.applied]

theorem applied_cons (A : ReplicationServiceAPI.App) (dir : Runtime.Directory)
    (mach : A.Machine) (c : ExecutorAPI.Command) (cs : List ExecutorAPI.Command) :
    ExecutorAPI.applied A dir mach (c :: cs) =
      (match A.opcodec.dec c.2 with
       | some op =>
         let r := A.update dir mach
           { src := ExecutorAPI.keyAt dir c.1.1, op := op,
             cnt := c.1.2 }
         (c.1, r.2) :: ExecutorAPI.applied A dir r.1 cs
       | none => ExecutorAPI.applied A dir mach cs) := by
  rw [ExecutorAPI.applied]; rfl

theorem applied_append (A : ReplicationServiceAPI.App) (dir : Runtime.Directory)
    (allot : Nat) (mach : A.Machine)
    (recent : NatMap (List A.Result))
    (cs1 cs2 : List ExecutorAPI.Command) :
    ExecutorAPI.applied A dir mach (cs1 ++ cs2) =
      ExecutorAPI.applied A dir mach cs1 ++
        ExecutorAPI.applied A dir
          (ExecutorAPI.apply A dir allot mach recent cs1).1 cs2 := by
  induction cs1 generalizing mach recent with
  | nil => simp [applied_nil, apply_nil]
  | cons c cs ih =>
    rw [List.cons_append, applied_cons, applied_cons, apply_cons]
    cases A.opcodec.dec c.2 with
    | some op =>
      simp only
      generalize A.update dir mach _ = r
      rw [ih r.1 (recent.insert c.1.1 (ExecutorAPI.last allot
        (ExecutorAPI.recent recent c.1.1 ++ [r.2])))]
      simp
    | none =>
      simp only
      exact ih mach recent

theorem executeBatch_applied (A : ReplicationServiceAPI.App)
    (dir : Runtime.Directory) (size : Nat) :
    ∀ (cvs : List ClientValueCodec.ClientValue) (xl : ExecutionLedger.Ledger)
      (f : ReplicationServiceAPI.Logged A.toServiceType)
      (mach : A.Machine),
    f.done.length = size →
    (∀ src : Nat, src < size → ExecutionLedger.expected xl src =
      (f.done[src]!).length) → mach = f.mach →
    KeyedIn size (cvs.foldl (ReplicaAPI.applyCV A dir size) f)
      (ExecutorAPI.applied A dir mach
        (ExecutionLedger.executeBatch (wf A.opcodec) size xl cvs).2.1) := by
  intro cvs
  induction cvs with
  | nil =>
    intro xl f mach _ _ _
    simp only [ExecutionLedger.executeBatch, applied_nil]
    exact keyedIn_nil size _
  | cons cv cvs ih =>
    intro xl f mach hlen hcnt hmach
    simp only [List.foldl_cons]
    by_cases ha : ReplicaAPI.AppliesCV A.opcodec size f cv
    · obtain ⟨hsrc, hsrcl, hcn, hdec⟩ := ha
      have hexp : ExecutionLedger.expected xl cv.src = cv.cnt := by
        rw [hcnt _ hsrc, hcn]
      have hc : (decide (cv.src < size) &&
          cv.cnt == ExecutionLedger.expected xl cv.src &&
          wf A.opcodec cv.pay) = true := by
        simp [hsrc, hexp, wf, RSMImplementation.wellformed, hdec]
      obtain ⟨op, hop⟩ := Option.isSome_iff_exists.mp hdec
      have hopg : (A.opcodec.dec cv.pay).get hdec = op := by simp [hop]
      generalize hxl1 :
        ({ xl with cnts := xl.cnts.insert cv.src (cv.cnt + 1) } :
        ExecutionLedger.Ledger) = xl1
      have hE :
          (ExecutionLedger.executeBatch (wf A.opcodec) size xl (cv :: cvs)).2.1 =
            ((cv.src, cv.cnt), cv.pay) ::
              (ExecutionLedger.executeBatch (wf A.opcodec) size xl1 cvs).2.1 := by
        rw [ExecutionLedger.executeBatch, ite_eq_left hc, ← hxl1]
      rw [hE, applied_cons]
      simp only [hop]
      generalize hres :
        A.update dir mach
          { src := ExecutorAPI.keyAt dir cv.src, op := op,
            cnt := cv.cnt } = res
      generalize hf1 : ReplicaAPI.applyCV A dir size f cv = f1
      have hf1e : f1 =
          { mach := res.1, done := f.done.set cv.src
              (f.done[cv.src]! ++ [res.2]) } :=
          by
        rw [← hf1, ← hres]
        unfold ReplicaAPI.applyCV
        rw [dite_of_pos ⟨hsrc, hsrcl, hcn, hdec⟩]
        simp only [hopg, hmach]
      have hlen1 : f1.done.length = size := by rw [hf1e]; simp [hlen]
      have hcnt1 : ∀ src : Nat, src < size → ExecutionLedger.expected xl1 src =
          (f1.done[src]!).length := by
        intro s hs
        rw [← hxl1, ExecutionLedger.expected_insert, hf1e]
        by_cases hss : s = cv.src
        · subst hss
          simp [hcn, hsrcl]
        · simp only [hss, ↓reduceIte, hcnt s hs]
          simp [Ne.symm hss]
      have htail := ih xl1 f1 res.1 hlen1 hcnt1 (by rw [hf1e])
      intro kr hkr hs
      rcases List.mem_cons.mp hkr with hk | hk
      ·
        subst hk
        have hhead : (f1.done[cv.src]!)[cv.cnt]? = some res.2 := by
          rw [hf1e]
          simp [hsrcl, hcn]
        obtain ⟨-, b2⟩ := doneExtends_foldl A dir size cvs f1 cv.src hsrc
        have hlt : cv.cnt < (f1.done[cv.src]!).length :=
          (List.getElem?_eq_some_iff.mp hhead).1
        show ((cvs.foldl (ReplicaAPI.applyCV A dir size) f1).done[cv.src]!)[cv.cnt]? = _
        rw [← hhead, ← getElem?_take_of_lt _ _ _ hlt, b2]
      · exact htail kr hk hs
    · have hc : ¬ (decide (cv.src < size) &&
          cv.cnt == ExecutionLedger.expected xl cv.src &&
          wf A.opcodec cv.pay) = true := by
        intro hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, wf,
          RSMImplementation.wellformed] at hc
        obtain ⟨⟨hc1, hc2⟩, hc3⟩ := hc
        exact ha ⟨hc1, by rw [hlen]; exact hc1, by rw [hc2, hcnt _ hc1], hc3⟩
      have hf1 : ReplicaAPI.applyCV A dir size f cv = f := by
        unfold ReplicaAPI.applyCV; rw [dite_of_neg ha]
      rw [ExecutionLedger.executeBatch, ite_eq_right hc, hf1]
      exact ih xl f mach hlen hcnt hmach

theorem keyedRecent_fold {T : ReplicationServiceAPI.ServiceType} (size : Nat)
    (allot : Nat) (fh : ReplicationServiceAPI.Logged T)
    (rc : NatMap (List T.Result))
    (h1 : fh.done.length = size)
    (h2 : ∀ i : Nat, i < size → ExecutorAPI.recent rc i =
      ExecutorAPI.last allot (fh.done[i]!)) :
    KeyedIn size fh
      (ExecutorAPI.keyedRecent rc (countersOf size fh)) := by
  intro kr hkr _
  simp only [ExecutorAPI.keyedRecent, List.mem_flatMap,
    List.mem_range] at hkr
  obtain ⟨i, hi, hm⟩ := hkr
  rw [List.mem_mapIdx] at hm
  obtain ⟨j, hj, rfl⟩ := hm
  have hsz : (countersOf size fh).length = size := by
    simp [countersOf, Dafny.Seq.length_gen]
  rw [hsz] at hi
  have hc := counterAt_countersOf size fh i hi h1
  simp only [hc]
  generalize hrs : ExecutorAPI.recent rc i = rs at hj ⊢
  rw [h2 i hi, last_eq_drop] at hrs
  subst hrs
  rw [List.length_drop, List.getElem_drop, ← List.getElem?_eq_getElem]
  generalize (fh.done[i]!) = d
  rw [show d.length - (d.length - (d.length - allot)) = d.length - allot
    by omega]

theorem recoveredAll_ok (A : ReplicationServiceAPI.App)
    (dir : Runtime.Directory.Indexed)
    [DecidableEq A.Machine]
    [DecidableEq A.Result] (lg : SeqNum → Option ViewValue)
    (cps : Set (SeqNum × List Counter × Runtime.Message))
    (size : Nat) (init : A.Machine) (allot : Nat) (id : NodeID)
    (xn : AbstractExecutor.Node A.Machine A.Result) (sz : Nat)
    (sv : SeqNum × List Counter × Runtime.Message)
    (h1 : Codec.Invertible A.mcodec ∧ Codec.Invertible A.rcodec)
    (h2 : CastsOk A dir.dir lg cps size init allot) (hmem : sv ∈ cps) :
    KeyedIn size (fold A dir.dir lg size init sv.1)
      (ExecutorAPI.recoveredAll A.mcodec A.rcodec
        (AbstractExecutor.concrete dir sz id allot xn) (some sv)) := by
  obtain ⟨-, hcnt, hsnap⟩ := h2 _ hmem
  generalize hfh : fold A dir.dir lg size init sv.1 = fh at hcnt hsnap ⊢
  have hfl : fh.done.length = size := hfh ▸ fold_size A dir.dir lg size init _
  obtain ⟨hds, -, hdr⟩ :=
    snapOf_decodes A.mcodec A.rcodec size allot fh h1 hfl
  obtain ⟨⟨m, rc⟩, hdec⟩ := Option.isSome_iff_exists.mp hds
  have hrc : ∀ i : Nat, i < size →
      ExecutorAPI.recent rc i = ExecutorAPI.last allot
        (fh.done[i]!) := by
    intro i hi
    have := hdr hds i hi; simpa only [hdec, Option.get_some] using this
  rw [← hsnap] at hdec
  simp only [ExecutorAPI.recoveredAll]
  split
  · rw [hdec, hcnt]
    exact keyedRecent_fold size allot fh rc hfl hrc
  · exact keyedIn_nil size _

theorem lt_of_done_some {T : ReplicationServiceAPI.ServiceType}
    (f : ReplicationServiceAPI.Logged T) (i c : Nat) (v : T.Result)
    (h : (f.done[i]!)[c]? = some v) : i < f.done.length := by
  by_contra hc
  rw [getElem!_neg f.done i hc] at h
  change ([] : List T.Result)[c]? = some v at h
  simp at h

theorem done_some_extends {T : ReplicationServiceAPI.ServiceType} (size : Nat)
    (f g : ReplicationServiceAPI.Logged T) (i c : Nat) (v : T.Result)
    (h1 : DoneExtends size f g) (h2 : i < size)
    (h3 : (f.done[i]!)[c]? = some v) : (g.done[i]!)[c]? = some v := by
  have a1 : c < (f.done[i]!).length := (List.getElem?_eq_some_iff.mp h3).1
  obtain ⟨-, b2⟩ := h1 _ h2
  rw [← h3, ← b2, getElem?_take_of_lt _ _ _ a1]

theorem fold_to_contig (A : ReplicationServiceAPI.App)
    (dir : Runtime.Directory) (lg lg' : SeqNum → Option ViewValue)
    (size : Nat) (init : A.Machine) (e : Nat)
    (h1 : ∀ n : Nat, n < e → Dafny.IMap.Mem lg n) (h2 : LogBounded lg')
    (h3 : LogExtends lg lg') :
    DoneExtends size (fold A dir lg size init e)
      (fold A dir lg' size init (contig lg')) := by
  rw [← fold_extend A dir lg lg' size init e h3 h1]
  obtain ⟨hek, -⟩ := fold_prefix A dir lg' size init e (contig lg')
    (fun n hn => (h3 n (h1 n hn)).1) (contig_is _ h2)
  exact doneExtends_fold A dir lg' size init _ _ hek

end ReplicationServiceRestriction
