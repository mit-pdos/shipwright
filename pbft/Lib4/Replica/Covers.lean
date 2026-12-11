import Lib4.Replica.Keyed

open Runtime (NodeID)
open ProtocolDefinitions (SeqNum ViewValue Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ReplicationServiceRestriction

def Covers {T : ReplicationServiceAPI.ServiceType} (size : Nat)
    (f g : ReplicationServiceAPI.Logged T)
    (L : List (ExecutorAPI.Key × T.Result)) : Prop :=
  ∀ i, i < size → ∀ c, (f.done[i]!).length ≤ c → c < (g.done[i]!).length →
    ∃ r, ((i, c), r) ∈ L

theorem covers_self {T : ReplicationServiceAPI.ServiceType} (size : Nat)
    (f : ReplicationServiceAPI.Logged T)
    (L : List (ExecutorAPI.Key × T.Result)) : Covers size f f L :=
  fun _ _ _ h1 h2 => absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)

theorem covers_append {T : ReplicationServiceAPI.ServiceType} (size : Nat)
    (f g k : ReplicationServiceAPI.Logged T)
    (L1 L2 : List (ExecutorAPI.Key × T.Result))
    (h0 : DoneExtends size f g) (h1 : Covers size f g L1)
    (h2 : Covers size g k L2) : Covers size f k (L1 ++ L2) := by
  intro i hi c hc1 hc2
  by_cases hg : c < (g.done[i]!).length
  · obtain ⟨r, hr⟩ := h1 i hi c hc1 hg
    exact ⟨r, List.mem_append_left _ hr⟩
  · obtain ⟨r, hr⟩ := h2 i hi c (by omega) hc2
    exact ⟨r, List.mem_append_right _ hr⟩

theorem executeBatch_covers (A : ReplicationServiceAPI.App)
    (dir : Runtime.Directory) (size : Nat) :
    ∀ (cvs : List ClientValueCodec.ClientValue) (xl : ExecutionLedger.Ledger)
      (f : ReplicationServiceAPI.Logged A.toServiceType)
      (mach : A.Machine),
    f.done.length = size →
    (∀ src : Nat, src < size → ExecutionLedger.expected xl src =
      (f.done[src]!).length) → mach = f.mach →
    Covers size f (cvs.foldl (ReplicaAPI.applyCV A dir size) f)
      (ExecutorAPI.applied A dir mach
        (ExecutionLedger.executeBatch (wf A.opcodec) size xl cvs).2.1) := by
  intro cvs
  induction cvs with
  | nil =>
    intro xl f mach _ _ _
    exact covers_self size f _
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
      have hext : DoneExtends size f f1 := fun src _ => by
        rw [← hf1]; exact applyCV_prefix A dir size f cv src
      have hhead : Covers size f f1 [((cv.src, cv.cnt), res.2)] := by
        intro i _ c hc1 hc2
        by_cases hi : i = cv.src
        · subst hi
          have e : (f1.done[cv.src]!).length = (f.done[cv.src]!).length + 1 := by
            rw [hf1e]; simp [hsrcl]
          have : c = cv.cnt := by rw [hcn]; omega
          subst this
          exact ⟨res.2, List.mem_singleton_self _⟩
        · have e : (f1.done[i]!).length = (f.done[i]!).length := by
            rw [hf1e]; simp [Ne.symm hi]
          omega
      exact covers_append size f f1 _ [_] _ hext hhead htail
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

theorem keyedRecent_covers {T : ReplicationServiceAPI.ServiceType} (size : Nat)
    (allot : Nat) (fh : ReplicationServiceAPI.Logged T)
    (rc : NatMap (List T.Result))
    (h1 : fh.done.length = size)
    (h2 : ∀ i : Nat, i < size → ExecutorAPI.recent rc i =
      ExecutorAPI.last allot (fh.done[i]!))
    (i : Nat) (hi : i < size) (c : Nat)
    (hc1 : (fh.done[i]!).length - allot ≤ c) (hc2 : c < (fh.done[i]!).length) :
    ∃ r, ((i, c), r) ∈
      ExecutorAPI.keyedRecent rc (countersOf size fh) := by
  have hsz : (countersOf size fh).length = size := by
    simp [countersOf, Dafny.Seq.length_gen]
  have hcn := counterAt_countersOf size fh i hi h1
  have hrs := h2 i hi
  rw [last_eq_drop] at hrs
  generalize hd : fh.done[i]! = d at hrs hcn hc1 hc2
  generalize hR : ExecutorAPI.recent rc i = rs at hrs
  have hlen : rs.length = d.length - (d.length - allot) := by
    rw [hrs, List.length_drop]
  have hj : c - (d.length - rs.length) < rs.length := by omega
  refine ⟨rs[c - (d.length - rs.length)], ?_⟩
  simp only [ExecutorAPI.keyedRecent, List.mem_flatMap, List.mem_range]
  refine ⟨i, by rw [hsz]; exact hi, ?_⟩
  rw [hR, List.mem_mapIdx]
  refine ⟨c - (d.length - rs.length), hj, ?_⟩
  rw [hcn]
  have e : d.length - rs.length + (c - (d.length - rs.length)) = c := by omega
  rw [e]

theorem recoveredAll_covers (A : ReplicationServiceAPI.App)
    (dir : Runtime.Directory.Indexed)
    [DecidableEq A.Machine]
    [DecidableEq A.Result] (lg : SeqNum → Option ViewValue)
    (cps : Set (SeqNum × List Counter × Runtime.Message))
    (size : Nat) (init : A.Machine) (allot : Nat) (id : NodeID)
    (xn : AbstractExecutor.Node A.Machine A.Result) (sz : Nat)
    (sv : SeqNum × List Counter × Runtime.Message)
    (h1 : Codec.Invertible A.mcodec ∧ Codec.Invertible A.rcodec)
    (h2 : CastsOk A dir.dir lg cps size init allot) (hmem : sv ∈ cps)
    (hgt : sv.1 > xn.height)
    (i : Nat) (hi : i < size) (c : Nat)
    (hc1 : ((fold A dir.dir lg size init sv.1).done[i]!).length - allot ≤ c)
    (hc2 : c < ((fold A dir.dir lg size init sv.1).done[i]!).length) :
    ∃ r, ((i, c), r) ∈ ExecutorAPI.recoveredAll A.mcodec A.rcodec
        (AbstractExecutor.concrete dir sz id allot xn) (some sv) := by
  obtain ⟨-, hcnt, hsnap⟩ := h2 _ hmem
  generalize hfh : fold A dir.dir lg size init sv.1 = fh
    at hcnt hsnap hc1 hc2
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
  have hgt' : sv.1 > (AbstractExecutor.concrete dir sz id allot xn).height :=
    hgt
  simp only [ExecutorAPI.recoveredAll, hgt', ↓reduceIte, hdec, hcnt]
  exact keyedRecent_covers size allot fh rc hfl hrc i hi c hc1 hc2

end ReplicationServiceRestriction
