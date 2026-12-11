import Lib4.Replica.Fold
import Framework.Std.Lemmas

open Runtime (NodeID)
open ProtocolDefinitions (SeqNum ViewValue Counter)
open Classical

namespace ReplicationServiceRestriction

def LogExtends (lg : SeqNum → Option ViewValue)
    (lg' : SeqNum → Option ViewValue) : Prop :=
  ∀ n, ∀ h : Dafny.IMap.Mem lg n,
    ∃ h' : Dafny.IMap.Mem lg' n, Dafny.IMap.get lg' n h' = Dafny.IMap.get lg n h

noncomputable def XOk (A : ReplicationServiceAPI.App) (dir : Runtime.Directory)
    (lg : SeqNum → Option ViewValue)
    (size : Nat) (init : A.Machine) (allot : Nat) (e : Nat) (mach : A.Machine)
    (recent : NatMap (List A.Result)) : Prop :=
  let f := fold A dir lg size init e
  f.done.length = size ∧
  (∀ n : Nat, n < e → Dafny.IMap.Mem lg n) ∧
  mach = f.mach ∧
  (∀ i : Nat, i < size → ExecutorAPI.recent recent i =
      ExecutorAPI.last allot (f.done[i]!))

theorem fold_extend (A : ReplicationServiceAPI.App) (dir : Runtime.Directory)
    (lg : SeqNum → Option ViewValue) (lg' : SeqNum → Option ViewValue)
    (size : Nat) (init : A.Machine) (k : Nat) (h1 : LogExtends lg lg')
    (h2 : ∀ n : Nat, n < k → Dafny.IMap.Mem lg n) :
    ReplicationServiceRestriction.fold A dir lg' size init k =
      ReplicationServiceRestriction.fold A dir lg size init k := by
  have hag : LogsAgreeBelow lg lg' k := by
    intro n hn
    have hm := h2 n hn
    obtain ⟨hm', hv⟩ := h1 n hm
    exact ⟨⟨fun _ => hm', fun _ => hm⟩, fun _ _ => hv.symm⟩
  exact (fold_agree A dir lg lg' size init k hag).symm

theorem xOk_extend (A : ReplicationServiceAPI.App) (dir : Runtime.Directory)
    (lg : SeqNum → Option ViewValue) (lg' : SeqNum → Option ViewValue)
    (size : Nat) (init : A.Machine) (allot : Nat) (e : Nat) (mach : A.Machine)
    (recent : NatMap (List A.Result))
    (h1 : XOk A dir lg size init allot e mach recent) (h2 : LogExtends lg lg') :
    XOk A dir lg' size init allot e mach recent ∧ fold A dir lg' size init e =
      fold A dir lg size init e := by
  obtain ⟨hlen, hexec, hmach, hrec⟩ := h1
  have hf := fold_extend A dir lg lg' size init e h2 hexec
  refine ⟨⟨?_, fun n hn => (h2 n (hexec n hn)).1, ?_, ?_⟩, hf⟩
  · show (fold A dir lg' size init e).done.length = size
    rw [hf]; exact hlen
  · show mach = (fold A dir lg' size init e).mach
    rw [hf]; exact hmach
  · intro i hi
    show _ = ExecutorAPI.last allot
      ((fold A dir lg' size init e).done[i]!)
    rw [hf]; exact hrec i hi

theorem last_eq_drop {Result : Type} (k : Nat) (l : List Result) :
    ExecutorAPI.last k l = l.drop (l.length - k) := by
  unfold ExecutorAPI.last
  split
  · rename_i h; rw [show l.length - k = 0 by omega, List.drop_zero]
  · rfl

theorem last_snoc {Result : Type} (k : Nat) (x : List Result) (r : Result) :
    ExecutorAPI.last k (ExecutorAPI.last k x ++ [r]) =
      ExecutorAPI.last k (x ++ [r]) := by
  simp only [last_eq_drop, List.length_append, List.length_drop,
      List.length_singleton]
  by_cases hx : x.length ≤ k
  · simp only [show x.length - k = 0 by omega, List.drop_zero, Nat.sub_zero]
  · rw [List.drop_append, List.drop_append, List.drop_drop, List.length_drop]
    have e1 : x.length - (x.length - k) + 1 - k = 1 := by omega
    have e2 : x.length - k + 1 = x.length + 1 - k := by omega
    rw [e1, e2, show x.length + 1 - k - x.length = 1 - k by omega,
      show 1 - (x.length - (x.length - k)) = 1 - k by omega]

theorem apply_nil (A : ReplicationServiceAPI.App) (dir : Runtime.Directory)
    (allot : Nat) (mach : A.Machine)
    (recent : NatMap (List A.Result)) :
    ExecutorAPI.apply A dir allot mach recent [] =
      (mach, recent) := by
  rw [ExecutorAPI.apply]
  simp

theorem apply_cons (A : ReplicationServiceAPI.App) (dir : Runtime.Directory)
    (allot : Nat) (mach : A.Machine) (recent : NatMap (List A.Result))
    (c : ExecutorAPI.Command) (cs : List ExecutorAPI.Command) :
    ExecutorAPI.apply A dir allot mach recent (c :: cs) =
      (match A.opcodec.dec c.2 with
       | some op =>
         let r := A.update dir mach
           { src := ExecutorAPI.keyAt dir c.1.1, op := op,
             cnt := c.1.2 }
         let recent1 := recent.insert c.1.1 (ExecutorAPI.last allot
               (ExecutorAPI.recent recent c.1.1 ++ [r.2]))
         ExecutorAPI.apply A dir allot r.1 recent1 cs
       | none =>
         ExecutorAPI.apply A dir allot mach recent cs) := by
  rw [ExecutorAPI.apply]
  simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
    List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero]
  rfl

theorem apply_append (A : ReplicationServiceAPI.App) (dir : Runtime.Directory)
    (allot : Nat) (mach : A.Machine) (recent : NatMap (List A.Result))
    (cs1 : List ExecutionLedger.Command) (cs2 : List ExecutionLedger.Command) :
    let r1 := ExecutorAPI.apply A dir allot mach recent cs1
    ExecutorAPI.apply A dir allot mach recent (cs1 ++ cs2) =
      ExecutorAPI.apply A dir allot r1.1 r1.2 cs2 := by
  intro r1
  induction cs1 generalizing mach recent with
  | nil => simp [r1, apply_nil]
  | cons c cs ih =>
    simp only [r1, List.cons_append, apply_cons]
    cases A.opcodec.dec c.2 with
    | some op =>
      simp only
      rw [ih]
    | none =>
      simp only
      exact ih mach recent

theorem recent_insert {Result : Type} (m : NatMap (List Result))
    (k : NodeID) (v : List Result) (i : NodeID) :
    ExecutorAPI.recent (m.insert k v) i =
      if i = k then v else ExecutorAPI.recent m i := by
  unfold ExecutorAPI.recent
  exact NatMap.getD_insert m k i v []

theorem below_succ_mem {P : Nat → Prop} (e : Nat)
    (h1 : ∀ n : Nat, n < e → P n) (h2 : P e) : ∀ n : Nat, n < e + 1 → P n := by
  intro n hn
  by_cases hne : n < e
  · exact h1 n hne
  · have : n = e := by omega
    subst this; exact h2

theorem executeBatch_ok (A : ReplicationServiceAPI.App)
    (dir : Runtime.Directory) (size : Nat)
    (allot : Nat) :
    ∀ (cvs : List ClientValueCodec.ClientValue) (xl : ExecutionLedger.Ledger)
      (f : ReplicationServiceAPI.Logged A.toServiceType)
      (mach : A.Machine) (recent : NatMap (List A.Result)),
    f.done.length = size →
    (∀ src : Nat, src < size → ExecutionLedger.expected xl src =
      (f.done[src]!).length) → mach = f.mach →
    (∀ i : Nat, i < size → ExecutorAPI.recent recent i =
      ExecutorAPI.last allot (f.done[i]!)) →
    let e := ExecutionLedger.executeBatch (wf A.opcodec) size xl cvs
    let r := ExecutorAPI.apply A dir allot mach recent e.2.1
    let f' := cvs.foldl (ReplicaAPI.applyCV A dir size) f
    f'.done.length = size ∧
    (∀ src : Nat, src < size → ExecutionLedger.expected e.1 src =
      (f'.done[src]!).length) ∧
    r.1 = f'.mach ∧
    (∀ i : Nat, i < size → ExecutorAPI.recent r.2 i =
      ExecutorAPI.last allot (f'.done[i]!)) := by
  intro cvs
  induction cvs with
  | nil =>
    intro xl f mach recent hlen hcnt hmach hrec
    simp only [ExecutionLedger.executeBatch, List.foldl_nil, apply_nil]
    exact ⟨hlen, hcnt, hmach, hrec⟩
  | cons cv cvs ih =>
    intro xl f mach recent hlen hcnt hmach hrec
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
          ExecutionLedger.executeBatch (wf A.opcodec) size xl (cv :: cvs) =
          ((ExecutionLedger.executeBatch (wf A.opcodec) size xl1 cvs).1,
            ((cv.src, cv.cnt), cv.pay) ::
              (ExecutionLedger.executeBatch (wf A.opcodec) size xl1 cvs).2.1,
            (cv.src, cv.cnt) ::
              (ExecutionLedger.executeBatch (wf A.opcodec) size xl1
                  cvs).2.2) := by
        rw [ExecutionLedger.executeBatch, ite_eq_left hc, ← hxl1]
      rw [hE]
      simp only [apply_cons, hop]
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
      have hrec1 : ∀ i : Nat, i < size → ExecutorAPI.recent
          (recent.insert cv.src (ExecutorAPI.last allot
            (ExecutorAPI.recent recent cv.src ++ [res.2]))) i =
          ExecutorAPI.last allot (f1.done[i]!) := by
        intro i hi
        rw [recent_insert, hf1e]
        by_cases hss : i = cv.src
        · subst hss
          simp only [↓reduceIte, hrec _ hi, last_snoc]
          simp [hsrcl]
        · simp only [hss, ↓reduceIte, hrec i hi]
          simp [Ne.symm hss]
      exact ih xl1 f1 res.1 _ hlen1 hcnt1 (by rw [hf1e]) hrec1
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
      exact ih xl f mach recent hlen hcnt hmach hrec

theorem fold_prefix (A : ReplicationServiceAPI.App) (dir : Runtime.Directory)
    (lg : SeqNum → Option ViewValue)
    (size : Nat) (init : A.Machine) (e : Nat) (k : Nat)
    (h1 : ∀ n : Nat, n < e → Dafny.IMap.Mem lg n) (h2 : IsContig lg k) : e ≤ k ∧
    (let fe := ReplicationServiceRestriction.fold A dir lg size init e
     let fk := ReplicationServiceRestriction.fold A dir lg size init k
     fe.done.length = size ∧ fk.done.length = size ∧
     (∀ src : Nat, src < size →
       (fe.done[src]!).length ≤ (fk.done[src]!).length ∧
       (fk.done[src]!).take (fe.done[src]!).length = fe.done[src]!)) := by
  have hek : e ≤ k := by
    by_contra hc
    exact h2.1 (h1 k (by omega))
  exact ⟨hek, fold_monotone A dir lg size init e k hek⟩

end ReplicationServiceRestriction
