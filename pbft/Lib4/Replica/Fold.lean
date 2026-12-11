import Lib4.Executor.Spec
import Lib4.ReplicatedLogService.Spec
import Lib4.Pbft3.RSMImplementation
import Lib4.ReplicationService.Spec

open Runtime (NodeID)
open ProtocolDefinitions (SeqNum ViewValue)
open Classical

namespace ReplicationServiceRestriction

def wf {Operation : Type} (opcodec : Codec.Bytes Operation) :
    Runtime.Message → Bool :=
  RSMImplementation.wellformed opcodec

theorem ite_of_pos {α : Sort _} {c : Prop} {_ : Decidable c} (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

theorem ite_of_neg {α : Sort _} {c : Prop} {_ : Decidable c}
    (h : ¬ c) (a b : α) : (if c then a else b) = b := by simp [h]

theorem dite_of_pos {α : Sort _} {c : Prop} {_ : Decidable c} (h : c)
    (a : c → α) (b : ¬ c → α) : dite c a b = a h := by simp [h]

theorem dite_of_neg {α : Sort _} {c : Prop} {_ : Decidable c} (h : ¬ c)
    (a : c → α) (b : ¬ c → α) : dite c a b = b h := by simp [h]

noncomputable def applyValue (A : ReplicationServiceAPI.App)
    (dir : Runtime.Directory) (size : Nat)
    (l : ReplicationServiceAPI.Logged A.toServiceType) (v : ViewValue) :
    ReplicationServiceAPI.Logged A.toServiceType :=
  match v with
  | none => l
  | some x => (ClientValueCodec.decodeBatch x).foldl (ReplicaAPI.applyCV A dir size) l

noncomputable def fold (A : ReplicationServiceAPI.App) (dir : Runtime.Directory)
    (log : SeqNum → Option ViewValue) (size : Nat) (init : A.Machine) : SeqNum →
      ReplicationServiceAPI.Logged A.toServiceType
  | 0 => ReplicaAPI.initLogged size init
  | k + 1 =>
    let l := fold A dir log size init k
    if h : Dafny.IMap.Mem log k then
      applyValue A dir size l (Dafny.IMap.get log k h)
    else l

theorem fold_step (A : ReplicationServiceAPI.App) (dir : Runtime.Directory)
    (log : SeqNum → Option ViewValue)
    (size : Nat) (init : A.Machine) (k : SeqNum) :
    fold A dir log size init (k + 1) =
      (if h : Dafny.IMap.Mem log k then
        applyValue A dir size (fold A dir log size init k)
          (Dafny.IMap.get log k h)
      else fold A dir log size init k) := by
  rw [fold]

def LogsAgreeBelow (log1 : SeqNum → Option ViewValue)
    (log2 : SeqNum → Option ViewValue) (k : Nat) : Prop :=
  ∀ n : Nat, n < k → (Dafny.IMap.Mem log1 n ↔ Dafny.IMap.Mem log2 n) ∧
    (∀ h1 : Dafny.IMap.Mem log1 n, ∀ h2 : Dafny.IMap.Mem log2 n,
      Dafny.IMap.get log1 n h1 = Dafny.IMap.get log2 n h2)

theorem fold_agree (A : ReplicationServiceAPI.App) (dir : Runtime.Directory)
    (log1 : SeqNum → Option ViewValue) (log2 : SeqNum → Option ViewValue)
    (size : Nat) (init : A.Machine) (k : SeqNum)
    (h : LogsAgreeBelow log1 log2 k) :
    fold A dir log1 size init k = fold A dir log2 size init k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ih := ih (fun n hn => h n (by omega))
    obtain ⟨hm, hg⟩ := h k (by omega)
    rw [fold_step, fold_step, ih]
    by_cases h1 : Dafny.IMap.Mem log1 k
    · have h2 := hm.mp h1
      simp only [h1, h2, ↓reduceDIte, hg h1 h2]
    · have h2 : ¬ Dafny.IMap.Mem log2 k := fun h2 => h1 (hm.mpr h2)
      simp only [h1, h2, ↓reduceDIte]

theorem applyCV_size (A : ReplicationServiceAPI.App) (dir : Runtime.Directory)
    (size : Nat)
    (l : ReplicationServiceAPI.Logged A.toServiceType)
    (cv : ClientValueCodec.ClientValue) :
    (ReplicaAPI.applyCV A dir size l cv).done.length = l.done.length := by
  unfold ReplicaAPI.applyCV
  split
  · simp
  · rfl

theorem foldl_applyCV_size (A : ReplicationServiceAPI.App)
    (dir : Runtime.Directory) (size : Nat)
    (cvs : List ClientValueCodec.ClientValue)
    (l : ReplicationServiceAPI.Logged A.toServiceType) :
    (cvs.foldl (ReplicaAPI.applyCV A dir size) l).done.length = l.done.length := by
  induction cvs generalizing l with
  | nil => rfl
  | cons cv cvs ih => rw [List.foldl_cons, ih, applyCV_size]

theorem applyValue_size (A : ReplicationServiceAPI.App)
    (dir : Runtime.Directory) (size : Nat)
    (l : ReplicationServiceAPI.Logged A.toServiceType) (v : ViewValue) :
    (applyValue A dir size l v).done.length = l.done.length := by
  unfold applyValue
  split
  · rfl
  · exact foldl_applyCV_size A dir size _ l

theorem applyCV_prefix (A : ReplicationServiceAPI.App) (dir : Runtime.Directory)
    (size : Nat)
    (l : ReplicationServiceAPI.Logged A.toServiceType)
    (cv : ClientValueCodec.ClientValue) (src : Nat) :
    (l.done[src]!).length ≤ ((ReplicaAPI.applyCV A dir size l cv).done[src]!).length ∧
    ((ReplicaAPI.applyCV A dir size l cv).done[src]!).take (l.done[src]!).length =
      l.done[src]! := by
  unfold ReplicaAPI.applyCV
  split
  next h =>
    simp only
    by_cases hs : src = cv.src
    · subst hs
      have hl : cv.src < l.done.length := h.2.1
      simp [hl]
    · simp [Ne.symm hs]
  · simp

theorem applyValue_prefix (A : ReplicationServiceAPI.App)
    (dir : Runtime.Directory) (size : Nat)
    (l : ReplicationServiceAPI.Logged A.toServiceType)
    (v : ViewValue) (src : Nat) :
    (l.done[src]!).length ≤ ((applyValue A dir size l v).done[src]!).length ∧
    ((applyValue A dir size l v).done[src]!).take (l.done[src]!).length =
      l.done[src]! := by
  unfold applyValue
  split
  · simp
  · generalize ClientValueCodec.decodeBatch _ = cvs
    induction cvs generalizing l with
    | nil => simp
    | cons cv cvs ih =>
      rw [List.foldl_cons]
      obtain ⟨a1, a2⟩ := applyCV_prefix A dir size l cv src
      obtain ⟨b1, b2⟩ := ih (ReplicaAPI.applyCV A dir size l cv)
      refine ⟨a1.trans b1, ?_⟩
      calc _ = ((cvs.foldl (ReplicaAPI.applyCV A dir size)
                (ReplicaAPI.applyCV A dir size l cv)).done[src]!
              |>.take ((ReplicaAPI.applyCV A dir size l cv).done[src]!).length).take
                (l.done[src]!).length := by
            rw [List.take_take, Nat.min_eq_left a1]
        _ = l.done[src]! := by rw [b2, a2]

theorem fold_size (A : ReplicationServiceAPI.App) (dir : Runtime.Directory)
    (log : SeqNum → Option ViewValue)
    (size : Nat) (init : A.Machine) (k : SeqNum) :
    (fold A dir log size init k).done.length = size := by
  induction k with
  | zero => simp [fold, ReplicaAPI.initLogged]
  | succ k ih =>
    rw [fold_step]
    split
    · rw [applyValue_size, ih]
    · exact ih

theorem fold_monotone (A : ReplicationServiceAPI.App) (dir : Runtime.Directory)
    (log : SeqNum → Option ViewValue)
    (size : Nat) (init : A.Machine) (j : SeqNum) (k : SeqNum) (h : j ≤ k) :
    let lj := fold A dir log size init j
    let lk := fold A dir log size init k
    lj.done.length = size ∧ lk.done.length = size ∧
    (∀ src : Nat, src < size → (lj.done[src]!).length ≤ (lk.done[src]!).length ∧
      (lk.done[src]!).take (lj.done[src]!).length = lj.done[src]!) := by
  intro lj lk
  refine ⟨fold_size A dir log size init j, fold_size A dir log size init k, ?_⟩
  intro src _
  induction k, h using Nat.le_induction with
  | base => exact ⟨le_refl _, List.take_length⟩
  | succ k _ ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hs : (lj.done[src]!).length ≤
        ((fold A dir log size init (k + 1)).done[src]!).length ∧
        ((fold A dir log size init (k + 1)).done[src]!).take
          ((fold A dir log size init k).done[src]!).length =
          (fold A dir log size init k).done[src]! := by
      rw [fold_step]
      split
      · have := applyValue_prefix A dir size (fold A dir log size init k)
          (Dafny.IMap.get log k (by assumption)) src
        exact ⟨ih1.trans this.1, this.2⟩
      · exact ⟨ih1, List.take_length⟩
    refine ⟨hs.1, ?_⟩
    calc ((fold A dir log size init (k + 1)).done[src]!).take
          (lj.done[src]!).length
        = (((fold A dir log size init (k + 1)).done[src]!).take
            ((fold A dir log size init k).done[src]!).length).take
            (lj.done[src]!).length := by rw
                                          [List.take_take, Nat.min_eq_left ih1]
      _ = lj.done[src]! := by rw [hs.2, ih2]

def IsContig (log : SeqNum → Option ViewValue) (c : Nat) : Prop :=
  ¬ Dafny.IMap.Mem log c ∧
  ∀ n : Nat, n < c → Dafny.IMap.Mem log n

theorem contig_exists (log : SeqNum → Option ViewValue)
    (m : Nat) (h : ¬ Dafny.IMap.Mem log m) :
    ∃ c : Nat, c ≤ m ∧ IsContig log c := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hall : ∀ n : Nat, n < m → Dafny.IMap.Mem log n
    · exact ⟨m, le_refl m, h, hall⟩
    · simp only [not_forall] at hall
      obtain ⟨n, hn, hn'⟩ := hall
      obtain ⟨c, hc, hc'⟩ := ih n hn hn'
      exact ⟨c, by omega, hc'⟩

theorem contig_unique (log : SeqNum → Option ViewValue)
    (c1 : Nat) (c2 : Nat) (h : IsContig log c1 ∧ IsContig log c2) :
    c1 = c2 := by
  obtain ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩⟩ := h
  rcases Nat.lt_trichotomy c1 c2 with hc | hc | hc
  · exact absurd (h2' c1 hc) h1
  · exact hc
  · exact absurd (h1' c2 hc) h2

def BoundedBy (log : SeqNum → Option ViewValue) (b : Nat) : Prop :=
  ∀ n : Nat, Dafny.IMap.Mem log n → n < b

def LogBounded (log : SeqNum → Option ViewValue) : Prop :=
  ∃ b : Nat, BoundedBy log b

noncomputable def contig (log : SeqNum → Option ViewValue) : Nat :=
  if h : ∃ c : Nat, IsContig log c then
    Classical.choose h
  else
    0

theorem contig_is (log : SeqNum → Option ViewValue)
    (h : LogBounded log) : IsContig log (contig log) := by
  obtain ⟨b, hb⟩ := h
  have hnb : ¬ Dafny.IMap.Mem log b := fun hm => absurd (hb b hm) (lt_irrefl b)
  obtain ⟨c, -, hc⟩ := contig_exists log b hnb
  have hex : ∃ c : Nat, IsContig log c := ⟨c, hc⟩
  unfold contig
  simp only [hex, ↓reduceDIte]
  exact Classical.choose_spec hex

end ReplicationServiceRestriction
