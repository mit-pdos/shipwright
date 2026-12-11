import Lib4.Replica.Covers
import Lib4.ReplicatedLogService.SpecFold

open Runtime (NodeID)
open ProtocolDefinitions (SeqNum ViewValue Counter)
open Classical

namespace ReplicationServiceRestriction

noncomputable def cvsOf (lg : SeqNum → Option ViewValue) (k : SeqNum) :
    List ClientValueCodec.ClientValue :=
  if Dafny.IMap.Mem lg k then
    match (lg k).get! with
    | some x => ClientValueCodec.decodeBatch x
    | none => []
  else []

def instReach (s : SeqNum) (inst : Option (SeqNum × List Counter × Runtime.Message)) :
    SeqNum :=
  match inst with
  | some c => c.1
  | none => s

theorem fold_succ_cvs (A : ReplicationServiceAPI.App) (dir : Runtime.Directory)
    (lg : SeqNum → Option ViewValue) (size : Nat) (init : A.Machine) (k : SeqNum) :
    fold A dir lg size init (k + 1) =
      (cvsOf lg k).foldl (ReplicaAPI.applyCV A dir size) (fold A dir lg size init k) := by
  rw [fold_step]
  unfold cvsOf
  by_cases hm : Dafny.IMap.Mem lg k
  · rw [dite_of_pos hm, ite_eq_left hm]
    have hg : Dafny.IMap.get lg k hm = (lg k).get! := by
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hm
      simp [Dafny.IMap.get, hx]
    rw [hg]
    cases (lg k).get! with
    | none => rfl
    | some x => rfl
  · rw [dite_of_neg hm, ite_eq_right hm]
    rfl

theorem tally_succ_cvs (wf : Runtime.Message → Bool) (lg : SeqNum → Option ViewValue)
    (size : Nat) (k : SeqNum) :
    AbstractReplicatedLogService.fold wf lg size (k + 1) =
      (cvsOf lg k).foldl (AbstractReplicatedLogService.applyCV wf size)
        (AbstractReplicatedLogService.fold wf lg size k) := by
  show (if Dafny.IMap.Mem lg k then AbstractReplicatedLogService.applyValue wf size
      (AbstractReplicatedLogService.fold wf lg size k) (lg k).get!
    else AbstractReplicatedLogService.fold wf lg size k) = _
  unfold cvsOf
  by_cases hm : Dafny.IMap.Mem lg k
  · rw [ite_eq_left hm, ite_eq_left hm]
    unfold AbstractReplicatedLogService.applyValue
    cases (lg k).get! with
    | none => rfl
    | some x => rfl
  · rw [ite_eq_right hm, ite_eq_right hm]
    rfl

theorem slotCmds_cvs (wf : Runtime.Message → Bool) (lg : SeqNum → Option ViewValue)
    (size : Nat) (k : SeqNum) :
    AbstractReplicatedLogService.slotCmds wf lg size k =
      (ExecutionLedger.executeBatch wf size
        (AbstractReplicatedLogService.ledgerOf
          (AbstractReplicatedLogService.cntsAt wf lg size k) size) (cvsOf lg k)).2.1 :=
  AbstractReplicatedLogService.slotCmds_eq wf lg size k

theorem tally_counts (A : ReplicationServiceAPI.App) (dir : Runtime.Directory)
    (lg : SeqNum → Option ViewValue) (size : Nat) (init : A.Machine) :
    ∀ k : SeqNum, ∀ src : Nat, src < size →
      AbstractReplicatedLogService.cntsAt (wf A.opcodec) lg size k src =
        ((fold A dir lg size init k).done[src]!).length := by
  intro k
  induction k with
  | zero =>
    intro src hs
    show ((AbstractReplicatedLogService.initLogged size).done[src]!).length =
      ((ReplicaAPI.initLogged size init : ReplicationServiceAPI.Logged A.toServiceType).done[src]!).length
    simp [AbstractReplicatedLogService.initLogged, ReplicaAPI.initLogged, Dafny.Seq.gen,
      hs]
  | succ k ih =>
    intro src hs
    have hL := fun s hs' => AbstractReplicatedLogService.expected_ledgerOf
      (AbstractReplicatedLogService.cntsAt (wf A.opcodec) lg size k) size s hs'
    have hT := (AbstractReplicatedLogService.executeBatch_tally (wf A.opcodec) size
      (cvsOf lg k) _ _ (AbstractReplicatedLogService.fold_length _ lg size k) hL).1
    have hR := (executeBatch_ok A dir size 0 (cvsOf lg k)
      (AbstractReplicatedLogService.ledgerOf
        (AbstractReplicatedLogService.cntsAt (wf A.opcodec) lg size k) size)
      (fold A dir lg size init k) (fold A dir lg size init k).mach
      (canonRecent size 0 (fold A dir lg size init k))
      (fold_size A dir lg size init k)
      (fun s hs' => (hL s hs').trans (ih s hs')) rfl
      (fun i hi => recent_canonRecent size 0 _ i hi
        (by rw [fold_size]; exact hi))).2.1
    show ((AbstractReplicatedLogService.fold (wf A.opcodec) lg size (k + 1)).done[src]!).length = _
    rw [tally_succ_cvs, fold_succ_cvs, ← hT src hs, hR src hs]

theorem slot_ok (A : ReplicationServiceAPI.App) (dir : Runtime.Directory)
    (lg : SeqNum → Option ViewValue) (size : Nat) (init : A.Machine) (allot : Nat)
    (k : SeqNum) (mach : A.Machine) (recent : NatMap (List A.Result))
    (hx : XOk A dir lg size init allot k mach recent) (hk : Dafny.IMap.Mem lg k) :
    let cs := AbstractReplicatedLogService.slotCmds (wf A.opcodec) lg size k
    let r := ExecutorAPI.apply A dir allot mach recent cs
    XOk A dir lg size init allot (k + 1) r.1 r.2 ∧
    KeyedIn size (fold A dir lg size init (k + 1))
      (ExecutorAPI.applied A dir mach cs) ∧
    Covers size (fold A dir lg size init k) (fold A dir lg size init (k + 1))
      (ExecutorAPI.applied A dir mach cs) := by
  intro cs r
  obtain ⟨hlen, hlg, hmach, hrec⟩ := hx
  have hcnt : ∀ s, s < size → ExecutionLedger.expected
      (AbstractReplicatedLogService.ledgerOf
        (AbstractReplicatedLogService.cntsAt (wf A.opcodec) lg size k) size) s =
      ((fold A dir lg size init k).done[s]!).length := fun s hs =>
    (AbstractReplicatedLogService.expected_ledgerOf _ size s hs).trans
      (tally_counts A dir lg size init k s hs)
  have hcs : cs = _ := slotCmds_cvs (wf A.opcodec) lg size k
  have hO := executeBatch_ok A dir size allot (cvsOf lg k) _ _ mach recent hlen hcnt
    hmach hrec
  have hA := executeBatch_applied A dir size (cvsOf lg k) _ _ mach hlen hcnt hmach
  have hC := executeBatch_covers A dir size (cvsOf lg k) _ _ mach hlen hcnt hmach
  rw [← fold_succ_cvs] at hO hA hC
  simp only [r]
  rw [hcs]
  obtain ⟨o1, -, o3, o4⟩ := hO
  exact ⟨⟨o1, below_succ_mem _ hlg hk, o3, o4⟩, hA, hC⟩

theorem cmds_ok (A : ReplicationServiceAPI.App) (dir : Runtime.Directory)
    (lg : SeqNum → Option ViewValue) (size : Nat) (init : A.Machine) (allot : Nat) :
    ∀ (d a : Nat) (mach : A.Machine) (recent : NatMap (List A.Result)),
    XOk A dir lg size init allot a mach recent →
    (∀ n : Nat, n < a + d → Dafny.IMap.Mem lg n) →
    let cs := AbstractReplicatedLogService.cmdsOf (wf A.opcodec) lg size a (a + d)
    let r := ExecutorAPI.apply A dir allot mach recent cs
    XOk A dir lg size init allot (a + d) r.1 r.2 ∧
    KeyedIn size (fold A dir lg size init (a + d))
      (ExecutorAPI.applied A dir mach cs) ∧
    Covers size (fold A dir lg size init a) (fold A dir lg size init (a + d))
      (ExecutorAPI.applied A dir mach cs) := by
  intro d
  induction d with
  | zero =>
    intro a mach recent hx _
    simp only [Nat.add_zero]
    rw [AbstractReplicatedLogService.cmdsOf_nil _ _ _ _ _ (le_refl _), apply_nil,
      applied_nil]
    exact ⟨hx, keyedIn_nil size _, covers_self size _ _⟩
  | succ d ih =>
    intro a mach recent hx hm
    have hcons := AbstractReplicatedLogService.cmdsOf_cons (wf A.opcodec) lg size a
      (a + (d + 1)) (Nat.lt_add_of_pos_right (Nat.succ_pos d))
    have e : a + (d + 1) = a + 1 + d := by omega
    rw [e] at hcons hm ⊢
    dsimp only
    rw [hcons, apply_append, applied_append A dir allot mach recent]
    obtain ⟨s1, s2, s3⟩ := slot_ok A dir lg size init allot a mach recent hx
      (hm a (by omega))
    obtain ⟨i1, i2, i3⟩ := ih (a + 1) _ _ s1 (fun n hn => hm n (by omega))
    refine ⟨i1, keyedIn_append size _ _ _
      (keyedIn_mono size _ _ _ (doneExtends_fold A dir lg size init _ _ (by omega)) s2)
      i2, covers_append size _ _ _ _ _
        (doneExtends_fold A dir lg size init _ _ (by omega)) s3 i3⟩

theorem exec_step (A : ReplicationServiceAPI.App) (dir : Runtime.Directory.Indexed)
    [DecidableEq A.Machine] [DecidableEq A.Result] (lg : SeqNum → Option ViewValue)
    (cps : Set (SeqNum × List Counter × Runtime.Message)) (size : Nat)
    (init : A.Machine) (allot : Nat) (id : NodeID)
    (ln : AbstractReplicatedLogService.Node)
    (xn : AbstractExecutor.Node A.Machine A.Result) (s : SeqNum)
    (inst : Option (SeqNum × List Counter × Runtime.Message))
    (h1 : Codec.Invertible A.mcodec ∧ Codec.Invertible A.rcodec)
    (h2 : CastsOk A dir.dir lg cps size init allot)
    (h3 : CoreOk A dir.dir lg size init allot id ln xn) (h4 : ln.exec ≤ s)
    (h5 : ∀ n : Nat, n < s → Dafny.IMap.Mem lg n)
    (h6 : ∀ c, inst = some c → s < c.1 ∧ c ∈ cps) :
    let cmds := AbstractReplicatedLogService.cmdsOf (wf A.opcodec) lg size ln.exec s
    let xn' := AbstractExecutor.next A dir id allot xn cmds inst
    let xa := AbstractExecutor.next A dir id allot xn cmds none
    let e' := instReach s inst
    XOk A dir.dir lg size init allot e' xn'.mach xn'.recent ∧ xn'.height ≤ e' ∧
    XOk A dir.dir lg size init allot s xa.mach xa.recent ∧ s ≤ e' := by
  intro cmds xn' xa0 e'
  obtain ⟨-, hh0, hx0⟩ := h3
  obtain ⟨k1, -, -⟩ := cmds_ok A dir.dir lg size init allot (s - ln.exec) ln.exec xn.mach
    xn.recent hx0 (fun n hn => h5 n (lt_of_lt_of_le hn (le_of_eq (Nat.add_sub_cancel' h4))))
  rw [Nat.add_sub_cancel' h4] at k1
  let r := ExecutorAPI.apply A dir.dir allot xn.mach xn.recent cmds
  let xa : AbstractExecutor.Node A.Machine A.Result :=
    { mach := r.1, recent := r.2, height := xn.height }
  obtain ⟨-, -, hN3, hN4⟩ := next_any_size A dir 0 id allot xn cmds inst
  have hxn' : xn' = AbstractExecutor.abstract (ExecutorAPI.installing
      A.mcodec A.rcodec (AbstractExecutor.concrete dir 0 id allot xa) inst) :=
    hN3.symm.trans hN4
  have hxa : xa0 = xa := by
    obtain ⟨-, -, hM3, hM4⟩ := next_any_size A dir 0 id allot xn cmds none
    exact hM3.symm.trans hM4
  rw [hxa]
  rcases hi : inst with _ | c
  · have e : xn' = xa := by rw [hxn', hi]; rfl
    have he : e' = s := by simp only [e', hi, instReach]
    rw [e, he]
    exact ⟨k1, le_trans hh0 h4, k1, le_refl _⟩
  · obtain ⟨hlt, hmem⟩ := h6 c hi
    have hgt : c.1 > xa.height := lt_of_le_of_lt (le_trans hh0 h4) hlt
    obtain ⟨i1, i2⟩ := installing_cast_ok A dir lg cps size init allot id xa 0 c
      h1 h2 hmem hgt
    have he : e' = c.1 := by simp only [e', hi, instReach]
    rw [hxn', hi, he]
    exact ⟨i2, le_of_eq i1, k1, le_of_lt hlt⟩

theorem allResults_keyed (A : ReplicationServiceAPI.App)
    (dir : Runtime.Directory.Indexed) [DecidableEq A.Machine] [DecidableEq A.Result]
    (lg : SeqNum → Option ViewValue)
    (cps : Set (SeqNum × List Counter × Runtime.Message)) (size : Nat)
    (init : A.Machine) (allot : Nat) (id : NodeID)
    (ln : AbstractReplicatedLogService.Node)
    (xn : AbstractExecutor.Node A.Machine A.Result) (sz : Nat) (s : SeqNum)
    (inst : Option (SeqNum × List Counter × Runtime.Message))
    (h1 : Codec.Invertible A.mcodec ∧ Codec.Invertible A.rcodec)
    (h2 : CastsOk A dir.dir lg cps size init allot)
    (h3 : CoreOk A dir.dir lg size init allot id ln xn) (h4 : ln.exec ≤ s)
    (h5 : ∀ n : Nat, n < s → Dafny.IMap.Mem lg n)
    (h6 : ∀ c, inst = some c → s < c.1 ∧ c ∈ cps) :
    let cmds := AbstractReplicatedLogService.cmdsOf (wf A.opcodec) lg size ln.exec s
    let e' := instReach s inst
    let cn := AbstractExecutor.concrete dir sz id allot xn
    KeyedIn size (fold A dir.dir lg size init e')
      (ExecutorAPI.applied A dir.dir xn.mach cmds ++
        ExecutorAPI.recoveredAll A.mcodec A.rcodec cn inst) := by
  intro cmds e' cn
  obtain ⟨-, -, hx0⟩ := h3
  obtain ⟨-, k2, -⟩ := cmds_ok A dir.dir lg size init allot (s - ln.exec) ln.exec xn.mach
    xn.recent hx0 (fun n hn => h5 n (lt_of_lt_of_le hn (le_of_eq (Nat.add_sub_cancel' h4))))
  rw [Nat.add_sub_cancel' h4] at k2
  have hse : s ≤ e' := by
    simp only [e']; rcases hi : inst with _ | c
    · exact le_refl _
    · exact le_of_lt (h6 c hi).1
  refine keyedIn_append size _ _ _
    (keyedIn_mono size _ _ _ (doneExtends_fold A dir.dir lg size init _ _ hse) k2) ?_
  rcases hi : inst with _ | c
  · simp only [ExecutorAPI.recoveredAll]
    exact keyedIn_nil size _
  · have he : e' = c.1 := by simp only [e', hi, instReach]
    rw [he]
    exact recoveredAll_ok A dir lg cps size init allot id xn sz c h1 h2 (h6 c hi).2

theorem allResults_covers (A : ReplicationServiceAPI.App)
    (dir : Runtime.Directory.Indexed) [DecidableEq A.Machine] [DecidableEq A.Result]
    (lg : SeqNum → Option ViewValue)
    (cps : Set (SeqNum × List Counter × Runtime.Message)) (size : Nat)
    (init : A.Machine) (allot : Nat) (id : NodeID)
    (ln : AbstractReplicatedLogService.Node)
    (xn : AbstractExecutor.Node A.Machine A.Result) (sz : Nat) (s : SeqNum)
    (inst : Option (SeqNum × List Counter × Runtime.Message))
    (h1 : Codec.Invertible A.mcodec ∧ Codec.Invertible A.rcodec)
    (h2 : CastsOk A dir.dir lg cps size init allot)
    (h3 : CoreOk A dir.dir lg size init allot id ln xn) (h4 : ln.exec ≤ s)
    (h5 : ∀ n : Nat, n < s → Dafny.IMap.Mem lg n)
    (h6 : ∀ c, inst = some c → s < c.1 ∧ c ∈ cps) :
    let cmds := AbstractReplicatedLogService.cmdsOf (wf A.opcodec) lg size ln.exec s
    let e' := instReach s inst
    let cn := AbstractExecutor.concrete dir sz id allot xn
    let L := ExecutorAPI.applied A dir.dir xn.mach cmds ++
        ExecutorAPI.recoveredAll A.mcodec A.rcodec cn inst
    (∀ i, i < size → ∀ c, ((fold A dir.dir lg size init ln.exec).done[i]!).length ≤ c →
      c < ((fold A dir.dir lg size init s).done[i]!).length → ∃ r, ((i, c), r) ∈ L) ∧
    (inst.isSome = true → ∀ i, i < size → ∀ c,
      ((fold A dir.dir lg size init e').done[i]!).length - allot ≤ c →
      c < ((fold A dir.dir lg size init e').done[i]!).length → ∃ r, ((i, c), r) ∈ L) := by
  intro cmds e' cn L
  obtain ⟨-, hh0, hx0⟩ := h3
  obtain ⟨-, -, k3⟩ := cmds_ok A dir.dir lg size init allot (s - ln.exec) ln.exec xn.mach
    xn.recent hx0 (fun n hn => h5 n (lt_of_lt_of_le hn (le_of_eq (Nat.add_sub_cancel' h4))))
  rw [Nat.add_sub_cancel' h4] at k3
  refine ⟨fun i hi c hc1 hc2 => ?_, fun hs i hi c hc1 hc2 => ?_⟩
  · obtain ⟨r, hr⟩ := k3 i hi c hc1 hc2
    exact ⟨r, List.mem_append_left _ hr⟩
  · obtain ⟨c0, hc0⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨hlt, hmem⟩ := h6 c0 hc0
    have he : e' = c0.1 := by simp only [e', hc0, instReach]
    rw [he] at hc1 hc2
    have hgt : c0.1 > xn.height := lt_of_le_of_lt (le_trans hh0 h4) hlt
    obtain ⟨r, hr⟩ := recoveredAll_covers A dir lg cps size init allot id xn sz c0
      h1 h2 hmem hgt i hi c hc1 hc2
    refine ⟨r, List.mem_append_right _ ?_⟩
    simp only [cn, hc0] at hr ⊢
    exact hr

end ReplicationServiceRestriction
