import Lib4.Replica.Ledger

open Runtime (NodeID)
open ProtocolDefinitions (SeqNum ViewValue Counter)
open Classical

namespace ReplicationServiceRestriction

def canonRecent {T : ReplicationServiceAPI.ServiceType}
    (size : Nat) (allot : Nat) (f : ReplicationServiceAPI.Logged T) :
    NatMap (List T.Result) :=
  NatMap.ofFn (min size f.done.length)
    (fun i => ExecutorAPI.last allot (f.done[i]!))

noncomputable def snapOf {T : ReplicationServiceAPI.ServiceType}
    (mcodec : Codec.Bytes T.Machine)
    (rcodec : Codec.Bytes T.Result) (size : Nat) (allot : Nat)
    (f : ReplicationServiceAPI.Logged T) : Runtime.Message :=
  ExecutorAPI.encodeSnapshot mcodec rcodec size f.mach
    (canonRecent size allot f)

def countersOf {T : ReplicationServiceAPI.ServiceType} (size : Nat)
    (f : ReplicationServiceAPI.Logged T) : List Counter :=
  Dafny.Seq.gen size (fun i : Fin size =>
    if i.val < f.done.length then (f.done[i.val]!).length else 0)

theorem encodeRecent_ge {Result : Type} (rcodec : Codec.Bytes Result)
    (r : NatMap (List Result)) (id size : NodeID) (h : id ≥ size) :
    ExecutorAPI.encodeRecent rcodec r id size = ByteArray.empty := by
  rw [ExecutorAPI.encodeRecent]; simp [h]

theorem encodeRecent_lt {Result : Type} (rcodec : Codec.Bytes Result)
    (r : NatMap (List Result)) (id size : NodeID)
    (h : id < size) : ExecutorAPI.encodeRecent rcodec r id size =
      StreamCodec.encodeNat (ExecutorAPI.recent r id).length ++
        ExecutorAPI.encodeResults rcodec
          (ExecutorAPI.recent r id) ++
        ExecutorAPI.encodeRecent rcodec r (id + 1) size := by
  rw [ExecutorAPI.encodeRecent]
  simp only [show ¬ id ≥ size by unfold NodeID at *; omega, ↓reduceDIte]

theorem encodeRecent_ext {Result : Type} (rcodec : Codec.Bytes Result)
    (r1 : NatMap (List Result)) (r2 : NatMap (List Result))
    (id : NodeID) (size : NodeID) (h : ∀ i : Nat, id ≤ i ∧ i < size →
      ExecutorAPI.recent r1 i = ExecutorAPI.recent r2 i) :
    ExecutorAPI.encodeRecent rcodec r1 id size =
      ExecutorAPI.encodeRecent rcodec r2 id size := by
  obtain ⟨n, hn⟩ : ∃ n, size - id = n := ⟨_, rfl⟩
  induction n generalizing id with
  | zero =>
    have hge : @LE.le Nat _ size id := by
      have : @HSub.hSub Nat Nat Nat _ size id = 0 := hn
      omega
    rw [encodeRecent_ge _ _ _ _ hge, encodeRecent_ge _ _ _ _ hge]
  | succ n ih =>
    have hn' : @HSub.hSub Nat Nat Nat _ size id = n + 1 := hn
    have hlt : @LT.lt Nat _ id size := by omega
    rw [encodeRecent_lt _ _ _ _ hlt, encodeRecent_lt _ _ _ _ hlt,
      h id ⟨le_refl _, hlt⟩,
      ih (id + 1) (fun i hi => h i ⟨Nat.le_of_succ_le hi.1, hi.2⟩)
        (show @HSub.hSub Nat Nat Nat _ size (id + 1) = n by omega)]

theorem decodeNat_encodeNat (k : Nat) (suffix : Runtime.Message) :
    StreamCodec.decodeNat (StreamCodec.encodeNat k ++ suffix) = (k, suffix) :=
  StreamCodec.decodeNat_encodeNat_append k suffix

theorem decodeResults_ok {Result : Type} [DecidableEq Result]
    (rcodec : Codec.Bytes Result) (rs : List Result) (suffix : Runtime.Message)
    (h : Codec.Invertible rcodec) : ExecutorAPI.decodeResults rcodec
      (ExecutorAPI.encodeResults rcodec rs ++ suffix) rs.length =
        some (rs, suffix) := by
  induction rs generalizing suffix with
  | nil =>
    simp [ExecutorAPI.encodeResults,
        ExecutorAPI.decodeResults]
  | cons r rs ih =>
    have hr : rcodec.dec (rcodec.enc r) = some r := by
      have := h r
      simpa [Codec.invertibleFor] using this
    have he : ExecutorAPI.encodeResults rcodec (r :: rs) =
        StreamCodec.encodeNat (rcodec.enc r).size ++ rcodec.enc r ++
          ExecutorAPI.encodeResults rcodec rs := by
      rw [ExecutorAPI.encodeResults]; simp
    rw [he, List.length_cons, ExecutorAPI.decodeResults]
    simp [hr, ih]

theorem encodeRecent_step {Result : Type} (rcodec : Codec.Bytes Result)
    (r : NatMap (List Result)) (id : NodeID)
    (size : NodeID) (suffix : Runtime.Message) (h : id < size) :
    let rs := ExecutorAPI.recent r id
    ExecutorAPI.encodeRecent rcodec r id size ++ suffix =
      StreamCodec.encodeNat rs.length ++
        (ExecutorAPI.encodeResults rcodec rs ++
        (ExecutorAPI.encodeRecent rcodec r (id + 1)
            size ++ suffix)) := by
  intro rs
  rw [encodeRecent_lt _ _ _ _ h]
  simp only [ByteArray.append_assoc, rs]

theorem decodeRecent_step {Result : Type} (rcodec : Codec.Bytes Result)
    (data : Runtime.Message) (id : NodeID) (size : NodeID) (rs : List Result)
    (data1 : Runtime.Message)
    (rest : Runtime.Message) (m : NatMap (List Result))
    (h1 : id < size) (h2 : StreamCodec.decodeNat data = (rs.length, data1))
    (h3 : ExecutorAPI.decodeResults rcodec data1 rs.length =
        some (rs, rest))
    (h4 : ExecutorAPI.decodeRecent rcodec rest (id + 1)
        size = some m) :
    ExecutorAPI.decodeRecent rcodec data id size =
      some (m.insert id rs) := by
  rw [ExecutorAPI.decodeRecent]
  simp only
      [show ¬ id ≥ size by unfold NodeID at *; omega, ↓reduceDIte, h2, h3, h4]

theorem recent_eq_getD {Result : Type}
    (m : NatMap (List Result)) (i : NodeID) :
    ExecutorAPI.recent m i = (m.get? i).getD [] := by
  rfl

theorem recent_insert_eq {Result : Type} (m : NatMap (List Result))
    (k i : NodeID) (v : List Result) :
    ExecutorAPI.recent (m.insert k v) i =
      if i = k then v else ExecutorAPI.recent m i := by
  rw [recent_eq_getD, recent_eq_getD, NatMap.get?_insert_eq]
  split <;> rfl

theorem decodeRecent_ok {Result : Type} [DecidableEq Result]
    (rcodec : Codec.Bytes Result)
    (r : NatMap (List Result)) (id : NodeID) (size : NodeID)
    (suffix : Runtime.Message) (h : Codec.Invertible rcodec) :
    let o := ExecutorAPI.decodeRecent rcodec
      (ExecutorAPI.encodeRecent rcodec r id size ++ suffix) id size
    o.isSome = true ∧
    (∀ ho : o.isSome = true, ∀ i : Nat, id ≤ i ∧ i < size →
      ExecutorAPI.recent (o.get ho) i =
        ExecutorAPI.recent r i) := by
  intro o
  obtain ⟨n, hn⟩ : ∃ n, size - id = n := ⟨_, rfl⟩
  induction n generalizing id with
  | zero =>
    have hge : @LE.le Nat _ size id := by
      have : @HSub.hSub Nat Nat Nat _ size id = 0 := hn
      omega
    have ho : o = some NatMap.empty := by
      simp only [o, encodeRecent_ge _ _ _ _ hge, ByteArray.empty_append]
      rw [ExecutorAPI.decodeRecent]
      simp [show id ≥ size from hge]
    refine ⟨by rw [ho]; rfl, fun _ i hi => ?_⟩
    have : @LT.lt Nat _ i i := Nat.lt_of_lt_of_le hi.2 (Nat.le_trans hge hi.1)
    exact absurd this (Nat.lt_irrefl i)
  | succ n ih =>
    have hn' : @HSub.hSub Nat Nat Nat _ size id = n + 1 := hn
    have hlt : @LT.lt Nat _ id size := by omega
    have hih :=
        ih (id + 1) (show @HSub.hSub Nat Nat Nat _ size (id + 1) = n by omega)
    obtain ⟨hs, hr⟩ := hih
    let rs := ExecutorAPI.recent r id
    let tail := ExecutorAPI.encodeRecent rcodec r (id + 1) size
    have hdata := encodeRecent_step rcodec r id size suffix hlt
    have hnat : StreamCodec.decodeNat
        (ExecutorAPI.encodeRecent rcodec r id size ++
        suffix) =
          (rs.length, ExecutorAPI.encodeResults rcodec rs ++
            (tail ++ suffix)) := by
      rw [hdata, decodeNat_encodeNat]
    have hres := decodeResults_ok rcodec rs (tail ++ suffix) h
    have hstep :=
      decodeRecent_step rcodec _ id size rs _ (tail ++ suffix) _ hlt hnat hres
      (Option.some_get hs).symm
    have ho : o = some
        (((ExecutorAPI.decodeRecent rcodec (tail ++ suffix) (id + 1)
        size).get hs).insert id rs) := hstep
    refine ⟨by rw [ho]; rfl, fun ho' i hi => ?_⟩
    have e : o.get ho' =
        ((ExecutorAPI.decodeRecent rcodec (tail ++ suffix) (id + 1)
        size).get hs).insert id rs := by simp only [ho, Option.get_some]
    rw [e, recent_insert_eq]
    split
    next hi' => rw [hi']
    next hi' => exact hr hs i ⟨Nat.lt_of_le_of_ne hi.1 (Ne.symm hi'), hi.2⟩

theorem decodeSnapshot_ok {Machine Result : Type} [DecidableEq Machine]
    [DecidableEq Result]
    (mcodec : Codec.Bytes Machine) (rcodec : Codec.Bytes Result) (size : NodeID)
    (mach : Machine) (recent : NatMap (List Result))
    (h : Codec.Invertible mcodec ∧ Codec.Invertible rcodec) :
    let o := ExecutorAPI.decodeSnapshot mcodec rcodec
      (ExecutorAPI.encodeSnapshot mcodec rcodec size mach recent)
    o.isSome = true ∧
    (∀ ho : o.isSome = true, (o.get ho).1 = mach) ∧
    (∀ ho : o.isSome = true, ∀ i : Nat, i < size →
      ExecutorAPI.recent (o.get ho).2 i =
        ExecutorAPI.recent recent i) := by
  intro o
  have hm : mcodec.dec (mcodec.enc mach) = some mach := by
    have := h.1 mach
    simpa [Codec.invertibleFor] using this
  obtain ⟨hs, hr⟩ := decodeRecent_ok rcodec recent 0 size ByteArray.empty h.2
  rw [ByteArray.append_empty] at hs hr
  obtain ⟨m, hmm⟩ := Option.isSome_iff_exists.mp hs
  have hr' : ∀ i : Nat, i < size → ExecutorAPI.recent m i =
        ExecutorAPI.recent recent i := by
    intro i hi
    have := hr hs i ⟨Nat.zero_le i, hi⟩
    simpa only [hmm, Option.get_some] using this
  have ho : o = some (mach, m) := by
    simp [o, ExecutorAPI.encodeSnapshot,
      ExecutorAPI.decodeSnapshot, hm, hmm]
  refine
      ⟨by rw [ho]; rfl,
           fun ho' => by simp only [ho, Option.get_some], fun ho' i hi => ?_⟩
  have e : (o.get ho').2 = m := by simp only [ho, Option.get_some]
  rw [e]
  exact hr' i hi

theorem recent_canonRecent {T : ReplicationServiceAPI.ServiceType}
    (size : Nat) (allot : Nat)
    (f : ReplicationServiceAPI.Logged T) (i : Nat) (h1 : i < size)
    (h2 : i < f.done.length) :
    ExecutorAPI.recent (canonRecent size allot f) i =
      ExecutorAPI.last allot (f.done[i]!) := by
  rw [recent_eq_getD, canonRecent, NatMap.get?_ofFn]
  simp [h1, h2]

theorem snapOf_decodes {T : ReplicationServiceAPI.ServiceType}
    [DecidableEq T.Machine] [DecidableEq T.Result]
    (mcodec : Codec.Bytes T.Machine) (rcodec : Codec.Bytes T.Result)
    (size : Nat) (allot : Nat) (f : ReplicationServiceAPI.Logged T)
    (h1 : Codec.Invertible mcodec ∧ Codec.Invertible rcodec)
    (h2 : f.done.length = size) :
    let o := ExecutorAPI.decodeSnapshot mcodec rcodec
      (snapOf mcodec rcodec size allot f)
    o.isSome = true ∧
    (∀ ho : o.isSome = true, (o.get ho).1 = f.mach) ∧
    (∀ ho : o.isSome = true, ∀ i : Nat, i < size →
      ExecutorAPI.recent (o.get ho).2 i =
        ExecutorAPI.last allot (f.done[i]!)) := by
  intro o
  obtain ⟨a, b, c⟩ :=
      decodeSnapshot_ok mcodec rcodec size f.mach (canonRecent size allot f) h1
  refine ⟨a, b, fun ho i hi => ?_⟩
  exact (c ho i hi).trans
      (recent_canonRecent size allot f i hi (by rw [h2]; exact hi))

theorem snapOf_executor (A : ReplicationServiceAPI.App)
    (dir : Runtime.Directory)
    (lg : SeqNum → Option ViewValue)
    (size : Nat) (init : A.Machine) (allot : Nat) (e : Nat) (mach : A.Machine)
    (recent : NatMap (List A.Result))
    (h : XOk A dir lg size init allot e mach recent) :
    ExecutorAPI.encodeSnapshot A.mcodec A.rcodec size mach recent =
      snapOf A.mcodec A.rcodec size allot
        (ReplicationServiceRestriction.fold A dir lg size init e) := by
  obtain ⟨_, _, hmach, hrec⟩ := h
  unfold snapOf ExecutorAPI.encodeSnapshot
  rw [hmach, encodeRecent_ext A.rcodec recent (canonRecent size allot _) 0 size
      (fun i hi => ?_)]
  rw [hrec i hi.2, recent_canonRecent size allot _ i hi.2
      (by rename_i hl _; rw [hl]; exact hi.2)]

noncomputable def CastOk (A : ReplicationServiceAPI.App)
    (dir : Runtime.Directory)
    (lg : SeqNum → Option ViewValue)
    (size : Nat) (init : A.Machine) (allot : Nat) (c : SeqNum × List Counter ×
        Runtime.Message) : Prop :=
  let f := ReplicationServiceRestriction.fold A dir lg size init c.1
  (∀ n : Nat, n < c.1 → Dafny.IMap.Mem lg n) ∧
  c.2.1 = countersOf size f ∧
  c.2.2 = snapOf A.mcodec A.rcodec size allot f

noncomputable def CastsOk (A : ReplicationServiceAPI.App)
    (dir : Runtime.Directory)
    (lg : SeqNum → Option ViewValue) (cps : Set (SeqNum × List Counter ×
        Runtime.Message))
    (size : Nat) (init : A.Machine) (allot : Nat) : Prop :=
  ∀ c, c ∈ cps → CastOk A dir lg size init allot c

theorem castOk_extend (A : ReplicationServiceAPI.App) (dir : Runtime.Directory)
    (lg : SeqNum → Option ViewValue) (lg' : SeqNum → Option ViewValue)
    (size : Nat) (init : A.Machine) (allot : Nat) (c : SeqNum × List Counter ×
        Runtime.Message)
    (h1 : CastOk A dir lg size init allot c) (h2 : LogExtends lg lg') :
    CastOk A dir lg' size init allot c := by
  obtain ⟨hin, hc, hs⟩ := h1
  have hf := fold_extend A dir lg lg' size init c.1 h2 hin
  refine ⟨fun n hn => (h2 n (hin n hn)).1, ?_, ?_⟩
  · show c.2.1 = countersOf size (fold A dir lg' size init c.1)
    rw [hf]; exact hc
  · show c.2.2 =
      snapOf A.mcodec A.rcodec size allot (fold A dir lg' size init c.1)
    rw [hf]; exact hs

theorem castsAgree_ok (A : ReplicationServiceAPI.App) (dir : Runtime.Directory)
    (lg : SeqNum → Option ViewValue) (cps : Set (SeqNum × List Counter ×
        Runtime.Message)) (size : Nat) (init : A.Machine) (allot : Nat)
    (h : CastsOk A dir lg cps size init allot) :
    ∀ c1 c2, c1 ∈ cps ∧ c2 ∈ cps ∧ c1.1 = c2.1 → c1 = c2 := by
  rintro c1 c2 ⟨h1, h2, he⟩
  obtain ⟨-, a1, b1⟩ := h c1 h1
  obtain ⟨-, a2, b2⟩ := h c2 h2
  obtain ⟨n1, k1, s1⟩ := c1
  obtain ⟨n2, k2, s2⟩ := c2
  simp only at he a1 b1 a2 b2
  subst he
  rw [a1, a2, b1, b2]

noncomputable def CoreOk (A : ReplicationServiceAPI.App)
    (dir : Runtime.Directory)
    (lg : SeqNum → Option ViewValue)
    (size : Nat) (init : A.Machine) (allot : Nat) (id : NodeID)
    (ln : AbstractReplicatedLogService.Node)
    (xn : AbstractExecutor.Node A.Machine A.Result) : Prop :=
  id < size ∧
  xn.height ≤ ln.exec ∧
  XOk A dir lg size init allot ln.exec xn.mach xn.recent

theorem coreOk_extend (A : ReplicationServiceAPI.App) (dir : Runtime.Directory)
    (lg : SeqNum → Option ViewValue) (lg' : SeqNum → Option ViewValue)
    (size : Nat) (init : A.Machine) (allot : Nat) (id : NodeID)
    (ln : AbstractReplicatedLogService.Node)
    (xn : AbstractExecutor.Node A.Machine A.Result)
    (h1 : CoreOk A dir lg size init allot id ln xn) (h2 : LogExtends lg lg') :
    CoreOk A dir lg' size init allot id ln xn := by
  obtain ⟨hid, hh, hx⟩ := h1
  exact ⟨hid, hh, (xOk_extend A dir lg lg' size init allot _ _ _ hx h2).1⟩

theorem installing_abs {Machine Result : Type}
    (mcodec : Codec.Bytes Machine) (rcodec : Codec.Bytes Result)
    (n n' : ExecutorAPI.Node Machine Result)
    (h1 : n.mach = n'.mach) (h2 : n.recent = n'.recent) (h3 : n.height = n'.height)
    (inst : ExecutorAPI.Install) :
    AbstractExecutor.abstract (ExecutorAPI.installing mcodec rcodec n
      inst) = AbstractExecutor.abstract
        (ExecutorAPI.installing mcodec rcodec n' inst) := by
  unfold ExecutorAPI.installing
  rcases inst with _ | ⟨h, cnts, snap⟩
  · simp [AbstractExecutor.abstract, h1, h2, h3]
  · by_cases hh : h > n.height
    · have hh' : h > n'.height := by rw [← h3]; exact hh
      simp only [hh, hh', ↓reduceIte]
      rcases ExecutorAPI.decodeSnapshot mcodec rcodec snap with _ | ⟨m, r⟩
      · simp [AbstractExecutor.abstract, h1, h2, h3]
      · simp [AbstractExecutor.abstract]
    · have hh' : ¬ h > n'.height := by rw [← h3]; exact hh
      simp [hh', AbstractExecutor.abstract, h1, h2, h3]

theorem next_any_size (A : ReplicationServiceAPI.App)
    (dir : Runtime.Directory.Indexed) (sz : Nat)
    (id : NodeID) (allot : Nat) (xn : AbstractExecutor.Node A.Machine A.Result)
    (cmds : List ExecutorAPI.Command) (inst : ExecutorAPI.Install) :
    let r := ExecutorAPI.apply A dir.dir allot xn.mach xn.recent cmds
    let xa : AbstractExecutor.Node A.Machine A.Result :=
      { mach := r.1, recent := r.2, height := xn.height }
    let nx := ExecutorAPI.next A
      (AbstractExecutor.concrete dir sz id allot xn) cmds inst
    nx.params.size = sz ∧ nx.params.dir = dir ∧
    AbstractExecutor.abstract nx =
      AbstractExecutor.next A dir id allot xn cmds inst ∧
    AbstractExecutor.abstract nx =
      AbstractExecutor.abstract (ExecutorAPI.installing A.mcodec
        A.rcodec (AbstractExecutor.concrete dir sz id allot xa) inst) := by
  intro r xa nx
  have hnx : AbstractExecutor.abstract nx =
      AbstractExecutor.abstract (ExecutorAPI.installing A.mcodec
        A.rcodec (AbstractExecutor.concrete dir sz id allot xa) inst) := by
    simp only [nx, ExecutorAPI.next]
    exact installing_abs A.mcodec A.rcodec _ _ (by rfl) (by rfl) (by rfl) inst
  have hp : nx.params = (AbstractExecutor.concrete dir sz id allot xn).params := by
    simp only [nx, ExecutorAPI.next]
    rw [show ∀ n : ExecutorAPI.Node A.Machine A.Result,
      (ExecutorAPI.installing A.mcodec A.rcodec n inst).params =
        n.params from fun n => by
          unfold ExecutorAPI.installing
          rcases inst with _ | ⟨h, cnts, snap⟩
          · rfl
          · simp only; split
            · split <;> rfl
            · rfl]
  refine ⟨by rw [hp]; rfl, by rw [hp]; rfl, ?_, hnx⟩
  show AbstractExecutor.abstract nx = AbstractExecutor.abstract
    (ExecutorAPI.next A (AbstractExecutor.concrete dir 0 id allot xn)
      cmds inst)
  rw [hnx]
  simp only [ExecutorAPI.next]
  exact installing_abs A.mcodec A.rcodec _ _ (by rfl) (by rfl) (by rfl) inst

theorem counterAt_countersOf {T : ReplicationServiceAPI.ServiceType}
    (size : Nat)
    (f : ReplicationServiceAPI.Logged T) (id : Nat) (h1 : id < size)
    (h2 : f.done.length = size) :
    ExecutorAPI.counterAt (countersOf size f) id =
      (f.done[id]!).length := by
  unfold ExecutorAPI.counterAt countersOf
  rw [dite_eq_left (by simp [Dafny.Seq.length_gen]; exact h1)]
  simp [Dafny.Seq.getElem_gen, h2, h1]

theorem installing_cast_ok (A : ReplicationServiceAPI.App)
    (dir : Runtime.Directory.Indexed)
    [DecidableEq A.Machine]
    [DecidableEq A.Result] (lg : SeqNum → Option ViewValue)
    (cps : Set (SeqNum × List Counter × Runtime.Message))
    (size : Nat) (init : A.Machine) (allot : Nat) (id : NodeID)
    (xa : AbstractExecutor.Node A.Machine A.Result) (sz : Nat)
    (sv : SeqNum × List Counter × Runtime.Message)
    (h1 : Codec.Invertible A.mcodec ∧ Codec.Invertible A.rcodec)
    (h2 : CastsOk A dir.dir lg cps size init allot) (hmem : sv ∈ cps)
    (hgt : sv.1 > xa.height) :
    let n1 := ExecutorAPI.installing A.mcodec A.rcodec
      (AbstractExecutor.concrete dir sz id allot xa) (some sv)
    n1.height = sv.1 ∧ XOk A dir.dir lg size init allot sv.1 n1.mach n1.recent := by
  intro n1
  obtain ⟨hin, -, hsnap⟩ := h2 _ hmem
  generalize hfh : fold A dir.dir lg size init sv.1 = fh at hsnap
  have hfl : fh.done.length = size := hfh ▸ fold_size A dir.dir lg size init _
  obtain ⟨hds, hdm, hdr⟩ :=
      snapOf_decodes A.mcodec A.rcodec size allot fh h1 hfl
  obtain ⟨⟨m, rc⟩, hdec⟩ := Option.isSome_iff_exists.mp hds
  have hm : m = fh.mach := by
    have := hdm hds; simpa only [hdec, Option.get_some] using this
  have hrc : ∀ i : Nat, i < size →
      ExecutorAPI.recent rc i = ExecutorAPI.last allot
        (fh.done[i]!) := by
    intro i hi
    have := hdr hds i hi; simpa only [hdec, Option.get_some] using this
  rw [← hsnap] at hdec
  have hgt' : sv.1 > (AbstractExecutor.concrete dir sz id allot xa).height := hgt
  have hn1 : n1.mach = m ∧ n1.recent = rc ∧ n1.height = sv.1 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [n1, ExecutorAPI.installing, hgt', ↓reduceIte, hdec]
  rw [hn1.1, hn1.2.1, hn1.2.2]
  refine ⟨rfl, ?_, hin, ?_, ?_⟩
  · show (fold A dir.dir lg size init sv.1).done.length = size
    rw [hfh]; exact hfl
  · show m = (fold A dir.dir lg size init sv.1).mach
    rw [hm, hfh]
  · intro i hi
    show ExecutorAPI.recent rc i = ExecutorAPI.last allot
      ((fold A dir.dir lg size init sv.1).done[i]!)
    rw [hrc i hi, hfh]

end ReplicationServiceRestriction
