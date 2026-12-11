import Lib4.Pbft3.ExecutionLedger
import Lib4.Pbft3.ReplicationServiceAPI
import Framework.Link.Params

open Runtime (NodeID)
open ProtocolDefinitions (SeqNum)

namespace ExecutorAPI

abbrev Counter := ProtocolDefinitions.Counter

abbrev Key := NodeID × Counter

abbrev Command := ExecutionLedger.Command

@[ext]
structure PublicParameters (Machine : Type) where
  init : Machine
  allotment : SeqNum
  dir : Runtime.Directory.Indexed
  deriving DecidableEq, Repr, Inhabited

structure Parameters (Machine : Type) extends PublicParameters Machine where
  size : NodeID
  id : NodeID
  deriving DecidableEq, Repr, Inhabited

abbrev Install :=
    Option (SeqNum × List Counter × Runtime.Message)

structure Context where
  cmds : Unit → List Command
  install : Unit → Install
  deriving Nonempty

structure Query (Result : Type) where
  snapshotAfter : Install → List Command → Runtime.Message
  allResults : Install → List Command → List (Key × Runtime.Message)

structure Node (Machine Result : Type) where
  params : ExecutorAPI.Parameters Machine
  mach : Machine
  recent : NatMap (List Result)
  height : SeqNum
  deriving DecidableEq, Repr

def recent {Result : Type} (recent : NatMap (List Result))
    (src : NodeID) : List Result :=
  recent.getD src []

def last {Result : Type} (k : Nat) (rs : List Result) : List Result :=
  if rs.length ≤ k then rs else rs.drop (rs.length - k)

def encodeResults {Result : Type} (rcodec : Codec.Bytes Result)
    (rs : List Result) : Runtime.Message :=
  if h : rs.length = 0 then
    ByteArray.empty
  else
    let b := rcodec.enc (rs[0]'(by omega))
    StreamCodec.encodeNat b.size ++ b ++ encodeResults rcodec (rs.drop 1)
termination_by rs.length
decreasing_by simp; omega

def decodeResults {Result : Type} (rcodec : Codec.Bytes Result)
    (data : Runtime.Message)
    (k : Nat) : Option (List Result × Runtime.Message) :=
  match k with
  | 0 => some ([], data)
  | k + 1 =>
    let (len, data1) := StreamCodec.decodeNat data
    if len > data1.size then
      none
    else
      let o := rcodec.dec (data1.take len)
      let rest := decodeResults rcodec (data1.drop len) k
      match o, rest with
      | some v, some r => some ([v] ++ r.1, r.2)
      | _, _ => none

def encodeRecent {Result : Type} (rcodec : Codec.Bytes Result)
    (recent : NatMap (List Result)) (id : NodeID)
    (size : NodeID) : Runtime.Message :=
  if _h : id ≥ size then
    ByteArray.empty
  else
    let rs := ExecutorAPI.recent recent id
    StreamCodec.encodeNat rs.length ++ encodeResults rcodec rs ++
      encodeRecent rcodec recent (id + 1) size
termination_by size - id
decreasing_by unfold NodeID at *; omega

def decodeRecent {Result : Type} (rcodec : Codec.Bytes Result)
    (data : Runtime.Message) (id : NodeID) (size : NodeID) :
    Option (NatMap (List Result)) :=
  if _h : id ≥ size then
    some NatMap.empty
  else
    let (k, data1) := StreamCodec.decodeNat data
    let o := decodeResults rcodec data1 k
    match o with
    | none => none
    | some r =>
      let rest := decodeRecent rcodec r.2 (id + 1) size
      match rest with
      | none => none
      | some m => some (m.insert id r.1)
termination_by size - id
decreasing_by unfold NodeID at *; omega

def encodeResultsInto {Result : Type} (rcodec : Codec.Bytes Result)
    (buf : ByteArray) : List Result → ByteArray
  | [] => buf
  | r :: rs =>
    let b := rcodec.enc r
    encodeResultsInto rcodec (StreamCodec.pushNat buf b.size ++ b) rs

def encodeRecentInto {Result : Type} (rcodec : Codec.Bytes Result)
    (recent : NatMap (List Result)) (buf : ByteArray) (id size : NodeID) :
    ByteArray :=
  if _h : id ≥ size then
    buf
  else
    let rs := ExecutorAPI.recent recent id
    encodeRecentInto rcodec recent
      (encodeResultsInto rcodec (StreamCodec.pushNat buf rs.length) rs)
      (id + 1) size
termination_by size - id
decreasing_by unfold NodeID at *; omega

def encodeSnapshotFast {Machine Result : Type} (mcodec : Codec.Bytes Machine)
    (rcodec : Codec.Bytes Result) (size : NodeID) (mach : Machine)
    (recent : NatMap (List Result)) : Runtime.Message :=
  let mb := mcodec.enc mach
  let buf := StreamCodec.pushNat (StreamCodec.pushNat
    (ByteArray.emptyWithCapacity (mb.size + 1024)) size) mb.size ++ mb
  encodeRecentInto rcodec recent buf 0 size

def decodeResultsAt {Result : Type} (rcodec : Codec.Bytes Result)
    (data : Runtime.Message) (i : Nat) (k : Nat) (acc : Array Result) :
    Option (List Result × Nat) :=
  match k with
  | 0 => some (acc.toList, i)
  | k + 1 =>
    let r := StreamCodec.decodeNatAt data i
    let j := if r.2 ≤ data.size then r.2 else data.size
    if r.1 > data.size - j then
      none
    else
      match rcodec.dec (data.extract j (j + r.1)) with
      | some v => decodeResultsAt rcodec data (j + r.1) k (acc.push v)
      | none => none

def decodeRecentAt {Result : Type} (rcodec : Codec.Bytes Result)
    (data : Runtime.Message) (i : Nat) (id : NodeID) (size : NodeID)
    (acc : Array (NodeID × List Result)) :
    Option (NatMap (List Result)) :=
  if _h : id ≥ size then
    some (acc.foldr (fun e m => m.insert e.1 e.2) NatMap.empty)
  else
    let r := StreamCodec.decodeNatAt data i
    let j := if r.2 ≤ data.size then r.2 else data.size
    match decodeResultsAt rcodec data j r.1 #[] with
    | none => none
    | some (rs, j') => decodeRecentAt rcodec data j' (id + 1) size (acc.push (id, rs))
termination_by size - id
decreasing_by unfold NodeID at *; omega

def decodeSnapshotFast {Machine Result : Type} (mcodec : Codec.Bytes Machine)
    (rcodec : Codec.Bytes Result) (data : Runtime.Message) :
    Option (Machine × NatMap (List Result)) :=
  let r1 := StreamCodec.decodeNatAt data 0
  let r2 := StreamCodec.decodeNatAt data r1.2
  let j := if r2.2 ≤ data.size then r2.2 else data.size
  if r2.1 > data.size - j then
    none
  else
    let om := mcodec.dec (data.extract j (j + r2.1))
    let orecent := decodeRecentAt rcodec data (j + r2.1) 0 r1.1 #[]
    match om, orecent with
    | some m, some rc => some (m, rc)
    | _, _ => none

def encodeSnapshot {Machine Result : Type} (mcodec : Codec.Bytes Machine)
    (rcodec : Codec.Bytes Result) (size : NodeID) (mach : Machine)
    (recent : NatMap (List Result)) : Runtime.Message :=
  let mb := mcodec.enc mach
  StreamCodec.encodeNat size ++ StreamCodec.encodeNat mb.size ++ mb ++
    encodeRecent rcodec recent 0 size

theorem encodeResults_cons {Result : Type} (rcodec : Codec.Bytes Result)
    (r : Result) (rs : List Result) :
    encodeResults rcodec (r :: rs) =
      StreamCodec.encodeNat (rcodec.enc r).size ++ rcodec.enc r ++
        encodeResults rcodec rs := by
  rw [encodeResults]; simp

theorem encodeResultsInto_eq {Result : Type} (rcodec : Codec.Bytes Result)
    (buf : ByteArray) (rs : List Result) :
    encodeResultsInto rcodec buf rs = buf ++ encodeResults rcodec rs := by
  induction rs generalizing buf with
  | nil => simp [encodeResultsInto, encodeResults]
  | cons r rs ih =>
    rw [encodeResultsInto, ih, StreamCodec.pushNat_eq, encodeResults_cons]
    simp only [ByteArray.append_assoc]

theorem encodeRecentInto_eq {Result : Type} (rcodec : Codec.Bytes Result)
    (recent : NatMap (List Result)) (buf : ByteArray) (id size : NodeID) :
    encodeRecentInto rcodec recent buf id size =
      buf ++ encodeRecent rcodec recent id size := by
  induction h : size - id using Nat.strong_induction_on generalizing buf id with
  | _ k ih =>
    rw [encodeRecentInto, encodeRecent]
    by_cases hid : id ≥ size
    · simp [hid]
    · simp only [hid, ↓reduceDIte]
      rw [ih (size - (id + 1)) (by unfold NodeID at *; omega) _ (id + 1) rfl,
        encodeResultsInto_eq, StreamCodec.pushNat_eq]
      simp only [ByteArray.append_assoc]

@[csimp] theorem encodeSnapshot_eq_fast :
    @encodeSnapshot = @encodeSnapshotFast := by
  funext Machine Result mcodec rcodec size mach recent
  rw [encodeSnapshot, encodeSnapshotFast, encodeRecentInto_eq,
    StreamCodec.pushNat_eq, StreamCodec.pushNat_eq]
  have he : ∀ c, ByteArray.emptyWithCapacity c = ByteArray.empty := fun _ => rfl
  simp [ByteArray.append_assoc, he]

def decodeSnapshot {Machine Result : Type} (mcodec : Codec.Bytes Machine)
    (rcodec : Codec.Bytes Result) (data : Runtime.Message) :
    Option (Machine × NatMap (List Result)) :=
  let (size, data1) := StreamCodec.decodeNat data
  let (mlen, data2) := StreamCodec.decodeNat data1
  if mlen > data2.size then
    none
  else
    let om := mcodec.dec (data2.take mlen)
    let orecent := decodeRecent rcodec (data2.drop mlen) 0 size
    match om, orecent with
    | some m, some r => some (m, r)
    | _, _ => none

theorem drop_clamp (data : ByteArray) (p : Nat) :
    data.drop (if p ≤ data.size then p else data.size) = data.drop p := by
  split
  · rfl
  · rw [ByteArray.drop_eq_empty data p (by omega),
      ByteArray.drop_eq_empty data data.size (Nat.le_refl _)]

theorem decodeResultsAt_eq {Result : Type} (rcodec : Codec.Bytes Result)
    (data : Runtime.Message) (i k : Nat) (acc : Array Result) :
    (decodeResultsAt rcodec data i k acc).map (fun r => (r.1, data.drop r.2)) =
      (decodeResults rcodec (data.drop i) k).map
        (fun r => (acc.toList ++ r.1, r.2)) := by
  induction k generalizing i acc with
  | zero => simp [decodeResultsAt, decodeResults]
  | succ k ih =>
    rw [decodeResultsAt, decodeResults, StreamCodec.decodeNatAt_spec]
    generalize StreamCodec.decodeNatAt data i = r
    obtain ⟨n, p⟩ := r
    simp only
    rw [← drop_clamp data p]
    generalize (if p ≤ data.size then p else data.size) = j
    simp only [ByteArray.size_drop, ByteArray.take_drop, ByteArray.drop_drop]
    by_cases hlen : n > data.size - j
    · simp [hlen]
    · simp only [hlen, ↓reduceIte]
      cases hdec : rcodec.dec (data.extract j (j + n)) with
      | none => simp
      | some v =>
        simp only
        rw [ih (j + n) (acc.push v)]
        cases decodeResults rcodec (data.drop (j + n)) k <;> simp

theorem decodeRecentAt_eq {Result : Type} (rcodec : Codec.Bytes Result)
    (data : Runtime.Message) (i : Nat) (id size : NodeID)
    (acc : Array (NodeID × List Result)) :
    decodeRecentAt rcodec data i id size acc =
      (decodeRecent rcodec (data.drop i) id size).map
        (fun m => acc.foldr (fun e m => m.insert e.1 e.2) m) := by
  induction h : size - id using Nat.strong_induction_on generalizing i id acc with
  | _ n ih =>
    rw [decodeRecentAt, decodeRecent]
    by_cases hid : id ≥ size
    · simp [hid]
    · simp only [hid, ↓reduceDIte]
      rw [StreamCodec.decodeNatAt_spec]
      generalize StreamCodec.decodeNatAt data i = r
      obtain ⟨k, p⟩ := r
      simp only
      rw [← drop_clamp data p]
      generalize (if p ≤ data.size then p else data.size) = j
      have hres := decodeResultsAt_eq rcodec data j k #[]
      cases hA : decodeResultsAt rcodec data j k #[] with
      | none =>
        rw [hA] at hres
        cases hB : decodeResults rcodec (data.drop j) k with
        | none => simp
        | some b => rw [hB] at hres; simp at hres
      | some a =>
        obtain ⟨rs, j'⟩ := a
        rw [hA] at hres
        cases hB : decodeResults rcodec (data.drop j) k with
        | none => rw [hB] at hres; simp at hres
        | some b =>
          rw [hB] at hres
          obtain ⟨b1, b2⟩ := b
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq,
            Array.toList_empty, List.nil_append] at hres
          obtain ⟨h1, h2⟩ := hres
          subst h1; subst h2
          simp only
          rw [ih (size - (id + 1)) (by unfold NodeID at *; omega) j' (id + 1)
            (acc.push (id, rs)) rfl]
          cases decodeRecent rcodec (data.drop j') (id + 1) size <;>
            simp [Array.foldr_push]

@[csimp] theorem decodeSnapshot_eq_fast :
    @decodeSnapshot = @decodeSnapshotFast := by
  funext Machine Result mcodec rcodec data
  rw [decodeSnapshot, decodeSnapshotFast]
  have h0 := StreamCodec.decodeNatAt_spec data 0
  simp only [ByteArray.drop_zero] at h0
  rw [h0]
  generalize StreamCodec.decodeNatAt data 0 = r1
  obtain ⟨sz, p1⟩ := r1
  simp only
  rw [StreamCodec.decodeNatAt_spec]
  generalize StreamCodec.decodeNatAt data p1 = r2
  obtain ⟨ml, p2⟩ := r2
  simp only
  rw [← drop_clamp data p2]
  generalize (if p2 ≤ data.size then p2 else data.size) = j
  simp only [ByteArray.size_drop, ByteArray.take_drop, ByteArray.drop_drop]
  by_cases hlen : ml > data.size - j
  · simp [hlen]
  · simp only [hlen, ↓reduceIte, decodeRecentAt_eq]
    cases mcodec.dec (data.extract j (j + ml)) <;>
      cases decodeRecent rcodec (data.drop (j + ml)) 0 sz <;> simp

def keyAt (dir : Runtime.Members) (i : NodeID) : Runtime.PublicKey :=
  (dir.key? i).getD default

def apply (A : ReplicationServiceAPI.App) (dir : Runtime.Members)
    (allotment : SeqNum) (mach : A.Machine)
    (recent : NatMap (List A.Result))
    (cmds : List ExecutorAPI.Command) :
    A.Machine × NatMap (List A.Result) :=
  if h : cmds.length = 0 then
    (mach, recent)
  else
    let key := (cmds[0]'(by omega)).1
    let oop := A.opcodec.dec (cmds[0]'(by omega)).2
    match oop with
    | some op =>
      let (mach1, res) :=
        A.update dir mach { src := keyAt dir key.1, op := op, cnt := key.2 }
      let recent1 := recent.insert key.1 (ExecutorAPI.last allotment
          (ExecutorAPI.recent recent key.1 ++ [res]))
      apply A dir allotment mach1 recent1 (cmds.drop 1)
    | none => apply A dir allotment mach recent (cmds.drop 1)
termination_by cmds.length
decreasing_by all_goals (simp; omega)

def keyAtArr (ks : Array Runtime.PublicKey) (i : NodeID) : Runtime.PublicKey :=
  ks[i]?.getD default

theorem keyAtArr_toArray (dir : Runtime.Members) (i : NodeID) :
    keyAtArr dir.ranked.toArray i = keyAt dir i := by
  simp [keyAtArr, keyAt, Runtime.Members.key?]

def applyWith (A : ReplicationServiceAPI.App) (dir : Runtime.Members)
    (ks : Array Runtime.PublicKey) (allotment : SeqNum) (mach : A.Machine)
    (recent : NatMap (List A.Result)) :
    List ExecutorAPI.Command → A.Machine × NatMap (List A.Result)
  | [] => (mach, recent)
  | c :: cs =>
    match A.opcodec.dec c.2 with
    | some op =>
      let (mach1, res) :=
        A.update dir mach { src := keyAtArr ks c.1.1, op := op, cnt := c.1.2 }
      let recent1 := recent.insert c.1.1 (ExecutorAPI.last allotment
          (ExecutorAPI.recent recent c.1.1 ++ [res]))
      applyWith A dir ks allotment mach1 recent1 cs
    | none => applyWith A dir ks allotment mach recent cs

theorem applyWith_eq (A : ReplicationServiceAPI.App) (dir : Runtime.Members)
    (allotment : SeqNum) (mach : A.Machine)
    (recent : NatMap (List A.Result))
    (cmds : List ExecutorAPI.Command) :
    applyWith A dir dir.ranked.toArray allotment mach recent cmds =
      apply A dir allotment mach recent cmds := by
  induction cmds generalizing mach recent with
  | nil => rw [apply]; simp [applyWith]
  | cons c cs ih =>
    rw [apply]
    simp only [applyWith, List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero,
      keyAtArr_toArray]
    split <;> simp only [ih]

def applyFast (A : ReplicationServiceAPI.App) (dir : Runtime.Members)
    (allotment : SeqNum) (mach : A.Machine)
    (recent : NatMap (List A.Result))
    (cmds : List ExecutorAPI.Command) :
    A.Machine × NatMap (List A.Result) :=
  match cmds with
  | [] => (mach, recent)
  | _ :: _ => applyWith A dir dir.ranked.toArray allotment mach recent cmds

@[csimp] theorem apply_eq_applyFast : @apply = @applyFast := by
  funext A dir allotment mach recent cmds
  cases cmds with
  | nil => rw [apply]; simp [applyFast]
  | cons c cs => exact (applyWith_eq A dir allotment mach recent _).symm

def counterAt (cnts : List Counter) (id : NodeID) : Counter :=
  if h : id < cnts.length then cnts[id] else 0

def installing {Machine Result : Type} (mcodec : Codec.Bytes Machine)
    (rcodec : Codec.Bytes Result) (node : Node Machine Result)
    (install : ExecutorAPI.Install) : Node Machine Result :=
  match install with
  | some (h, _, snap) =>
    if h > node.height then
      let os := decodeSnapshot mcodec rcodec snap
      match os with
      | some (mach, recent) =>
        { node with mach := mach, recent := recent, height := h }
      | none => node
    else
      node
  | none => node

def next (A : ReplicationServiceAPI.App) (node : Node A.Machine A.Result)
    (cmds : List ExecutorAPI.Command) (install : ExecutorAPI.Install) :
    Node A.Machine A.Result :=
  let (mach, recent) := apply A node.params.dir.dir
    node.params.allotment node.mach node.recent cmds
  ExecutorAPI.installing A.mcodec A.rcodec
    { node with mach := mach, recent := recent } install

def snapshotAfter (A : ReplicationServiceAPI.App)
    (node : Node A.Machine A.Result) (install : ExecutorAPI.Install)
    (cmds : List ExecutorAPI.Command) : Runtime.Message :=
  let node' := next A node cmds install
  encodeSnapshot A.mcodec A.rcodec node'.params.dir.size node'.mach node'.recent

def applied (A : ReplicationServiceAPI.App) (dir : Runtime.Members)
    (mach : A.Machine) (cmds : List ExecutorAPI.Command) :
    List (Key × A.Result) :=
  match cmds with
  | [] => []
  | c :: cs =>
    match A.opcodec.dec c.2 with
    | some op =>
      let r := A.update dir mach { src := keyAt dir c.1.1, op := op, cnt := c.1.2 }
      (c.1, r.2) :: applied A dir r.1 cs
    | none => applied A dir mach cs

def appliedWith (A : ReplicationServiceAPI.App) (dir : Runtime.Members)
    (ks : Array Runtime.PublicKey) (mach : A.Machine)
    (cmds : List ExecutorAPI.Command) : List (Key × A.Result) :=
  match cmds with
  | [] => []
  | c :: cs =>
    match A.opcodec.dec c.2 with
    | some op =>
      let r := A.update dir mach
        { src := keyAtArr ks c.1.1, op := op, cnt := c.1.2 }
      (c.1, r.2) :: appliedWith A dir ks r.1 cs
    | none => appliedWith A dir ks mach cs

theorem appliedWith_eq (A : ReplicationServiceAPI.App) (dir : Runtime.Members)
    (mach : A.Machine) (cmds : List ExecutorAPI.Command) :
    appliedWith A dir dir.ranked.toArray mach cmds = applied A dir mach cmds := by
  induction cmds generalizing mach with
  | nil => rfl
  | cons c cs ih =>
    simp only [appliedWith, applied, keyAtArr_toArray]
    split <;> simp only [ih]

def appliedFast (A : ReplicationServiceAPI.App) (dir : Runtime.Members)
    (mach : A.Machine) (cmds : List ExecutorAPI.Command) :
    List (Key × A.Result) :=
  match cmds with
  | [] => []
  | _ :: _ => appliedWith A dir dir.ranked.toArray mach cmds

@[csimp] theorem applied_eq_appliedFast : @applied = @appliedFast := by
  funext A dir mach cmds
  cases cmds with
  | nil => rfl
  | cons c cs => exact (appliedWith_eq A dir mach _).symm

def keyedRecent {Result : Type} (recent : NatMap (List Result))
    (cnts : List Counter) : List (Key × Result) :=
  (List.range cnts.length).flatMap fun i =>
    let rs := ExecutorAPI.recent recent i
    let c := counterAt cnts i
    rs.mapIdx fun j r => ((i, c - rs.length + j), r)

def recoveredAll {Machine Result : Type} (mcodec : Codec.Bytes Machine)
    (rcodec : Codec.Bytes Result) (node : Node Machine Result)
    (install : ExecutorAPI.Install) : List (Key × Result) :=
  match install with
  | some (h, cnts, snap) =>
    if h > node.height then
      match decodeSnapshot mcodec rcodec snap with
      | some (_, recent) => keyedRecent recent cnts
      | none => []
    else
      []
  | none => []

def allResults (A : ReplicationServiceAPI.App) (node : Node A.Machine A.Result)
    (install : ExecutorAPI.Install) (cmds : List ExecutorAPI.Command) :
    List (Key × Runtime.Message) :=
  (applied A node.params.dir.dir node.mach cmds ++
    recoveredAll A.mcodec A.rcodec node install).map
      (fun kr => (kr.1, A.rcodec.enc kr.2))

def snoc {α : Type} : List α → α → List α
  | [], x => [x]
  | a :: as, x => a :: snoc as x

theorem snoc_eq {α : Type} (rs : List α) (x : α) : snoc rs x = rs ++ [x] := by
  induction rs with
  | nil => rfl
  | cons a as ih => simp [snoc, ih]

def lastSnoc {α : Type} (k : Nat) (rs : List α) (x : α) : List α :=
  let n := rs.length
  if n < 4096 then
    if n + 1 ≤ k then snoc rs x
    else if k = 0 then []
    else snoc (rs.drop (n + 1 - k)) x
  else last k (rs ++ [x])

theorem lastSnoc_eq {α : Type} (k : Nat) (rs : List α) (x : α) :
    lastSnoc k rs x = last k (rs ++ [x]) := by
  unfold lastSnoc last
  simp only [snoc_eq, List.length_append, List.length_singleton]
  by_cases hn : rs.length < 4096
  · simp only [hn, ite_true]
    by_cases h1 : rs.length + 1 ≤ k
    · simp [h1]
    · simp only [h1, ite_false]
      by_cases hk : k = 0
      · subst hk; simp
      · simp only [hk, ite_false]
        rw [List.drop_append_of_le_length (by omega)]
  · simp only [hn, ite_false, List.length_append, List.length_singleton]

def keyAtE (ents : Array (Runtime.PublicKey × Runtime.Address)) (i : NodeID) :
    Runtime.PublicKey :=
  match ents[i]? with
  | some e => e.1
  | none => default

theorem keyAtE_eq (ents : Array (Runtime.PublicKey × Runtime.Address))
    (i : NodeID) : keyAtE ents i = keyAtArr (ents.map Prod.fst) i := by
  unfold keyAtE keyAtArr
  rw [Array.getElem?_map]
  cases ents[i]? <;> rfl

theorem entries_keys (d : Runtime.Directory.Indexed) :
    d.entries.map Prod.fst = d.dir.ranked.toArray := by
  apply Array.toList_inj.mp
  rw [Array.toList_map, d.keys_ok, List.toList_toArray]

def applyWithR (A : ReplicationServiceAPI.App) (dir : Runtime.Members)
    (ents : Array (Runtime.PublicKey × Runtime.Address)) (allotment : SeqNum)
    (mach : A.Machine) (recent : NatMap (List A.Result))
    (acc : List (Key × Runtime.Message)) :
    List ExecutorAPI.Command →
      A.Machine × NatMap (List A.Result) × List (Key × Runtime.Message)
  | [] => (mach, recent, acc)
  | c :: cs =>
    match A.opcodec.dec c.2 with
    | some op =>
      let (mach1, res) :=
        A.updateAt dir mach c.1.1
          { src := keyAtE ents c.1.1, op := op, cnt := c.1.2 }
      let recent1 := recent.modifyD c.1.1 [] (fun rs =>
        lastSnoc allotment rs res)
      applyWithR A dir ents allotment mach1 recent1
        ((c.1, A.rcodec.enc res) :: acc) cs
    | none => applyWithR A dir ents allotment mach recent acc cs

theorem applyWithR_eq (A : ReplicationServiceAPI.App) (dir : Runtime.Members)
    (ents : Array (Runtime.PublicKey × Runtime.Address)) (allotment : SeqNum)
    (mach : A.Machine) (recent : NatMap (List A.Result))
    (acc : List (Key × Runtime.Message)) (cmds : List ExecutorAPI.Command) :
    applyWithR A dir ents allotment mach recent acc cmds =
      ((applyWith A dir (ents.map Prod.fst) allotment mach recent cmds).1,
        (applyWith A dir (ents.map Prod.fst) allotment mach recent cmds).2,
        ((appliedWith A dir (ents.map Prod.fst) mach cmds).map
          (fun kr => (kr.1, A.rcodec.enc kr.2))).reverse ++ acc) := by
  induction cmds generalizing mach recent acc with
  | nil => simp [applyWithR, applyWith, appliedWith]
  | cons c cs ih =>
    simp only [applyWithR, applyWith, appliedWith, NatMap.modifyD_eq,
      ExecutorAPI.recent, A.updateAt_eq, keyAtE_eq, lastSnoc_eq]
    split <;> simp [ih]

def nextR (A : ReplicationServiceAPI.App) (node : Node A.Machine A.Result)
    (install : ExecutorAPI.Install) (cmds : List ExecutorAPI.Command) :
    Node A.Machine A.Result × Node A.Machine A.Result ×
      List (Key × Runtime.Message) :=
  match node with
  | { params, mach, recent, height } =>
    let r : A.Machine × NatMap (List A.Result) × List (Key × Runtime.Message) :=
      match cmds with
      | [] => (mach, recent, [])
      | _ :: _ => applyWithR A params.dir.dir params.dir.entries
          params.allotment mach recent [] cmds
    let node1 : Node A.Machine A.Result :=
      { params, mach := r.1, recent := r.2.1, height }
    (node1, ExecutorAPI.installing A.mcodec A.rcodec node1 install,
      List.reverseAux r.2.2 ((recoveredAll A.mcodec A.rcodec node1 install).map
        (fun kr => (kr.1, A.rcodec.enc kr.2))))

theorem nextR_idle (A : ReplicationServiceAPI.App) (n : Node A.Machine A.Result) :
    (nextR A n none []).2.1 = n := by
  obtain ⟨params, mach, recent, height⟩ := n
  rfl

theorem nextR_eq (A : ReplicationServiceAPI.App) (node : Node A.Machine A.Result)
    (install : ExecutorAPI.Install) (cmds : List ExecutorAPI.Command) :
    nextR A node install cmds =
      (next A node cmds none, next A node cmds install,
        allResults A node install cmds) := by
  obtain ⟨params, mach, recent, height⟩ := node
  cases cmds with
  | nil =>
    have ha : ∀ (dir : Runtime.Members) (al : SeqNum) (m : A.Machine)
        (r : NatMap (List A.Result)), apply A dir al m r [] = (m, r) := by
      intro dir al m r; rw [apply]; rfl
    simp only [nextR, next, allResults, ha, applied, List.nil_append,
      List.reverseAux_nil, Prod.mk.injEq]
    exact ⟨rfl, trivial⟩
  | cons c cs =>
    simp only [nextR, next, allResults, applyWithR_eq, entries_keys,
      applyWith_eq, appliedWith_eq, List.append_nil, List.reverseAux_eq,
      List.reverse_reverse, List.map_append, Prod.mk.injEq]
    exact ⟨rfl, trivial, rfl⟩

set_option linter.dupNamespace false in
inductive Message where
  | message
  deriving DecidableEq, Repr, Inhabited

end ExecutorAPI
