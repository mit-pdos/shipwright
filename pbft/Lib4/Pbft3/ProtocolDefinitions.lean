import Framework.Codec
import Framework.Rank
import Framework.Dafny.Map

open Runtime (NodeID Time Signature)

namespace ProtocolDefinitions

abbrev SeqNum := Nat

abbrev View := Nat

abbrev Sig := Signature

abbrev ViewProof := Runtime.Message

abbrev Value := Runtime.Message

abbrev Counter := Nat

abbrev ViewValue := Option Value

def NewViewProofShape (pf : ViewProof) : Prop :=
  pf = [0].toByteArray ∨ (pf.size > 0 ∧ pf[0]! = 1)

def leader (leader0 : NodeID) (size : NodeID) (view : View) : Nat :=
  if h : view = 0 then
    leader0
  else
    let leader := ProtocolDefinitions.leader leader0 size (view-1)
    if leader+1 ≥ size then
      0
    else
      leader+1
termination_by view
decreasing_by unfold View at *; omega

def leaderImpl (leader0 : NodeID) (size : NodeID) (view : View) : Nat :=
  if view = 0 then
    leader0
  else if size = 0 then
    0
  else
    let j := (view - 1) % size
    let t := (if leader0 + 1 ≥ size then 0 else leader0 + 1) + j
    if t < size then t else t - size

theorem leader_succ (leader0 : NodeID)
    (size : NodeID) (v : View) : leader leader0 size (v + 1) =
      if leader leader0 size v +
        1 ≥ size then 0 else leader leader0 size v + 1 := by
  rw [leader]
  simp

theorem leader_lt (leader0 : NodeID) (size : NodeID) (view : View)
    (h : leader0 < size) : leader leader0 size view < size := by
  induction view with
  | zero => rw [leader]; simpa using h
  | succ v ih =>
    rw [leader_succ]
    split <;> omega

theorem leader_unsized (leader0 : NodeID) (view : View) (h : view > 0) :
    leader leader0 0 view = 0 := by
  obtain ⟨v, rfl⟩ : ∃ v, view = v + 1 := ⟨view - 1, by unfold View at *; omega⟩
  rw [leader_succ]
  simp

theorem leader_rotates (leader0 : NodeID)
    (size : NodeID) (j : Nat) (h : j < size) :
    let first := if leader0 + 1 ≥ size then 0 else leader0 + 1
    let t := first + j
    ProtocolDefinitions.leader leader0 size (1 + j) =
      if t < size then t else t - size := by
  simp only
  unfold NodeID at *
  have hfirst : (if leader0 + 1 ≥ size then 0 else leader0 + 1) < size := by
    split <;> omega
  have h1 : ProtocolDefinitions.leader leader0 size 1 = if leader0 +
      1 ≥ size then 0 else leader0 + 1 := by
    rw [show (1 : Nat) = 0 + 1 from rfl, leader_succ,
         ProtocolDefinitions.leader]
    simp
  generalize (if leader0 + 1 ≥ size then 0 else leader0 + 1) =
      first at hfirst h1 ⊢
  induction j with
  | zero => simp [h1, hfirst]
  | succ j ih =>
    have ih := ih (by omega)
    rw [show 1 + (j + 1) = (1 + j) + 1 by omega, leader_succ, ih]
    split <;> split <;> split <;> omega

theorem leader_lap (leader0 : NodeID) (size : NodeID) (v : View)
    (h : size > 0 ∧ v > 0) :
    ProtocolDefinitions.leader leader0 size (v + size) =
      ProtocolDefinitions.leader leader0 size v := by
  obtain ⟨hs, hv⟩ := h
  unfold NodeID View at *
  induction v, hv using Nat.le_induction with
  | base =>
    have h1 := leader_rotates leader0 size (size - 1) (by omega)
    have h0 := leader_rotates leader0 size 0 hs
    simp only [Nat.add_zero] at h1 h0
    rw [show 1 + size = (1 + (size - 1)) + 1 by omega, leader_succ, h1, h0]
    have hfirst : (if leader0 + 1 ≥ size then 0 else leader0 + 1) < size := by
      split <;> omega
    generalize (if leader0 + 1 ≥ size then 0 else leader0 + 1) =
        first at hfirst ⊢
    clear h0 h1
    simp only [hfirst, ite_true]
    by_cases ha : first + (size - 1) < size
    · simp only [ha, ite_true]
      split <;> omega
    · simp only [ha, ite_false]
      split <;> omega
  | succ v hv ih =>
    rw
        [show v + 1 + size = (v + size) +
          1 by omega, leader_succ, ih, leader_succ]

theorem leader_periodic (leader0 : NodeID) (size : NodeID)
    (j : Nat) (k : Nat) (h : size > 0) :
    leader leader0 size (1 + j + k * size) = leader leader0 size (1 + j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 1 + j + (k + 1) * size = (1 + j + k * size) + size by
      rw [Nat.succ_mul]; omega]
    rw [leader_lap leader0 size _ ⟨h, by show 0 < 1 + j + k * size; omega⟩, ih]

@[csimp] theorem leader_eq_leaderImpl : @leader = @leaderImpl := by
  funext leader0 size view
  unfold leaderImpl
  unfold NodeID View at *
  by_cases hv : view = 0
  · subst hv
    rw [leader]
    simp
  · by_cases hs : size = 0
    · subst hs
      simp only [hv, ite_false, ite_true]
      exact leader_unsized leader0 view (Nat.pos_of_ne_zero hv)
    · simp only [hv, hs, ite_false]
      have hj : (view - 1) % size < size := Nat.mod_lt _ (by omega)
      have hview : view = 1 + (view - 1) % size + (view - 1) / size * size := by
        have := Nat.mod_add_div' (view - 1) size
        omega
      have hp :=
          leader_periodic leader0 size ((view - 1) % size) ((view - 1) / size)
          (Nat.pos_of_ne_zero hs)
      rw [← hview] at hp
      rw [hp]
      exact leader_rotates leader0 size _ hj

def duration (duration0 : Time) (size : NodeID) (view : View) : Nat :=
  if h : view = 0 then
    duration0
  else
    let duration := ProtocolDefinitions.duration duration0 size (view-1)
    duration + duration + 1
termination_by view
decreasing_by unfold View at *; omega

theorem duration_succ (duration0 : Time)
    (size : NodeID) (v : View) : duration duration0 size (v + 1) =
      duration duration0 size v + duration duration0 size v + 1 := by
  rw [duration]
  simp

theorem duration_grows (duration0 : Time) (size : NodeID) (v : View) (w : View)
    (h : v ≤ w) : duration duration0 size v ≤ duration duration0 size w := by
  induction w, h using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ w _ ih =>
    rw [duration_succ]
    omega

def expired (duration0 : Time) (size : NodeID) (view : View)
    (start : Time) (time : Time) : Bool :=
  decide (start + duration duration0 size view < time)

def expiredImplLoop (view : View) (gap : Nat) (d : Nat) (v : Nat) : Nat :=
  if h : v < view ∧ d < gap then
    expiredImplLoop view gap (d + d + 1) (v + 1)
  else
    d
termination_by view - v
decreasing_by omega

def expiredImpl (duration0 : Time) (_size : NodeID) (view : View)
    (start : Time) (time : Time) : Bool :=
  if time ≤ start then
    false
  else
    let gap := time - start
    let d := expiredImplLoop view gap duration0 0
    decide (d < gap)

theorem expiredImplLoop_invariant (duration0 : Time)
    (size : NodeID) (view : View) (gap : Nat) (d : Nat) (v : Nat)
    (hv : v ≤ view) (hd : d = duration duration0 size v) :
    expiredImplLoop view gap d v < gap ↔
      duration duration0 size view < gap := by
  induction d, v using ProtocolDefinitions.expiredImplLoop.induct view gap with
  | case1 d v hc ih =>
    rw [expiredImplLoop]
    simp only [hc]
    exact ih (by omega) (by rw [duration_succ, hd])
  | case2 d v hc =>
    rw [expiredImplLoop]
    simp only [hc, dite_false]
    by_cases h1 : v < view
    · have h2 : ¬ d < gap := fun h2 => hc ⟨h1, h2⟩
      have := duration_grows duration0 size v view hv
      omega
    · have : v = view := by omega
      subst this hd
      exact Iff.rfl

@[csimp] theorem expired_eq_expiredImpl : @expired = @expiredImpl := by
  funext duration0 size view start time
  unfold expired expiredImpl
  unfold Time NodeID View at *
  by_cases ht : time ≤ start
  · simp only [ht, ite_true]
    simp
    omega
  · simp only [ht, ite_false]
    have :=
      expiredImplLoop_invariant duration0 size view (time - start) duration0 0
      (Nat.zero_le _) (by rw [duration]; simp)
    simp only [decide_eq_decide]
    omega

structure ValueCertificate where
  view : View
  votedata : Runtime.Message
  voters : List (NodeID × Signature)
  deriving DecidableEq, Repr, Inhabited

def encodeVoters (voters : List (NodeID × Signature)) : Codec.BytesT :=
  if h : voters = [] then
    [0].toByteArray
  else
    let sig := (voters[0]'(by
      cases voters with
      | nil => exact absurd rfl h
      | cons _ _ => simp)).2
    [1].toByteArray ++ StreamCodec.encodeNat (voters[0]'(by
      cases voters with
      | nil => exact absurd rfl h
      | cons _ _ => simp)).1 ++
      StreamCodec.encodeNat sig.size ++ sig ++ encodeVoters (voters.drop 1)
termination_by voters.length
decreasing_by
  cases voters with
  | nil => exact absurd rfl h
  | cons _ _ => simp

theorem decodeNat_length_le (data : ByteArray) :
    (StreamCodec.decodeNat data).2.size ≤ data.size := by
  by_cases h : data.size > 0
  · exact Nat.le_of_lt (StreamCodec.decodeNat_spec data h)
  · rw [StreamCodec.decodeNat_nil data (by omega)]
    simp

def decodeVoters (data : Codec.BytesT) :
    List (NodeID × Signature) × Codec.BytesT :=
  if h : data.size < 1 then
    ([], data)
  else if data[0]'(by omega) = 0 then
    ([], data.drop 1)
  else
    let r1 := StreamCodec.decodeNat (data.drop 1)
    let src := r1.1
    let data1 := r1.2
    let r2 := StreamCodec.decodeNat data1
    let siglen := r2.1
    let data2 := r2.2
    if siglen ≤ data2.size then
      let sig := data2.take siglen
      let rest := decodeVoters (data2.drop siglen)
      ([(src, sig)] ++ rest.1, rest.2)
    else
      ([], ByteArray.empty)
termination_by data.size
decreasing_by
  have h1 := decodeNat_length_le (data.drop 1)
  have h2 := decodeNat_length_le (StreamCodec.decodeNat (data.drop 1)).2
  simp only [ByteArray.size_drop] at *
  omega

def encodeValueCertificate (cert : ValueCertificate) : Codec.BytesT :=
  let viewbytes := StreamCodec.encodeNat cert.view
  viewbytes ++ encodeVoters cert.voters ++ cert.votedata

def decodeValueCertificate (data : Codec.BytesT) : Option ValueCertificate :=
  let (view, data1) := StreamCodec.decodeNat data
  let (voters, votedata) := decodeVoters data1
  some { view := view, votedata := votedata, voters := voters }

structure FlatViewSummaryItem where
  idx : SeqNum
  cert : ValueCertificate
  deriving DecidableEq, Repr, Inhabited

structure ViewSummary where
  certs : Dafny.Map SeqNum (ValueCertificate × ViewValue)
  start : SeqNum
  size : SeqNum
  deriving DecidableEq, Repr, Inhabited

def flattenViewSummaryItems (summary : ViewSummary) :
    List FlatViewSummaryItem :=
  if h : summary.size = 0 then
    []
  else
    let last := summary.start + (summary.size-1)
    let rest := flattenViewSummaryItems { summary with size := summary.size-1 }
    if hm : last ∈ summary.certs then
      rest ++ [{ idx := last, cert := (summary.certs.get last hm).1 }]
    else
      rest
termination_by summary.size
decreasing_by unfold SeqNum at *; omega

def mergeViewSummaryCerts
    (certs : Dafny.Map SeqNum (ValueCertificate × ViewValue))
    (certs' : Dafny.Map SeqNum (ValueCertificate × ViewValue)) (min : SeqNum)
    (max : SeqNum) : Dafny.Map SeqNum (ValueCertificate × ViewValue) :=
  (List.range (max - min)).foldl
    (fun (acc : Dafny.Map SeqNum (ValueCertificate × ViewValue)) (k : Nat) =>
      let idx := min + k
      if idx ∈ certs ∨ idx ∈ certs' then
        acc.insert idx
          (if idx ∉ certs.keys then
            certs'.get! idx
          else if idx ∉ certs'.keys then
            certs.get! idx
          else if (certs.get! idx).1.view > (certs'.get! idx).1.view then
            certs.get! idx
          else
            certs'.get! idx)
      else
        acc)
    Dafny.Map.empty

def mergeViewSummary (summary : ViewSummary) (summary' : ViewSummary) :
    ViewSummary :=
  let end_ := summary.start + summary.size
  let end' := summary'.start + summary'.size

  let min :=
      if summary.start < summary'.start then summary.start else summary'.start
  let max := if end_ > end' then end_ else end'

  { certs := mergeViewSummaryCerts summary.certs summary'.certs min max,
    start := min,
    size := max - min }

def mergeViewSummaries (summaries : List ViewSummary) : ViewSummary :=
  if h : summaries.length = 0 then
    { certs := Dafny.Map.empty, start := 0, size := 0 }
  else if h1 : summaries.length = 1 then
    summaries[0]'(by omega)
  else
    let rest := mergeViewSummaries (summaries.drop 1)
    mergeViewSummary (summaries[0]'(by omega)) rest
termination_by summaries.length
decreasing_by simp; omega

structure Pile where
  nums : List Nat
  data : List Codec.BytesT
  deriving DecidableEq, Repr, Inhabited

def encodePileNums (nums : List Nat) : Codec.BytesT :=
  if h : nums.length = 0 then
    ByteArray.empty
  else
    StreamCodec.encodeNat (nums[0]'(by omega)) ++ encodePileNums (nums.drop 1)
termination_by nums.length
decreasing_by simp; omega

def encodePileData (data : List Codec.BytesT) : Codec.BytesT :=
  if h : data.length = 0 then
    ByteArray.empty
  else
    StreamCodec.encodeNat (data[0]'(by omega)).size ++ data[0]'(by omega) ++
      encodePileData (data.drop 1)
termination_by data.length
decreasing_by simp; omega

def encodePile (pile : Pile) : Codec.BytesT :=
  StreamCodec.encodeNat pile.nums.length ++ encodePileNums pile.nums ++
    StreamCodec.encodeNat pile.data.length ++ encodePileData pile.data

def decodePileNums (data0 : Codec.BytesT) (knums : Nat) :
    List Nat × Codec.BytesT :=
  if knums = 0 then
    ([], data0)
  else
    let (num, left0) := StreamCodec.decodeNat data0
    let (nums, left) := decodePileNums left0 (knums-1)
    ([num] ++ nums, left)
termination_by knums
decreasing_by omega

def decodePileData (data0 : Codec.BytesT) (kdata : Nat) : List Codec.BytesT :=
  if kdata = 0 then
    []
  else
    let (datalen, left0) := StreamCodec.decodeNat data0
    let top := if left0.size < datalen then left0.size else datalen
    let datum := left0.take top
    let left := left0.drop top
    let data := decodePileData left (kdata-1)
    [datum] ++ data
termination_by kdata
decreasing_by omega

def decodePile (data0 : Codec.BytesT) : Pile :=
  let (knums, left0) := StreamCodec.decodeNat data0
  let (nums, left1) := decodePileNums left0 knums
  let (kdata, left2) := StreamCodec.decodeNat left1
  { nums := nums, data := decodePileData left2 kdata }

end ProtocolDefinitions
