import Lib4.Pbft3.ParamsQuorum
import Framework.Std.Program.JoinProgram2Sum
import Lib4.Pbft3.EpochMultiviewAPI
import Lib4.Pbft3.EpochProofCodec
import Lib4.Pbft3.EpochVoteImplementation
import Lib4.Pbft3.LogImplementation
import Lib4.Pbft3.CoreImplementation
import Lib4.Pbft3.ReplicatedLogServiceAPI
import Lib4.Pbft3.JoinToExample
import Lib4.Pbft3.EpochMultiviewImplementation
import Lib4.Pbft3.SlotRuns

open Runtime (NodeID Time Event Future)
open ProtocolDefinitions (SeqNum ViewValue ViewProof ValueCertificate)

namespace ReplicatedLogServiceImplementation

@[ext]
structure PrivateParameters where
  leader : NodeID
  cduration : Time
  vduration : Time
  ppspeculate : Nat
  maxBatch : Nat := 0
  deriving DecidableEq, Repr, Inhabited

abbrev ImplParameters := ReplicatedLogServiceAPI.Parameters PrivateParameters

def implParamsOk (params : List (Option ImplParameters)) : Prop :=
  ProofBuilder.Params.Identities ReplicatedLogServiceAPI.Parameters.size
      ReplicatedLogServiceAPI.Parameters.id params ∧
    ProofBuilder.Params.HonestQuorum params ∧
    ProofBuilder.Params.Agree ReplicatedLogServiceAPI.Parameters.priv params

abbrev Parameters3 :=
  (LogAPI.Parameters × CoreAPI.Parameters) × EpochMultiviewAPI.Parameters

abbrev Query3 :=
  JoinToExample.X2 (JoinToExample.X2 LogAPI.Query CoreAPI.Query)
    EpochMultiviewAPI.Query

abbrev Context3 :=
  JoinToExample.X2 (JoinToExample.X2 LogAPI.Context CoreAPI.Context)
    EpochMultiviewAPI.Context

def unsealAll
    (fs : List (RuntimeLibrary.FutureOption ProtocolDefinitions.Value)) :
    Option (List ProtocolDefinitions.Value) :=
  match fs with
  | [] => some []
  | f :: fs =>
    match f () with
    | none => none
    | some v =>
      match unsealAll fs with
      | none => none
      | some vs => some (v :: vs)

def batchUnseal (u : ViewProof → Option ProtocolDefinitions.Value)
    (proof : ViewProof) : Option ProtocolDefinitions.Value :=
  if ClientValueCodec.isBatch proof then
    ((ClientValueCodec.unpackList proof).mapM u).map
        ClientValueCodec.encodeBatch
  else
    u proof

def unseal_ (checkReceivedMessage : ViewProof →
      RuntimeLibrary.FutureOption ProtocolDefinitions.Value) : LogAPI.UnsealQ :=
  fun (proof : ViewProof) =>
    if ClientValueCodec.isBatch proof then
      let fs := (ClientValueCodec.unpackList proof).map checkReceivedMessage
      fun () =>
        match unsealAll fs with
        | some vs => some (some (ClientValueCodec.encodeBatch vs))
        | none => none
    else
      let fok := checkReceivedMessage proof
      fun () =>
        let res := fok ()
        if res.isSome then
          some (some res.get!)
        else
          none

theorem unsealAll_eq (check : ViewProof →
      RuntimeLibrary.FutureOption ProtocolDefinitions.Value)
    (ps : List ViewProof) :
    unsealAll (ps.map check) = ps.mapM (fun q => check q ()) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, unsealAll, List.mapM_cons, ih]
    cases check p () <;> cases ps.mapM (fun q => check q ()) <;> rfl

theorem unseal_eq (check : ViewProof →
      RuntimeLibrary.FutureOption ProtocolDefinitions.Value) (p : ViewProof) :
    unseal_ check p () = (batchUnseal (fun q => check q ()) p).map some := by
  unfold unseal_ batchUnseal
  by_cases hb : ClientValueCodec.isBatch p = true
  · simp only [hb, ↓reduceIte, unsealAll_eq]
    cases (ClientValueCodec.unpackList p).mapM (fun q => check q ()) <;> rfl
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    cases check p () <;> rfl

def slotOf {M : Type} (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M)) (evt : Event) :
    Option SeqNum :=
  match evt with
  | .message msg _ =>
    let u := codec.dec msg
    match u with
    | some (.view (.view v)) => some v.1
    | _ => none
  | _ => none

def clientMessage {M : Type} (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M))
    (evt : Event) : Option ReplicatedLogServiceAPI.SplitMessage :=
  match evt with
  | .message msg _ =>
    let u := codec.dec msg
    match u with
    | some (.view (.client c)) => some c
    | _ => none
  | _ => none

def epochMessage {M : Type} (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M))
    (evt : Event) : Bool :=
  match evt with
  | .message msg _ =>
    let u := codec.dec msg
    match u with
    | some (.client _) => true
    | _ => false
  | _ => false

def keyOf (v : ViewValue) : Option CoreAPI.Key :=
  match v with
  | some x => some (ClientValueCodec.keyOf (ClientValueCodec.decode x))
  | none => none

def keyOfImpl (v : ViewValue) : Option CoreAPI.Key :=
  match v with
  | some x => some (ReplicatedLogServiceAPI.keyOfVal x)
  | none => none

@[csimp] theorem keyOf_eq_impl : @keyOf = @keyOfImpl := by
  funext v; cases v <;> rfl

abbrev Held :=
  Option (ProtocolDefinitions.Value × ViewProof × CoreAPI.Key)

@[inline]
def woken (mc : CoreAPI.Query) (num : SeqNum) : Bool :=
  mc.woken num || mc.recorded num

@[inline]
def budget (mc : CoreAPI.Query) : Nat :=
  mc.pending () + mc.recordedCount () + 1

def marks (props : List LogAPI.Proposal) (addressed : Option SeqNum)
    (reqat : Option (SeqNum × CoreAPI.Key)) :
    List (SeqNum × Option CoreAPI.Key) :=
  if h : props.length = 0 then
    []
  else
    let here :=
      if some (props[0]'(by omega)).1 == addressed then
        []
      else
        [((props[0]'(by omega)).1,
          if reqat.isSome && reqat.get!.1 == (props[0]'(by omega)).1 then some
                                                                           reqat.get!.2
          else none)]
    here ++ marks (props.drop 1) addressed reqat
termination_by props.length
decreasing_by simp; omega

@[inline]
def expected (wf : Runtime.Message → Bool)
    (mc : CoreAPI.Query) (run : Bool)
    (d : ExecutionLedger.Decision) : CoreAPI.ExpectedQ :=
  if run then mc.expectedAfter wf d else mc.expected

def entriesCheck (log : LogAPI.Query) (epoch : Nat) (ckpt window : SeqNum)
    (s : List SummaryCodec.Entry) : Future :=
  fun () => decide (∀ i (h : i < s.length), s[i].epoch ≤ epoch ∧
    (ckpt ≤ s[i].slot ∧ s[i].slot < ckpt + window ∧
      (i + 1 < s.length → s[i].slot < s[i + 1]!.slot)) ∧
    (log.checkCert s[i].slot s[i].epoch s[i].kind s[i].cert ()).isSome = true)

@[inline]
def checkSummary (log : LogAPI.Query) (mc : CoreAPI.Query) :
    EpochMultiviewAPI.CheckPayloadAtQ :=
  fun (epoch : Nat) (pay : Runtime.Message) =>
    let os := SummaryCodec.decode pay
    match os with
    | none => RuntimeLibrary.futureFalse
    | some s =>
      let fck := mc.checkCheckpoint s.ckpt s.ckcert
      let fes := entriesCheck log epoch s.ckpt (mc.window ()) s.entries
      fun () => (fck ()).isSome && fes ()

@[inline]
def summary (log : LogAPI.Query) (mc : CoreAPI.Query) (epoch : Nat) :
    Runtime.Message :=
  SummaryCodec.encode
    { ckpt := mc.wm (), ckcert := mc.wmCert (),
      entries := log.summary (mc.wm ()) (mc.slots ()) epoch }

def ckBytes (num : SeqNum) (cert : Runtime.Message) : Runtime.Message :=
  StreamCodec.encodeNat num ++ cert

def unpackCK (bytes : Runtime.Message) : SeqNum × Runtime.Message :=
  StreamCodec.decodeNat bytes

def payCert (ecert : ViewProof) (num : SeqNum)
    (cert : Runtime.Message) : ViewProof :=
  RuntimeLibrary.packPair ecert (ckBytes num cert)

def checkWithin (checkEpoch : EpochMultiviewAPI.CheckEpochQ)
    (checkCheckpoint : CoreAPI.CheckCheckpointQ) : LogAPI.CheckEpochQ :=
  fun (epoch : Nat) (pf : ViewProof) =>
    let p := RuntimeLibrary.unpackPair pf
    match p with
    | none => RuntimeLibrary.futureFalse
    | some pv =>
      let (num, cert) := unpackCK pv.2
      let f1 := checkEpoch epoch pv.1
      let f2 := checkCheckpoint num cert
      fun () => f1 () && (f2 ()).isSome

def mergeWithin (merge : EpochMultiviewAPI.MergeQ)
    (window : SeqNum) : LogAPI.MergeQ :=
  fun (epoch : Nat) (pf : ViewProof) =>
    let p := RuntimeLibrary.unpackPair pf
    match p with
    | none => none
    | some pv =>
      let (num, _cert) := unpackCK pv.2
      let om := merge epoch pv.1
      match om with
      | none => none
      | some md => some { md with limit := num + window }

def checkWithinImpl (checkEpoch : EpochMultiviewAPI.CheckEpochQ)
    (checkCheckpoint : CoreAPI.CheckCheckpointQ) : LogAPI.CheckEpochQ :=
  fun (epoch : Nat) (pf : ViewProof) =>
    let r := StreamCodec.decodeNatAt pf 0
    if r.1 ≤ pf.size - r.2 then
      let e := r.2 + r.1
      let q := StreamCodec.decodeNatAt pf e
      let f1 := checkEpoch epoch (pf.extract r.2 e)
      let f2 := checkCheckpoint q.1 (pf.extract q.2 pf.size)
      fun () => f1 () && (f2 ()).isSome
    else
      RuntimeLibrary.futureFalse

@[csimp] theorem checkWithin_eq_impl : @checkWithin = @checkWithinImpl := by
  funext checkEpoch checkCheckpoint epoch pf
  simp only [checkWithin, checkWithinImpl, RuntimeLibrary.unpackPair_eq_impl,
    RuntimeLibrary.unpackPairImpl, unpackCK]
  by_cases hc : (StreamCodec.decodeNatAt pf 0).1 ≤
      pf.size - (StreamCodec.decodeNatAt pf 0).2
  · simp only [hc, ↓reduceIte, ByteArray.extract_size,
      StreamCodec.decodeNatAt_spec]
  · simp only [hc, ↓reduceIte]

def mergeWithinImpl (merge : EpochMultiviewAPI.MergeQ)
    (window : SeqNum) : LogAPI.MergeQ :=
  fun (epoch : Nat) (pf : ViewProof) =>
    let r := StreamCodec.decodeNatAt pf 0
    if r.1 ≤ pf.size - r.2 then
      let e := r.2 + r.1
      let num := (StreamCodec.decodeNatAt pf e).1
      match merge epoch (pf.extract r.2 e) with
      | none => none
      | some md => some { md with limit := num + window }
    else
      none

@[csimp] theorem mergeWithin_eq_impl : @mergeWithin = @mergeWithinImpl := by
  funext merge window epoch pf
  simp only [mergeWithin, mergeWithinImpl, RuntimeLibrary.unpackPair_eq_impl,
    RuntimeLibrary.unpackPairImpl, unpackCK]
  by_cases hc : (StreamCodec.decodeNatAt pf 0).1 ≤
      pf.size - (StreamCodec.decodeNatAt pf 0).2
  · simp only [hc, ↓reduceIte, ByteArray.extract_size,
      StreamCodec.decodeNatAt_spec]
  · simp only [hc, ↓reduceIte]

def learnedCert {M : Type} (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M))
    (evt : Event) (checkEpoch : EpochMultiviewAPI.CheckEpochQ) :
      Option (Nat × ViewProof) :=
  let om := clientMessage codec evt
  match om with
  | some (.second (.epochCert epoch cert)) =>
    if checkEpoch epoch cert () then
      some (epoch, cert)
    else
      none
  | _ => none

@[inline]
def adopting {M : Type} (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M)) (evt : Event)
    (mc : CoreAPI.Query) (ep : EpochMultiviewAPI.Query)
    (checkPayload : EpochMultiviewAPI.CheckPayloadAtQ)
    (checkEpoch : EpochMultiviewAPI.CheckEpochQ) : Option (Nat × ViewProof) :=
  let c0 := ep.nowCertificate checkPayload
  let c := if c0.isSome then c0 else learnedCert codec evt checkEpoch
  if c.isSome && c.get!.1 > mc.epoch () then c else none

def fetched {M : Type} (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M)) (evt : Event)
    (log : LogAPI.Query) : Option (SeqNum × Nat × ValueCertificate ×
      ViewValue) :=
  let om := clientMessage codec evt
  match om with
  | some (.first (.decision num depoch dcert)) =>
    let ocert := ProtocolDefinitions.decodeValueCertificate dcert
    match ocert with
    | some cert =>
      let v := log.checkCert num depoch 1 cert ()
      match v with
      | some vv => some (num, depoch, cert, vv)
      | none => none
    | none => none
  | _ => none

def fetchedDecision {M : Type} (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M))
    (evt : Event) (log : LogAPI.Query) : ExecutionLedger.Decision :=
  let f := fetched codec evt log
  match f with
  | some fv => some (fv.1, fv.2.2.2)
  | none => none

def fetchedCert {M : Type} (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M))
    (evt : Event) (log : LogAPI.Query) : Option (SeqNum × Nat ×
        ValueCertificate) :=
  let f := fetched codec evt log
  match f with
  | some fv => some (fv.1, fv.2.1, fv.2.2.1)
  | none => none

@[inline]
def stepDecision {M : Type} (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M))
    (evt : Event) (qy : Query3) (check : ReplicatedLogServiceAPI.CheckQ) :
    ExecutionLedger.Decision :=
  let log := qy.first.first
  let mc := qy.first.second
  let ep := qy.second
  let unseal_ :=
    ReplicatedLogServiceImplementation.unseal_ check
  let checkEpoch := ep.checkEpoch (checkSummary log mc)
  let checkWithin := ReplicatedLogServiceImplementation.checkWithin checkEpoch
    mc.checkCheckpoint
  let mergeWithin :=
    ReplicatedLogServiceImplementation.mergeWithin ep.merge (mc.window ())
  let d0 := log.nowCommit unseal_ checkWithin mergeWithin
  if d0.isSome then d0 else fetchedDecision codec evt log

@[inline]
def stepDecisionS {M : Type} (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M))
    (evt : Event) (qy : Query3) (unseal_ : LogAPI.UnsealQ)
    (checkWithin : LogAPI.CheckEpochQ) (mergeWithin : LogAPI.MergeQ) :
    ExecutionLedger.Decision :=
  let log := qy.first.first
  let d0 := log.nowCommit unseal_ checkWithin mergeWithin
  if d0.isSome then d0 else fetchedDecision codec evt log

def reproposals (log : LogAPI.Query) (merged : SummaryCodec.Merged)
    (num : SeqNum) (limit : SeqNum) (woken : SeqNum → Bool) (epoch : Nat)
    (cert : ViewProof) : List LogAPI.Proposal :=
  if _h : num ≥ merged.hi ∨ num ≥ limit then
    []
  else
    let here :=
      if hm : num ∈ merged.m ∧ woken num = false then
        let e := merged.m.get num hm.1
        let v := log.checkCert num e.epoch e.kind e.cert ()
        match v with
        | some vv =>
          [(num, vv, EpochProofCodec.encode
              { epoch := epoch, cert := cert, request := none })]
        | none => []
      else
        []
    here ++ reproposals log merged (num + 1) limit woken epoch cert
termination_by merged.hi - num
decreasing_by unfold SeqNum at *; omega

def reproposalsL (log : LogAPI.Query) (merged : SummaryCodec.Merged)
    (num : SeqNum) (limit : SeqNum) (woken : SeqNum → Bool) (epoch : Nat)
    (cert : Unit → ViewProof) : List LogAPI.Proposal :=
  if num ≥ merged.hi ∨ num ≥ limit then
    []
  else
    reproposals log merged num limit woken epoch (cert ())

local macro "nomega" : tactic => `(tactic| ((try unfold SeqNum at *) <;> omega))

theorem reproposalsL_eq (log : LogAPI.Query) (merged : SummaryCodec.Merged)
    (num : SeqNum) (limit : SeqNum) (woken : SeqNum → Bool) (epoch : Nat)
    (cert : Unit → ViewProof) :
    reproposalsL log merged num limit woken epoch cert =
      reproposals log merged num limit woken epoch (cert ()) := by
  unfold reproposalsL
  split
  · next h => rw [reproposals, dite_eq_left h]
  · rfl

theorem reproposals_jump (log : LogAPI.Query) (merged : SummaryCodec.Merged)
    (limit : SeqNum) (woken : SeqNum → Bool) (epoch : Nat) (cert : ViewProof)
    (b : SeqNum) :
    ∀ (k num : Nat), b - num = k → num ≤ b →
      (∀ t, num ≤ t → t < b → woken t = true) →
      reproposals log merged num limit woken epoch cert =
        reproposals log merged b limit woken epoch cert := by
  intro k
  induction k with
  | zero => intro num hk hle _; have : num = b := by nomega
            rw [this]
  | succ k ih =>
    intro num hk hle hw
    rw [reproposals]
    split
    · next h =>
      rw [reproposals, dite_eq_left (by nomega)]
    · next h =>
      have hn : ¬ (num ∈ merged.m ∧ woken num = false) := by
        rw [hw num (le_refl _) (by nomega)]; simp
      simp only [hn, ↓reduceDIte, List.nil_append]
      exact ih (num + 1) (by nomega) (by nomega) (fun t h1 h2 => hw t (by nomega) h2)

def reproposalAt (log : LogAPI.Query) (merged : SummaryCodec.Merged)
    (num : SeqNum) (woken : SeqNum → Bool) (epoch : Nat) (cert : ViewProof) :
    List LogAPI.Proposal :=
  if hm : num ∈ merged.m ∧ woken num = false then
    let e := merged.m.get num hm.1
    let v := log.checkCert num e.epoch e.kind e.cert ()
    match v with
    | some vv =>
      [(num, vv, EpochProofCodec.encode
          { epoch := epoch, cert := cert, request := none })]
    | none => []
  else
    []

theorem reproposals_step (log : LogAPI.Query) (merged : SummaryCodec.Merged)
    (num : SeqNum) (limit : SeqNum) (woken : SeqNum → Bool) (epoch : Nat)
    (cert : ViewProof) (h : ¬ (num ≥ merged.hi ∨ num ≥ limit)) :
    reproposals log merged num limit woken epoch cert =
      reproposalAt log merged num woken epoch cert ++
        reproposals log merged (num + 1) limit woken epoch cert := by
  rw [reproposals, dite_eq_right h]; rfl

def reproposalsRuns (log : LogAPI.Query) (merged : SummaryCodec.Merged)
    (runs : List SlotRuns.Run) (num : SeqNum) (limit : SeqNum)
    (woken : SeqNum → Bool) (epoch : Nat) (cert : ViewProof) :
    List LogAPI.Proposal :=
  if _h : num ≥ merged.hi ∨ num ≥ limit then
    []
  else
    match SlotRuns.endAt runs num with
    | some b =>
      if _hb : num < b then reproposalsRuns log merged runs b limit woken epoch cert
      else
        reproposalAt log merged num woken epoch cert ++
          reproposalsRuns log merged runs (num + 1) limit woken epoch cert
    | none =>
      reproposalAt log merged num woken epoch cert ++
        reproposalsRuns log merged runs (num + 1) limit woken epoch cert
termination_by merged.hi - num
decreasing_by all_goals nomega

theorem reproposalsRuns_eq (log : LogAPI.Query) (merged : SummaryCodec.Merged)
    (runs : List SlotRuns.Run) (limit : SeqNum) (woken : SeqNum → Bool)
    (epoch : Nat) (cert : ViewProof)
    (hr : SlotRuns.Covered (fun s => woken s = true) runs) :
    ∀ k num, merged.hi - num = k →
      reproposalsRuns log merged runs num limit woken epoch cert =
        reproposals log merged num limit woken epoch cert := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro num hk
    rw [reproposalsRuns]
    by_cases h : num ≥ merged.hi ∨ num ≥ limit
    · rw [dite_eq_left h, reproposals, dite_eq_left h]
    · rw [dite_eq_right h]
      have hstep : reproposalAt log merged num woken epoch cert ++
          reproposalsRuns log merged runs (num + 1) limit woken epoch cert =
          reproposals log merged num limit woken epoch cert := by
        rw [reproposals_step log merged num limit woken epoch cert h,
          ih (merged.hi - (num + 1)) (by nomega) (num + 1) rfl]
      split
      · next b hb =>
        obtain ⟨hlt, hw⟩ := SlotRuns.endAt_spec hr hb
        rw [dite_eq_left hlt,
          reproposals_jump log merged limit woken epoch cert b (b - num) num rfl
            (by nomega) hw]
        by_cases hhi : b ≤ merged.hi
        · exact ih (merged.hi - b) (by nomega) b rfl
        · rw [reproposalsRuns, dite_eq_left (Or.inl (by nomega)), reproposals,
            dite_eq_left (Or.inl (by nomega))]
      · exact hstep

def skipRuns (runs : List SlotRuns.Run) (num : SeqNum) : SeqNum :=
  match SlotRuns.endAt runs num with
  | some b => if num < b then b else num
  | none => num

theorem skipRuns_spec {p : Nat → Prop} {runs : List SlotRuns.Run}
    (hr : SlotRuns.Covered p runs) (num : SeqNum) :
    num ≤ skipRuns runs num ∧ ∀ t, num ≤ t → t < skipRuns runs num → p t := by
  unfold skipRuns
  split
  · next b hb =>
    obtain ⟨hlt, hw⟩ := SlotRuns.endAt_spec hr hb
    rw [ite_eq_left hlt]; exact ⟨Nat.le_of_lt hlt, hw⟩
  · exact ⟨Nat.le_refl _, fun t h1 h2 => absurd h2 (by nomega)⟩

def reproposalsLRuns (log : LogAPI.Query) (merged : SummaryCodec.Merged)
    (runs : List SlotRuns.Run) (num : SeqNum) (limit : SeqNum)
    (woken : SeqNum → Bool) (epoch : Nat) (cert : Unit → ViewProof) :
    List LogAPI.Proposal :=
  let num' := skipRuns runs num
  if num' ≥ merged.hi ∨ num' ≥ limit then
    []
  else
    reproposalsRuns log merged runs num' limit woken epoch (cert ())

theorem reproposalsLRuns_eq (log : LogAPI.Query) (merged : SummaryCodec.Merged)
    (runs : List SlotRuns.Run) (num : SeqNum) (limit : SeqNum)
    (woken : SeqNum → Bool) (epoch : Nat) (cert : Unit → ViewProof)
    (hr : SlotRuns.Covered (fun s => woken s = true) runs) :
    reproposalsLRuns log merged runs num limit woken epoch cert =
      reproposals log merged num limit woken epoch (cert ()) := by
  obtain ⟨hle, hw⟩ := skipRuns_spec hr num
  have hj := reproposals_jump log merged limit woken epoch (cert ())
    (skipRuns runs num) _ num rfl hle hw
  unfold reproposalsLRuns
  dsimp only
  split
  · next h => rw [hj, reproposals, dite_eq_left h]
  · rw [reproposalsRuns_eq log merged runs limit woken epoch (cert ()) hr _ _ rfl,
      hj]

@[simp] theorem reproposalsLRuns_mc (log : LogAPI.Query)
    (merged : SummaryCodec.Merged) (mc : CoreAPI.Query) (num : SeqNum)
    (limit : SeqNum) (epoch : Nat) (cert : Unit → ViewProof) :
    reproposalsLRuns log merged (mc.runs ()) num limit
        (ReplicatedLogServiceImplementation.woken mc) epoch cert =
      reproposals log merged num limit
        (ReplicatedLogServiceImplementation.woken mc) epoch (cert ()) :=
  reproposalsLRuns_eq log merged _ num limit _ epoch cert
    (SlotRuns.covered_mono (fun s hs => by
      simp [ReplicatedLogServiceImplementation.woken, hs]) mc.runs_ok)

@[inline]
def wokenOrMerged (mc : CoreAPI.Query)
    (om : Option SummaryCodec.Merged) (num : SeqNum) : Bool :=
  mc.woken num || mc.recorded num || (om.isSome && decide (num ∈ om.get!.m))

@[inline]
def undecidedAt (mc : CoreAPI.Query) (om : Option SummaryCodec.Merged)
    (num : SeqNum) : Bool :=
  mc.woken num && !mc.recorded num && !(om.isSome && decide (num ∈ om.get!.m))

def countIn (p : SeqNum → Bool) (lo : SeqNum) : Nat → Nat
  | 0 => 0
  | n + 1 => countIn p lo n + (if p (lo + n) then 1 else 0)

def atLeastIn (p : SeqNum → Bool) (lo : SeqNum) : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | d + 1, n + 1 =>
    if p (lo + n) then atLeastIn p lo d n else atLeastIn p lo (d + 1) n

theorem atLeastIn_eq (p : SeqNum → Bool) (lo : SeqNum) :
    ∀ d n, atLeastIn p lo d n = decide (d ≤ countIn p lo n) := by
  intro d n
  induction n generalizing d with
  | zero => cases d <;> simp [atLeastIn, countIn]
  | succ n ih =>
    cases d with
    | zero => simp [atLeastIn]
    | succ d =>
      simp only [atLeastIn, countIn]
      split <;> simp [ih]

def depthBlocked (mc : CoreAPI.Query) (om : Option SummaryCodec.Merged)
    (base fslot : SeqNum) : Bool :=
  decide (mc.ppspeculate () ≤ countIn (undecidedAt mc om) base (fslot - base))

def depthBlockedImpl (mc : CoreAPI.Query)
    (om : Option SummaryCodec.Merged) (base fslot : SeqNum) : Bool :=
  atLeastIn (undecidedAt mc om) base (mc.ppspeculate ()) (fslot - base)

@[csimp] theorem depthBlocked_eq_impl : @depthBlocked = @depthBlockedImpl := by
  funext mc om base fslot
  rw [depthBlocked, depthBlockedImpl, atLeastIn_eq]

def offer (mc : CoreAPI.Query) (ctx : ReplicatedLogServiceAPI.Context) :
    Option CoreAPI.Candidate :=
  match ctx.incoming () with
  | some c => some c
  | none =>
    match mc.relayed () with
    | some p => ctx.readRequest p
    | none => none

def heldCopy (mc : CoreAPI.Query) (ctx : ReplicatedLogServiceAPI.Context) :
    Bool :=
  match offer mc ctx with
  | some c => mc.holds c.key
  | none => false

def selfFetch {M : Type} (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M))
    (mc : CoreAPI.Query) (evt : Event) : Bool :=
  match clientMessage codec evt with
  | some (.first (.fetch asker _)) => asker == mc.self ()
  | _ => false

@[inline]
def underCap (mc : CoreAPI.Query) (om : Option SummaryCodec.Merged)
    (base fslot : SeqNum) (copy : Bool) : Bool :=
  !depthBlocked mc om base fslot || copy

@[inline]
def budgetWithin (mc : CoreAPI.Query) (om : Option SummaryCodec.Merged) :
    Nat :=
  budget mc + (if om.isSome then om.get!.m.size else 0)

theorem freshFromHelper_skip (w : Nat → Bool) (b : Nat) :
    ∀ (k num budget : Nat), b - num = k → num < b →
      (∀ t, num ≤ t → t < b → w t = true) →
      LogImplementation.freshFromHelper w num budget =
        if b - num ≥ budget then num + budget
        else LogImplementation.freshFromHelper w b (budget - (b - num)) := by
  intro k
  induction k with
  | zero => intro num budget hk hlt; nomega
  | succ k ih =>
    intro num budget hk hlt hw
    rcases budget with _ | B
    · rw [LogImplementation.freshFromHelper]; simp
    · rw [LogImplementation.freshFromHelper]
      simp only [Nat.add_one_ne_zero, ↓reduceDIte, hw num (le_refl _) hlt,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
      by_cases he : num + 1 = b
      · subst he
        rcases B with _ | B
        · rw [LogImplementation.freshFromHelper]; simp
        · simp
      · rw [ih (num + 1) B (by nomega) (by nomega)
            (fun t h1 h2 => hw t (by nomega) h2)]
        by_cases hc : b - (num + 1) ≥ B
        · rw [ite_eq_left hc,
            ite_eq_left (show b - num ≥ B + 1 by nomega)]; nomega
        · rw [ite_eq_right hc,
            ite_eq_right (show ¬ (b - num ≥ B + 1) by nomega)]
          congr 1; nomega

def freshFromRuns (w : Nat → Bool) (runs : List SlotRuns.Run)
    (num : Nat) (budget : Nat) : Nat :=
  if _h : budget = 0 then num
  else
    match SlotRuns.endAt runs num with
    | some b =>
      if _hb : num < b then
        if b - num ≥ budget then num + budget
        else freshFromRuns w runs b (budget - (b - num))
      else if !w num then num else freshFromRuns w runs (num + 1) (budget - 1)
    | none => if !w num then num else freshFromRuns w runs (num + 1) (budget - 1)
termination_by budget
decreasing_by all_goals nomega

theorem freshFromRuns_eq (w : Nat → Bool) (runs : List SlotRuns.Run)
    (hr : SlotRuns.Covered (fun s => w s = true) runs) :
    ∀ budget num, freshFromRuns w runs num budget =
      LogImplementation.freshFromHelper w num budget := by
  intro budget
  induction budget using Nat.strong_induction_on with
  | _ budget ih =>
    intro num
    rw [freshFromRuns]
    by_cases h0 : budget = 0
    · subst h0; rw [LogImplementation.freshFromHelper]; simp
    · simp only [h0, ↓reduceDIte]
      have hstep : (if !w num then num else freshFromRuns w runs (num + 1) (budget - 1)) =
          LogImplementation.freshFromHelper w num budget := by
        rw [ih (budget - 1) (by nomega)]
        conv_rhs => rw [LogImplementation.freshFromHelper]
        simp only [h0, ↓reduceDIte]
      split
      · next b hb =>
        obtain ⟨hlt, hw⟩ := SlotRuns.endAt_spec hr hb
        rw [dite_eq_left hlt, freshFromHelper_skip w b (b - num) num budget rfl hlt hw]
        split
        · rfl
        · exact ih _ (by nomega) b
      · exact hstep

@[simp] theorem freshFromRuns_mc (mc : CoreAPI.Query)
    (om : Option SummaryCodec.Merged) (start : SeqNum) (budget : Nat) :
    freshFromRuns (wokenOrMerged mc om) (mc.runs ()) start budget =
      LogImplementation.freshFrom (wokenOrMerged mc om) start budget :=
  freshFromRuns_eq _ _ (SlotRuns.covered_mono (fun s hs => by
    simp [wokenOrMerged, hs]) mc.runs_ok) budget start

def max_ (a : SeqNum) (b : SeqNum) : SeqNum :=
  if a > b then a else b

def packedCK (pf : ViewProof) : Option (SeqNum × Runtime.Message) :=
  let op := EpochProofCodec.decode pf
  match op with
  | none => none
  | some ep =>
    let p := RuntimeLibrary.unpackPair ep.cert
    match p with
    | none => none
    | some pv => some (unpackCK pv.2)

def packedCKAt (pf : ViewProof) : Option (SeqNum × Nat × Nat) :=
  if h : pf.size < 1 then
    none
  else if pf[0] != 3 then
    none
  else
    let r2 := StreamCodec.decodeNatAt pf (StreamCodec.decodeNatAt pf 1).2
    let z := r2.2 + r2.1
    if hz : z < pf.size then
      if pf[z] = 0 ∨ pf[z] = 1 then
        let p := StreamCodec.decodeNatIn pf r2.2 z
        if p.1 ≤ z - p.2 then
          let q := StreamCodec.decodeNatIn pf (p.2 + p.1) z
          some (q.1, q.2, z)
        else
          none
      else
        none
    else
      none

theorem packedCK_eq_at (pf : ViewProof) : packedCK pf =
      (packedCKAt pf).map (fun r => (r.1, pf.extract r.2.1 r.2.2)) := by
  unfold packedCK packedCKAt
  rw [EpochProofCodec.decode_eq_impl]
  unfold EpochProofCodec.decodeImpl
  by_cases h0 : pf.size < 1
  · simp [h0]
  · simp only [h0, ↓reduceDIte]
    by_cases ht : pf[0] = 3
    · simp only [ht, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      generalize StreamCodec.decodeNatAt pf 1 = r1
      generalize StreamCodec.decodeNatAt pf r1.2 = r2
      obtain ⟨clen, j⟩ := r2
      simp only
      by_cases hz : j + clen < pf.size
      · simp only [hz, ↓reduceDIte]
        have hunp : RuntimeLibrary.unpackPair (pf.extract j (j + clen)) =
            (if (StreamCodec.decodeNatIn pf j (j + clen)).1 ≤
                j + clen - (StreamCodec.decodeNatIn pf j (j + clen)).2 then
              some (pf.extract (StreamCodec.decodeNatIn pf j (j + clen)).2
                  ((StreamCodec.decodeNatIn pf j (j + clen)).2 +
                    (StreamCodec.decodeNatIn pf j (j + clen)).1),
                pf.extract ((StreamCodec.decodeNatIn pf j (j + clen)).2 +
                  (StreamCodec.decodeNatIn pf j (j + clen)).1) (j + clen))
            else none) := by
          unfold RuntimeLibrary.unpackPair
          rw [StreamCodec.decodeNatIn_spec pf j (j + clen) (by omega)]
          have hle := StreamCodec.decodeNatIn_le pf j (j + clen) (by omega)
          generalize StreamCodec.decodeNatIn pf j (j + clen) = p at hle ⊢
          obtain ⟨size, a⟩ := p
          simp only [ByteArray.size_extract, show min (j + clen) pf.size =
            j + clen by omega]
          by_cases hs : size ≤ j + clen - a
          · simp only [hs, ↓reduceIte, ByteArray.drop_extract,
              Option.some.injEq, Prod.mk.injEq, and_true]
            exact ByteArray.ext_toList (by simp [ByteArray.take]; omega)
          · simp [hs]
        have hck : ∀ x : Nat, unpackCK (pf.extract x (j + clen)) =
              ((StreamCodec.decodeNatIn pf x (j + clen)).1,
                pf.extract (StreamCodec.decodeNatIn pf x (j + clen)).2
                  (j + clen)) := by
          intro x
          exact StreamCodec.decodeNatIn_spec pf x (j + clen) (by omega)
        by_cases b0 : pf[j + clen] = 0
        · simp only [b0, ↓reduceIte, true_or, hunp]
          by_cases hs : (StreamCodec.decodeNatIn pf j (j + clen)).1 ≤
              j + clen - (StreamCodec.decodeNatIn pf j (j + clen)).2 <;>
            simp [hs, hck]
        · by_cases b1 : pf[j + clen] = 1
          · simp only [b1, ↓reduceIte, or_true]
            by_cases hs : (StreamCodec.decodeNatIn pf j (j + clen)).1 ≤
                j + clen - (StreamCodec.decodeNatIn pf j (j + clen)).2 <;>
              simp [hs, hck, hunp]
          · simp [b0, b1]
      · simp [hz]
    · simp [ht]

def higherStable (a : Option (SeqNum × Runtime.Message × Runtime.Message))
    (b : Option (SeqNum × Runtime.Message × Runtime.Message)) :
    Option (SeqNum × Runtime.Message × Runtime.Message) :=
  if a.isSome && (b.isNone || decide (a.get!.1 ≥ b.get!.1)) then a else b

def stableOf {M : Type} (_codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M))
    (evt : Event) (mc : CoreAPI.Query)
    (om : Option SummaryCodec.Merged) (adopting : Bool) (ent : Option
        (SeqNum × Nat × ViewProof)) :
    Option (SeqNum × Runtime.Message × Runtime.Message) :=
  let stab1 := match evt with | .timeout _ => none | _ => mc.nowStable () ()
  let stab2 :=
    if adopting && om.isSome && decide (om.get!.low > mc.low ()) then
      let s := mc.checkCheckpoint om.get!.low om.get!.lowcert ()
      if s.isSome && decide (s.get!.size > 0) then some (om.get!.low, om.get!.lowcert, s.get!) else none
    else
      none
  let pk := if ent.isSome then packedCK ent.get!.2.2 else none
  let stab3 :=
    if pk.isSome && decide (pk.get!.1 > mc.low ()) then
      let s := mc.checkCheckpoint pk.get!.1 pk.get!.2 ()
      if s.isSome && decide (s.get!.size > 0) then some (pk.get!.1, pk.get!.2, s.get!) else none
    else
      none
  higherStable (higherStable stab1 stab2) stab3

@[inline]
def stableOfImpl {M : Type} (_codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M))
    (evt : Event) (mc : CoreAPI.Query)
    (om : Option SummaryCodec.Merged) (adopting : Bool) (ent : Option
        (SeqNum × Nat × ViewProof)) :
    Option (SeqNum × Runtime.Message × Runtime.Message) :=
  let stab1 := match evt with | .timeout _ => none | _ => mc.nowStable () ()
  let stab2 :=
    if adopting && om.isSome && decide (om.get!.low > mc.low ()) then
      let s := mc.checkCheckpoint om.get!.low om.get!.lowcert ()
      if s.isSome && decide (s.get!.size > 0) then some (om.get!.low, om.get!.lowcert, s.get!) else none
    else
      none
  let stab3 :=
    match ent with
    | none => none
    | some e =>
      match packedCKAt e.2.2 with
      | none => none
      | some (num, a, z) =>
        if num > mc.low () then
          let cert := e.2.2.extract a z
          let s := mc.checkCheckpoint num cert ()
          if s.isSome && decide (s.get!.size > 0) then some (num, cert, s.get!) else none
        else
          none
  higherStable (higherStable stab1 stab2) stab3

@[csimp] theorem stableOf_eq_impl : @stableOf = @stableOfImpl := by
  funext M codec evt mc om adopting ent
  unfold stableOf stableOfImpl
  cases evt <;>
  rcases ent with _ | ⟨n, e, pf⟩
  all_goals first
    | (simp; done)
    | (simp only [Option.isSome_some, ite_true, Option.get!_some, packedCK_eq_at]
       rcases packedCKAt pf with _ | ⟨num, a, z⟩
       · simp
       · by_cases h : num > mc.low ()
         · simp [h] <;> rfl
         · simp [h])

def higherCert (a : Option (SeqNum × Runtime.Message))
    (b : Option (SeqNum × Runtime.Message)) : Option (SeqNum × Runtime.Message) :=
  if a.isSome && (b.isNone || decide (a.get!.1 ≥ b.get!.1)) then a else b

def certifiedOf (mc : CoreAPI.Query) (om : Option SummaryCodec.Merged)
    (ent : Option (SeqNum × Nat × ViewProof))
    (stable : Option (SeqNum × Runtime.Message × Runtime.Message)) :
    Option (SeqNum × Runtime.Message) :=
  let c1 := stable.map (fun s => (s.1, s.2.1))
  let c2 := if om.isSome && decide (om.get!.low > mc.wm ()) then
      some (om.get!.low, om.get!.lowcert) else none
  let pk := if ent.isSome then packedCK ent.get!.2.2 else none
  let c3 := if pk.isSome && decide (pk.get!.1 > mc.wm ()) then pk else none
  higherCert (higherCert c1 c2) c3

@[inline]
def certifiedOfImpl (mc : CoreAPI.Query) (om : Option SummaryCodec.Merged)
    (ent : Option (SeqNum × Nat × ViewProof))
    (stable : Option (SeqNum × Runtime.Message × Runtime.Message)) :
    Option (SeqNum × Runtime.Message) :=
  let c1 := stable.map (fun s => (s.1, s.2.1))
  let c2 := if om.isSome && decide (om.get!.low > mc.wm ()) then
      some (om.get!.low, om.get!.lowcert) else none
  let c3 :=
    match ent with
    | none => none
    | some e =>
      match packedCKAt e.2.2 with
      | none => none
      | some (num, a, z) =>
        if num > mc.wm () then some (num, e.2.2.extract a z) else none
  higherCert (higherCert c1 c2) c3

@[csimp] theorem certifiedOf_eq_impl : @certifiedOf = @certifiedOfImpl := by
  funext mc om ent stable
  unfold certifiedOf certifiedOfImpl
  rcases ent with _ | ⟨n, e, pf⟩
  · simp
  · simp only [Option.isSome_some, ite_true, Option.get!_some, packedCK_eq_at]
    rcases packedCKAt pf with _ | ⟨num, a, z⟩
    · simp
    · by_cases h : num > mc.wm ()
      · simp [h]
      · simp [h]

def stableCertOf {M : Type} (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M))
    (evt : Event) (mc : CoreAPI.Query)
    (om : Option SummaryCodec.Merged) (adopting : Bool) (ent : Option
        (SeqNum × Nat × ViewProof)) :
    Option (SeqNum × Runtime.Message × Runtime.Message) × Option (SeqNum × Runtime.Message) :=
  let stable := stableOf codec evt mc om adopting ent
  (stable, certifiedOf mc om ent stable)

@[inline]
def stableCertOfImpl {M : Type} (_codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M))
    (evt : Event) (mc : CoreAPI.Query)
    (om : Option SummaryCodec.Merged) (adopting : Bool) (ent : Option
        (SeqNum × Nat × ViewProof)) :
    Option (SeqNum × Runtime.Message × Runtime.Message) × Option (SeqNum × Runtime.Message) :=
  let stab1 := match evt with | .timeout _ => none | _ => mc.nowStable () ()
  let stab2 :=
    if adopting && om.isSome && decide (om.get!.low > mc.low ()) then
      let s := mc.checkCheckpoint om.get!.low om.get!.lowcert ()
      if s.isSome && decide (s.get!.size > 0) then some (om.get!.low, om.get!.lowcert, s.get!) else none
    else
      none
  let c2 := if om.isSome && decide (om.get!.low > mc.wm ()) then
      some (om.get!.low, om.get!.lowcert) else none
  match ent with
  | none =>
    let stable := higherStable (higherStable stab1 stab2) none
    (stable, higherCert (higherCert (stable.map (fun s => (s.1, s.2.1))) c2) none)
  | some e =>
    match packedCKAt e.2.2 with
    | none =>
      let stable := higherStable (higherStable stab1 stab2) none
      (stable, higherCert (higherCert (stable.map (fun s => (s.1, s.2.1))) c2) none)
    | some (num, a, z) =>
      let lowUp := num > mc.low ()
      let wmUp := num > mc.wm ()
      let cert := if lowUp || wmUp then e.2.2.extract a z else ByteArray.empty
      let stab3 :=
        if lowUp then
          let s := mc.checkCheckpoint num cert ()
          if s.isSome && decide (s.get!.size > 0) then some (num, cert, s.get!) else none
        else
          none
      let stable := higherStable (higherStable stab1 stab2) stab3
      let c3 := if wmUp then some (num, cert) else none
      (stable, higherCert (higherCert (stable.map (fun s => (s.1, s.2.1))) c2) c3)

@[csimp] theorem stableCertOf_eq_impl : @stableCertOf = @stableCertOfImpl := by
  funext M codec evt mc om adopting ent
  unfold stableCertOf stableOf certifiedOf stableCertOfImpl
  rcases ent with _ | ⟨n, e, pf⟩
  · simp
  · simp only [Option.isSome_some, ite_true, Option.get!_some, packedCK_eq_at]
    rcases packedCKAt pf with _ | ⟨num, a, z⟩
    · simp
    · by_cases h1 : num > mc.low () <;> by_cases h2 : num > mc.wm () <;> simp [h1, h2]

def stableOfP (evt : Event)
    (now : RuntimeLibrary.FutureOption
      (SeqNum × Runtime.Message × Runtime.Message))
    (low : SeqNum) (ck : CoreAPI.CheckCheckpointQ)
    (om : Option SummaryCodec.Merged) (adopting : Bool) (ent : Option
        (SeqNum × Nat × ViewProof)) :
    Option (SeqNum × Runtime.Message × Runtime.Message) :=
  let stab1 := match evt with | .timeout _ => none | _ => now ()
  let stab2 :=
    if adopting && om.isSome && decide (om.get!.low > low) then
      let s := ck om.get!.low om.get!.lowcert ()
      if s.isSome && decide (s.get!.size > 0) then some (om.get!.low, om.get!.lowcert, s.get!) else none
    else
      none
  let pk := if ent.isSome then packedCK ent.get!.2.2 else none
  let stab3 :=
    if pk.isSome && decide (pk.get!.1 > low) then
      let s := ck pk.get!.1 pk.get!.2 ()
      if s.isSome && decide (s.get!.size > 0) then some (pk.get!.1, pk.get!.2, s.get!) else none
    else
      none
  higherStable (higherStable stab1 stab2) stab3

theorem stableOf_eq_P {M : Type} (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M))
    (evt : Event) (mc : CoreAPI.Query) (om : Option SummaryCodec.Merged)
    (adopting : Bool) (ent : Option (SeqNum × Nat × ViewProof)) :
    stableOf codec evt mc om adopting ent =
      stableOfP evt (mc.nowStable ()) (mc.low ()) mc.checkCheckpoint om adopting
        ent := rfl

structure StableParts where
  now : RuntimeLibrary.FutureOption (SeqNum × Runtime.Message × Runtime.Message)
  low : SeqNum
  ck : CoreAPI.CheckCheckpointQ
  adopting : Unit → Option (Nat × ViewProof)
  merge : EpochMultiviewAPI.MergeQ
  ent : Unit → Option (SeqNum × Nat × ViewProof)

def stableCore (evt : Event) (p : StableParts) :
    Option (SeqNum × Runtime.Message × Runtime.Message) :=
  let a := p.adopting ()
  let om := if a.isSome then p.merge a.get!.1 a.get!.2 else none
  stableOfP evt p.now p.low p.ck om a.isSome (p.ent ())

def stepParts {M : Type} (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M)) (evt : Event)
    (qy : Query3) (chk : ReplicatedLogServiceAPI.CheckQ) : StableParts :=
  let log := qy.first.first
  let mc := qy.first.second
  let ep := qy.second
  let checkPayload := checkSummary log mc
  let checkEpoch := ep.checkEpoch checkPayload
  { now := mc.nowStable (),
    low := mc.low (),
    ck := mc.checkCheckpoint,
    adopting := fun _ =>
      ReplicatedLogServiceImplementation.adopting codec evt mc ep checkPayload
        checkEpoch,
    merge := ep.merge,
    ent := fun _ =>
      log.nowEntered (ReplicatedLogServiceImplementation.unseal_ chk)
        (ReplicatedLogServiceImplementation.checkWithin checkEpoch
          mc.checkCheckpoint)
        (ReplicatedLogServiceImplementation.mergeWithin ep.merge (mc.window ())) }

def installNowD {M : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M)) (evt : Event) (qy : Query3)
    (d : ExecutionLedger.Decision) (chk : ReplicatedLogServiceAPI.CheckQ) :
    Option (SeqNum × List ExecutionLedger.Counter × Runtime.Message) :=
  match evt with
  | .message .. =>
    match stableCore evt (stepParts codec evt qy chk) with
    | some (num, _, state) =>
      if num > qy.first.second.progressAfter wf d then
        let cs := CheckpointCodec.decodeState state
        some (num, cs.cnts, cs.snapshot)
      else none
    | none => none
  | _ => none

def installNowDS {M : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M)) (evt : Event) (qy : Query3)
    (d : ExecutionLedger.Decision)
    (sP : EpochMultiviewAPI.CheckPayloadAtQ) (sE : EpochMultiviewAPI.CheckEpochQ)
    (sU : LogAPI.UnsealQ) (sW : LogAPI.CheckEpochQ) (sM : LogAPI.MergeQ) :
    Option (SeqNum × List ExecutionLedger.Counter × Runtime.Message) :=
  match evt with
  | .message .. =>
    let log := qy.first.first
    let mc := qy.first.second
    let ep := qy.second
    let a := ReplicatedLogServiceImplementation.adopting codec evt mc ep sP sE
    let om := if a.isSome then ep.merge a.get!.1 a.get!.2 else none
    match stableOfP evt (mc.nowStable ()) (mc.low ()) mc.checkCheckpoint om
        a.isSome (log.nowEntered sU sW sM) with
    | some (num, _, state) =>
      if num > mc.progressAfter wf d then
        let cs := CheckpointCodec.decodeState state
        some (num, cs.cnts, cs.snapshot)
      else none
    | none => none
  | _ => none

def installNow {M : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M)) (evt : Event) (qy : Query3)
    (chk : ReplicatedLogServiceAPI.CheckQ) :
    Option (SeqNum × List ExecutionLedger.Counter × Runtime.Message) :=
  installNowD wf codec evt qy (stepDecision codec evt qy chk) chk

def batchOf (hv : ProtocolDefinitions.Value × ViewProof × CoreAPI.Key)
    (rest : List (ProtocolDefinitions.Value × ViewProof × CoreAPI.Key)) :
    ProtocolDefinitions.Value × ViewProof :=
  if rest.isEmpty then (hv.1, hv.2.1)
  else
    (ClientValueCodec.encodeBatch (hv.1 :: rest.map (·.1)),
      ClientValueCodec.packList (hv.2.1 :: rest.map (·.2.1)))

def capRest {α : Type} (cap : Nat) (rest : List α) : List α :=
  if cap = 0 then rest else rest.take (cap - 1)

theorem mem_of_mem_capRest {α : Type} {cap : Nat} {rest : List α} {a : α}
    (h : a ∈ capRest cap rest) : a ∈ rest := by
  unfold capRest at h
  split at h
  · exact h
  · exact List.mem_of_mem_take h

theorem batchValues_batchOf
    (hv : ProtocolDefinitions.Value × ViewProof × CoreAPI.Key)
    (rest : List (ProtocolDefinitions.Value × ViewProof × CoreAPI.Key))
    (h : ClientValueCodec.isBatch hv.1 = false) :
    ClientValueCodec.batchValues (batchOf hv rest).1 =
      hv.1 :: rest.map (·.1) := by
  unfold batchOf
  split
  · next he =>
    rw [ClientValueCodec.batchValues_of_not _ h]
    simp only [List.isEmpty_iff] at he
    simp [he]
  · rw [ClientValueCodec.batchValues_encodeBatch]

def freshProposal (held : Held)
    (rest : List (ProtocolDefinitions.Value × ViewProof × CoreAPI.Key))
    (fslot : SeqNum) (fill : SeqNum) (epoch : Nat)
    (cert : ViewProof) : List LogAPI.Proposal :=
  match held with
  | some hv =>
    let b := batchOf hv rest
    [(fslot, some b.1, EpochProofCodec.encode
        { epoch := epoch, cert := cert, request := some b.2 })]
  | none =>
    if fslot < fill then
      [(fslot, none, EpochProofCodec.encode
          { epoch := epoch, cert := cert, request := none })]
    else
      []

def extraMarks (addressed : Option SeqNum)
    (reqat : Option (SeqNum × CoreAPI.Key))
    (keys : List CoreAPI.Key) :
    List (SeqNum × Option CoreAPI.Key) :=
  match reqat with
  | some r =>
      if some r.1 == addressed then [] else keys.map (fun k => (r.1, some k))
  | none => []

def proposals (props : List LogAPI.Proposal) (_ : Unit) :
    List LogAPI.Proposal :=
  props

@[inline]
def executed (wf : Runtime.Message → Bool)
    (mc : CoreAPI.Query) (run : Bool)
    (d : ExecutionLedger.Decision) : List CoreAPI.Key :=
  if run then mc.executed wf d else []

def keysOf (v : ViewValue) : List CoreAPI.Key :=
  match v with
  | some x => (ClientValueCodec.decodeBatch x).map ClientValueCodec.keyOf
  | none => []

def keysOfImpl (v : ViewValue) : List CoreAPI.Key :=
  match v with
  | some x => ClientValueCodec.batchKeys x
  | none => []

@[csimp] theorem keysOf_eq_impl : @keysOf = @keysOfImpl := by
  funext v; cases v <;> rfl

def decided (decision : ExecutionLedger.Decision) :
    Option (SeqNum × List CoreAPI.Key) :=
  match decision with
  | some d => some (d.1, keysOf d.2)
  | none => none

def const {T : Type} (x : T) (_ : Unit) : T :=
  x

def stop (ep : EpochMultiviewAPI.Query) (top : Nat) (voting : Option Nat)
    (epoch : Nat) : Bool :=
  let mv := ep.maxVoted top
  (mv.isSome && epoch ≤ mv.get!) || (voting.isSome && epoch ≤ voting.get!)

def stopWith (mv : Option Nat) (voting : Option Nat) : Nat → Bool :=
  fun (epoch : Nat) =>
    (mv.isSome && epoch ≤ mv.get!) || (voting.isSome && epoch ≤ voting.get!)

def decisionOf (log : LogAPI.Query) (top : Nat) (num : SeqNum) :
    Option (Nat × ValueCertificate) :=
  log.commitCert num top

def contextHelper {M : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M)) (evt : Event) (qy : Query3)
    (ctx : ReplicatedLogServiceAPI.Context) : Context3 :=
  let log := qy.first.first
  let mc := qy.first.second
  let ep := qy.second

  let unseal_ :=
      ReplicatedLogServiceImplementation.unseal_ ctx.checkRequest
  let checkPayload := checkSummary log mc
  let checkEpoch := ep.checkEpoch checkPayload
  let merge := ep.merge
  let checkWithin := ReplicatedLogServiceImplementation.checkWithin checkEpoch
      mc.checkCheckpoint
  let mergeWithin :=
      ReplicatedLogServiceImplementation.mergeWithin merge (mc.window ())

  let epoch0 := mc.epoch ()
  let ecert0 := mc.ecert ()
  let adopting := ReplicatedLogServiceImplementation.adopting codec evt mc ep
      checkPayload checkEpoch
  let epoch := if adopting.isSome then adopting.get!.1 else epoch0
  let ecert := if adopting.isSome then adopting.get!.2 else ecert0
  let top := if epoch > mc.top () then epoch else mc.top ()

  let suspected := mc.suspected ()
  let wake :=
      if !(match evt with | .timeout _ => true | _ => false) &&
      adopting.isNone &&
      suspected > epoch0 && !ep.voted epoch0 then some epoch0 else none
  let voting :=
      if wake.isSome &&
      !epochMessage codec evt then wake else ep.nowVote checkPayload
  let stop := ReplicatedLogServiceImplementation.stop ep top voting
  let summary := ReplicatedLogServiceImplementation.summary log mc

  let decision := stepDecision codec evt qy ctx.checkRequest
  let run := match evt with | .message .. => true | _ => false
  let expected := ReplicatedLogServiceImplementation.expected wf mc run decision

  let leads :=
    !(match evt with | .timeout _ => true | _ => false) && mc.leads epoch &&
    !stop epoch
  let om := if leads || adopting.isSome then merge epoch ecert else none
  let kraise := om.isSome && decide (om.get!.low > mc.low ())
  let klead := if kraise then om.get!.low else mc.low ()
  let kcert := if kraise then om.get!.lowcert else mc.stableCert ()
  let limit := klead + mc.window ()
  let paycert := payCert ecert klead kcert
  let base := mc.progress ()
  let start := if om.isSome then max_ base om.get!.low else base
  let hb := mc.heldBatch expected
  let held0 := hb.head?
  let held := if held0.isSome then held0 else mc.admitting expected wf (offer mc ctx)
  let rest := capRest (mc.maxBatch ()) (hb.drop 1)
  let woken := wokenOrMerged mc om
  let fslot := LogImplementation.freshFrom woken start (budgetWithin mc om)
  let repro := if leads && om.isSome then reproposals log om.get! start limit
                                           (ReplicatedLogServiceImplementation.woken mc) epoch paycert
    else []
  let fill :=
      if om.isSome && om.get!.hi > mc.hi () then om.get!.hi else mc.hi ()
  let dropped := (slotOf codec evt).isSome &&
    (LogImplementation.proposalAt repro (slotOf codec evt).get!).isSome
  let freshp :=
      if leads && adopting.isNone && !kraise && !dropped && (decide (fslot < limit) &&
          underCap mc om base fslot (heldCopy mc ctx || selfFetch codec mc evt)) then
      freshProposal held rest fslot fill epoch paycert
    else []
  let props := repro ++ freshp
  let reqat :=
      if freshp.length > 0 &&
      held.isSome then some (fslot, held.get!.2.2) else none
  let extra :=
      if freshp.length > 0 && held.isSome then rest.map (·.2.2) else []
  let marks :=
      ReplicatedLogServiceImplementation.marks props (slotOf codec evt) reqat ++
        extraMarks (slotOf codec evt) reqat extra
  let leading := mc.leads epoch && !stop epoch
  let omb := if om.isSome || !leading then om else merge epoch ecert
  let lag := match evt with
    | .timeout _ => decide (mc.wm () > mc.low ())
    | _ => false
  let behind := decide (mc.hi () > base) || lag ||
      (leading && omb.isSome && decide (omb.get!.hi ≥ limit))
  let ent := log.nowEntered unseal_ checkWithin mergeWithin
  let stable := stableOf codec evt mc om adopting.isSome ent
  let certified := certifiedOf mc om ent stable

  { first := { first := {
                          proposals :=
                           ReplicatedLogServiceImplementation.proposals props,
                          epoch := epoch,
                          unseal_ := unseal_,
                          checkEpoch := checkWithin,
                          merge := mergeWithin,
                          stop := stop,
                          low := mc.low (),
                          high := mc.wm () + mc.window () },
                          second := { incoming := ctx.incoming,
                                      readRequest := ctx.readRequest,
                                      expected := expected,
                                      wellformed := wf,
                                      executed :=
                                        ReplicatedLogServiceImplementation.executed wf
                                        mc run decision,
                                      decided := ReplicatedLogServiceImplementation.decided
                                        decision,
                                      proposed := marks,
                                      newCertificate := adopting,
                                      checkEpoch := checkEpoch,
                                      entered := if ent.isSome then
                                          some (ent.get!.1, ent.get!.2.1) else none,
                                      voting := voting,
                                      base := base,
                                      behind := behind,
                                      decisionOf :=
                                        ReplicatedLogServiceImplementation.decisionOf log
                                        top,
                                      fetched := fetchedCert codec evt log,
                                      record := decision,
                                      run := run,
                                      snapshot := ctx.snapshot,
                                      stable := stable,
                                      certified := certified } },
               second :=
                 { wake := const wake, summary := summary, checkPayload := checkPayload } }

def freshProposalL (held : Held)
    (rest : List (ProtocolDefinitions.Value × ViewProof × CoreAPI.Key))
    (fslot : SeqNum) (fill : SeqNum)
    (epoch : Nat) (cert : Unit → ViewProof) : List LogAPI.Proposal :=
  match held with
  | some hv =>
    let b := batchOf hv rest
    [(fslot, some b.1, EpochProofCodec.encode
        { epoch := epoch, cert := cert (), request := some b.2 })]
  | none =>
    if fslot < fill then
      [(fslot, none, EpochProofCodec.encode
          { epoch := epoch, cert := cert (), request := none })]
    else
      []

theorem freshProposalL_eq (held : Held)
    (rest : List (ProtocolDefinitions.Value × ViewProof × CoreAPI.Key))
    (fslot fill : SeqNum) (epoch : Nat) (cert : Unit → ViewProof) :
    freshProposalL held rest fslot fill epoch cert =
      freshProposal held rest fslot fill epoch (cert ()) := by
  unfold freshProposalL freshProposal; rfl

def freshAndReqat (make : Bool) (held : Unit →
      Option (ProtocolDefinitions.Value × ViewProof × CoreAPI.Key) ×
      List (ProtocolDefinitions.Value × ViewProof × CoreAPI.Key))
    (fslot fill : SeqNum) (epoch : Nat)
    (paycert : Unit → ViewProof) : List LogAPI.Proposal ×
      Option (SeqNum × CoreAPI.Key) × List CoreAPI.Key :=
  if make then
    let hr := held ()
    let h := hr.1
    let freshp := freshProposalL h hr.2 fslot fill epoch paycert
    (freshp, if freshp.length > 0 &&
        h.isSome then some (fslot, h.get!.2.2) else none,
      if freshp.length > 0 && h.isSome then hr.2.map (·.2.2) else [])
  else ([], none, [])

theorem freshAndReqat_eq (make : Bool) (held : Unit →
      Option (ProtocolDefinitions.Value × ViewProof × CoreAPI.Key) ×
      List (ProtocolDefinitions.Value × ViewProof × CoreAPI.Key))
    (fslot fill : SeqNum) (epoch : Nat) (paycert : Unit → ViewProof) :
    freshAndReqat make held fslot fill epoch paycert =
      ((if make then freshProposal (held ()).1 (held ()).2 fslot fill epoch
          (paycert ()) else []),
       (if (if make then freshProposal (held ()).1 (held ()).2 fslot fill epoch
                          (paycert ()) else []).length > 0 &&
           (held ()).1.isSome then
             some (fslot, (held ()).1.get!.2.2) else none),
       (if (if make then freshProposal (held ()).1 (held ()).2 fslot fill epoch
                          (paycert ()) else []).length > 0 &&
           (held ()).1.isSome then (held ()).2.map (·.2.2) else [])) := by
  cases make <;> simp [freshAndReqat, freshProposalL_eq]

theorem freshAndReqat_guard (g : Bool) (held : Unit →
      Option (ProtocolDefinitions.Value × ViewProof × CoreAPI.Key) ×
      List (ProtocolDefinitions.Value × ViewProof × CoreAPI.Key))
    (fslot fill limit : SeqNum) (epoch : Nat) (paycert : Unit → ViewProof)
    (c : Bool) :
    (if g then freshAndReqat (decide (fslot < limit) && c) held fslot
                fill epoch paycert
     else ([], none, [])) =
      freshAndReqat (g && (decide (fslot < limit) && c)) held fslot fill epoch
        paycert := by
  cases g <;> simp [freshAndReqat]

@[inline]
def contextHelperWithS {M : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M)) (evt : Event) (qy : Query3)
    (ctx : ReplicatedLogServiceAPI.Context)
    (decision : ExecutionLedger.Decision) (unseal_ : LogAPI.UnsealQ)
    (checkPayload : EpochMultiviewAPI.CheckPayloadAtQ)
    (checkEpoch : EpochMultiviewAPI.CheckEpochQ)
    (checkWithin : LogAPI.CheckEpochQ) (mergeWithin : LogAPI.MergeQ) :
    Context3 :=
  let log := qy.first.first
  let mc := qy.first.second
  let ep := qy.second
  let merge := ep.merge

  let epoch0 := mc.epoch ()
  let ecert0 := mc.ecert ()
  let adopting := ReplicatedLogServiceImplementation.adopting codec evt mc ep
      checkPayload checkEpoch
  let epoch := if adopting.isSome then adopting.get!.1 else epoch0
  let ecert := if adopting.isSome then adopting.get!.2 else ecert0
  let top := if epoch > mc.top () then epoch else mc.top ()

  let suspected := mc.suspected ()
  let wake :=
      if !(match evt with | .timeout _ => true | _ => false) &&
      adopting.isNone &&
      suspected > epoch0 && !ep.voted epoch0 then some epoch0 else none
  let voting :=
      if wake.isSome &&
      !epochMessage codec evt then wake else ep.nowVote checkPayload
  let mv := ep.maxVoted top
  let stop := ReplicatedLogServiceImplementation.stopWith mv voting
  let summary := ReplicatedLogServiceImplementation.summary log mc

  let run := match evt with | .message .. => true | _ => false
  let expected := ReplicatedLogServiceImplementation.expected wf mc run decision

  let leads :=
    !(match evt with | .timeout _ => true | _ => false) && mc.leads epoch &&
    !stop epoch
  let om := if leads || adopting.isSome then merge epoch ecert else none
  let kraise := om.isSome && decide (om.get!.low > mc.low ())
  let klead := if kraise then om.get!.low else mc.low ()
  let kcert := if kraise then om.get!.lowcert else mc.stableCert ()
  let limit := klead + mc.window ()
  let base := mc.progress ()
  let start := if om.isSome then max_ base om.get!.low else base
  let woken := wokenOrMerged mc om
  let repro := if leads && om.isSome then reproposalsLRuns log om.get! (mc.runs ())
      start limit (ReplicatedLogServiceImplementation.woken mc) epoch
      (fun () => payCert ecert klead kcert)
    else []
  let fill :=
      if om.isSome && om.get!.hi > mc.hi () then om.get!.hi else mc.hi ()
  let dropped := (slotOf codec evt).isSome &&
    (LogImplementation.proposalAt repro (slotOf codec evt).get!).isSome
  let (freshp, reqat, extra) :=
    if leads && adopting.isNone && !kraise && !dropped then
      let fslot := freshFromRuns woken (mc.runs ()) start (budgetWithin mc om)
      freshAndReqat (decide (fslot < limit) &&
          underCap mc om base fslot (heldCopy mc ctx || selfFetch codec mc evt)) (fun () =>
          let hb := mc.heldBatch expected
          let held0 := hb.head?
          (if held0.isSome then held0 else mc.admitting expected wf (offer mc ctx),
            capRest (mc.maxBatch ()) (hb.drop 1)))
        fslot fill epoch (fun () => payCert ecert klead kcert)
    else ([], none, [])
  let props := repro ++ freshp
  let marks :=
      ReplicatedLogServiceImplementation.marks props (slotOf codec evt) reqat ++
        extraMarks (slotOf codec evt) reqat extra
  let leading := mc.leads epoch && !stop epoch
  let omb := if om.isSome || !leading then om else merge epoch ecert
  let lag := match evt with
    | .timeout _ => decide (mc.wm () > mc.low ())
    | _ => false
  let behind := decide (mc.hi () > base) || lag ||
      (leading && omb.isSome && decide (omb.get!.hi ≥ limit))
  let ent := log.nowEntered unseal_ checkWithin mergeWithin
  let sc := stableCertOf codec evt mc om adopting.isSome ent
  let stable := sc.1
  let certified := sc.2

  { first := { first := {
                          proposals :=
                           ReplicatedLogServiceImplementation.proposals props,
                          epoch := epoch,
                          unseal_ := unseal_,
                          checkEpoch := checkWithin,
                          merge := mergeWithin,
                          stop := stop,
                          low := mc.low (),
                          high := mc.wm () + mc.window () },
                          second := { incoming := ctx.incoming,
                                      readRequest := ctx.readRequest,
                                      expected := expected,
                                      wellformed := wf,
                                      executed :=
                                        ReplicatedLogServiceImplementation.executed wf
                                        mc run decision,
                                      decided := ReplicatedLogServiceImplementation.decided
                                        decision,
                                      proposed := marks,
                                      newCertificate := adopting,
                                      checkEpoch := checkEpoch,
                                      entered := if ent.isSome then
                                          some (ent.get!.1, ent.get!.2.1) else none,
                                      voting := voting,
                                      base := base,
                                      behind := behind,
                                      decisionOf :=
                                        ReplicatedLogServiceImplementation.decisionOf log
                                        top,
                                      fetched := fetchedCert codec evt log,
                                      record := decision,
                                      run := run,
                                      snapshot := ctx.snapshot,
                                      stable := stable,
                                      certified := certified } },
               second :=
                 { wake := const wake, summary := summary, checkPayload := checkPayload } }

@[inline]
def contextHelperWith {M : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M)) (evt : Event) (qy : Query3)
    (ctx : ReplicatedLogServiceAPI.Context)
    (decision : ExecutionLedger.Decision) : Context3 :=
  let log := qy.first.first
  let mc := qy.first.second
  let ep := qy.second

  let unseal_ :=
      ReplicatedLogServiceImplementation.unseal_ ctx.checkRequest
  let checkPayload := checkSummary log mc
  let checkEpoch := ep.checkEpoch checkPayload
  let merge := ep.merge
  let checkWithin := ReplicatedLogServiceImplementation.checkWithin checkEpoch
      mc.checkCheckpoint
  let mergeWithin :=
      ReplicatedLogServiceImplementation.mergeWithin merge (mc.window ())
  contextHelperWithS wf codec evt qy ctx decision unseal_ checkPayload
    checkEpoch checkWithin mergeWithin

def contextHelperImpl {M : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M)) (evt : Event) (qy : Query3)
    (ctx : ReplicatedLogServiceAPI.Context) : Context3 :=
  contextHelperWith wf codec evt qy ctx (stepDecision codec evt qy ctx.checkRequest)

@[csimp] theorem contextHelper_eq_impl :
    @contextHelper = @contextHelperImpl := by
  funext M wf codec evt qy ctx
  unfold contextHelper contextHelperImpl contextHelperWith contextHelperWithS
  simp only [freshAndReqat_guard]
  simp only [freshAndReqat_eq, reproposalsLRuns_mc, freshFromRuns_mc]
  rfl

theorem contextHelper_eq_with {M : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M)) (evt : Event) (qy : Query3)
    (ctx : ReplicatedLogServiceAPI.Context) :
    contextHelper wf codec evt qy ctx =
      contextHelperWith wf codec evt qy ctx (stepDecision codec evt qy ctx.checkRequest) := by
  rw [contextHelper_eq_impl]; rfl

def context {M : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M)) (evt : Event) (qy : Query3)
    (ctx : ReplicatedLogServiceAPI.Context) : Context3 :=
  contextHelper wf codec evt qy ctx

@[inline]
def delivered (wf : Runtime.Message → Bool)
    (mc : CoreAPI.Query) (run : Bool)
    (d : ExecutionLedger.Decision) (_ : Unit) : List ExecutionLedger.Command :=
  if run then mc.delivered wf d else []

def stepEpoch {M : Type} (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M)) (evt : Event)
    (qy : Query3) (_ : Unit) : Nat :=
  let log := qy.first.first
  let mc := qy.first.second
  let ep := qy.second
  let checkPayload := checkSummary log mc
  let checkEpoch := ep.checkEpoch checkPayload
  let adopting := ReplicatedLogServiceImplementation.adopting codec evt mc ep
      checkPayload checkEpoch
  if adopting.isSome then adopting.get!.1 else mc.epoch ()

def interface {M : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M)) (evt : Event) (qy : Query3) :
    ReplicatedLogServiceAPI.Query :=
  { delivered := fun check => ReplicatedLogServiceImplementation.delivered wf
      qy.first.second (match evt with | .message .. => true | _ => false)
      (stepDecision codec evt qy check) (),
    install := installNow wf codec evt qy,
    epoch := stepEpoch codec evt qy }

def pp0 : ImplParameters :=
  { dir := default, priv := { leader := 0, cduration := 0, vduration := 0,
                              ppspeculate := 0 },
      capacity := 0,
    allotment := 0, period := 0, window := 0, issuers := 0, id := 0 }

def pp (params : ImplParameters) : Parameters3 :=
  let l : SlotMultiviewAPI.Parameters :=
    { dir := params.dir, leader0 := params.priv.leader, id := params.id }
  let mc : CoreAPI.Parameters :=
    { dir := params.dir, duration := params.priv.cduration, capacity :=
        params.capacity,
      allotment := params.allotment, vduration := params.priv.vduration,
      leader0 := params.priv.leader,
      id := params.id, period := params.period, window := params.window,
      issuers := params.issuers, ppspeculate := params.priv.ppspeculate, maxBatch := params.priv.maxBatch }
  let ep : EpochMultiviewAPI.Parameters :=
    { dir := params.dir, duration0 := params.priv.cduration, id := params.id }
  ((l, mc), ep)

instance instIds : ProofBuilder.Params.Ids ImplParameters :=
  ⟨ReplicatedLogServiceAPI.Parameters.dir,
      ReplicatedLogServiceAPI.Parameters.id⟩

theorem implParamsOk_of_ui {dir : Runtime.Directory}
    {params : List (Option ImplParameters)}
    (h : ProofBuilder.Params.UI dir params)
    (hp : ProofBuilder.Params.Agree ReplicatedLogServiceAPI.Parameters.priv
        params) : implParamsOk params :=
  ⟨h.1.1, h.1.2, hp⟩

theorem pp_ui {dir : Runtime.Directory} {params : List (Option ImplParameters)}
    (h : ProofBuilder.Params.UI dir params) : ProofBuilder.TreeFrom2ParamsOk
      (ProofBuilder.TreeFrom2ParamsOk (ProofBuilder.Params.UI dir)
        (ProofBuilder.Params.UI dir))
      (ProofBuilder.Params.UI dir) (ProofBuilder.mapParams pp params) := by
  simp only [ProofBuilder.TreeFrom2ParamsOk, ProofBuilder.Params.computeParams0_map,
    ProofBuilder.Params.computeParams1_map, ProofBuilder.Params.mapParams_map,
    List.map_map, Option.map_comp_map]
  exact ⟨⟨h.map (fun a => (pp a).1.1) (fun _ => rfl) (fun _ => rfl),
    h.map (fun a => (pp a).1.2) (fun _ => rfl) (fun _ => rfl)⟩,
    h.map (fun a => (pp a).2) (fun _ => rfl) (fun _ => rfl)⟩

end ReplicatedLogServiceImplementation
