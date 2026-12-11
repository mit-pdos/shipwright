import Lib4.Pbft3.LogManagerAPI
import Lib4.Pbft3.CoreSplitCodec

open Runtime (NodeID Time Event Signature Future)
open NodeRuntime (Verifier)
open ProtocolDefinitions (SeqNum ViewProof ValueCertificate)
open CoreImplementation (allHold)

namespace LogManagerImplementation

abbrev Key := CoreAPI.Key
abbrev Message := LogManagerAPI.Message

structure Node where
  params : CoreAPI.Parameters
  fetched : Dafny.Map SeqNum (Nat × ValueCertificate)
  ledger : ExecutionLedger.Ledger
  scert : Runtime.Message
  sstate : Runtime.Message
  snaps : Dafny.Map SeqNum Runtime.Message
  sdigs : Dafny.Map SeqNum Runtime.Message
  ckvotes : Dafny.Map SeqNum (List CheckpointCodec.Record)
  answered : Dafny.Map NodeID (SeqNum × Time)
  awake : Bool
  time : Time
  sent : Time

noncomputable instance : DecidableEq Node := Classical.decEq _

instance : Repr Node :=
  ⟨fun n _ => s!"<log manager {n.params.id}: low {n.ledger.low}, " ++
    s!"exec {n.ledger.exec}>"⟩

def init (params : CoreAPI.Parameters) : Node :=
  { params := params,
    fetched := Dafny.Map.empty,
    ledger := ExecutionLedger.init,
    scert := ByteArray.empty,
    sstate := ByteArray.empty,
    snaps := Dafny.Map.empty,
    sdigs := Dafny.Map.empty,
    ckvotes := Dafny.Map.empty,
    answered := Dafny.Map.empty,
    awake := false,
    time := 0,
    sent := 0 }

instance : Inhabited Node := ⟨init default⟩

def initLike (node : Node) : Bool :=
  let i := init node.params
  node.fetched == i.fetched && node.ledger == i.ledger &&
    node.scert == i.scert && node.sstate == i.sstate &&
    node.snaps == i.snaps &&
    node.ckvotes == i.ckvotes && node.answered == i.answered

def empty (_params : CoreAPI.Parameters) (_node : Node) : Bool :=
  false

def store (node : Node) (fetched : Option (SeqNum × Nat ×
        ValueCertificate)) : Node :=
  if fetched.isSome && decide (fetched.get!.1 ≥ node.ledger.low) &&
      !node.fetched.contains fetched.get!.1 then
    { node with fetched := node.fetched.insert fetched.get!.1
                 (fetched.get!.2.1, fetched.get!.2.2) }
  else
    node

def sendFetch {Env LazySig : Type} (codec : Codec.Bytes Message) (node : Node)
    (sys : NodeRuntime.Procedures Env LazySig) (env : Env) (num : SeqNum) :
      Env :=
  let msg := codec.enc (.fetch (asker := node.params.id) (num := num))
  RuntimeLibrary.transmitAll sys.transmit env msg [] node.params.size

def mayAnswer (node : Node) (dest : NodeID) (now : Time) : Bool :=
  !node.answered.contains dest ||
    decide ((node.answered.get! dest).1 < node.ledger.low) ||
    decide ((node.answered.get! dest).2 + node.params.duration < now)

def answerStable {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (sys : NodeRuntime.Procedures Env LazySig) (env : Env)
    (dest : NodeID) (full : Bool) (now : Time) : Node × Env :=
  if mayAnswer node dest now then
    ({ node with answered := node.answered.insert dest (node.ledger.low, now) },
     sys.transmit env dest
       (codec.enc (.stable (snum := node.ledger.low)
         (scert := RuntimeLibrary.packPair node.scert
           (if full then node.sstate else ByteArray.empty)))) [])
  else
    (node, env)

@[inline]
def answer {Env LazySig : Type} (codec : Codec.Bytes Message) (node : Node)
    (rt : NodeRuntime.Input Env LogManagerAPI.Context LazySig)
    (now : Time) : Node × Env :=
  match rt.evt with
  | .message emsg _ =>
    let omsg := codec.dec emsg
    match omsg with
    | some (.fetch asker num) =>
      if asker < node.params.size && num < node.ledger.low then
        answerStable codec node rt.sys rt.env asker (full := true) now
      else if asker < node.params.size then
        let d := if h : num ∈ node.fetched then some (node.fetched.get num h)
          else rt.ctx.decisionOf num
        if d.isSome then
          let node' := if num ∈ node.fetched then node
            else { node with fetched := node.fetched.insert num d.get! }
          let msg := codec.enc (.decision (num := num) (depoch := d.get!.1)
            (dcert := ProtocolDefinitions.encodeValueCertificate d.get!.2))
          (node', rt.sys.transmit rt.env asker msg [])
        else
          (node, rt.env)
      else
        (node, rt.env)
    | _ => (node, rt.env)
  | _ => (node, rt.env)

def stateOf (codec : Codec.Bytes Message) (raw : Runtime.Message) :
    Runtime.Message :=
  let om := codec.dec raw
  match om with
  | some (.rawCheckpoint _ state) => state
  | _ => ByteArray.empty

def certDigest (codec : Codec.Bytes Message) (size : NodeID)
    (cert : Runtime.Message) : Runtime.Message :=
  match CheckpointCodec.decodeRecords cert with
  | none => ByteArray.empty
  | some recs =>
    match CheckpointCodec.agreed size recs 0 with
    | some raw => stateOf codec raw
    | none => ByteArray.empty

def resolveState (codec : Codec.Bytes Message) (hash : Runtime.Hasher)
    (node : Node) (num : SeqNum) (d : Runtime.Message) :
    Option Runtime.Message :=
  if num == node.ledger.low &&
      certDigest codec node.params.size node.scert == d then
    some node.sstate
  else if h : num ∈ node.snaps then
    let st := node.snaps.get num h
    let dg := if hd : num ∈ node.sdigs then node.sdigs.get num hd else hash st
    if dg == d then some st else none
  else
    none

def stateDigest (hash : Runtime.Hasher) (node : Node) (num : SeqNum)
    (state : Runtime.Message) : Runtime.Message :=
  if h : num ∈ node.sdigs ∧ num ∈ node.snaps then
    if node.snaps.get num h.2 == state then node.sdigs.get num h.1
    else hash state
  else hash state

def checkStable (codec : Codec.Bytes Message) (verify : Verifier)
    (size : NodeID) (num : SeqNum)
    (cert : Runtime.Message) : RuntimeLibrary.FutureOption Runtime.Message :=
  if num = 0 then
    (fun () => if cert = ByteArray.empty then some ByteArray.empty else none)
  else
    let orecs := CheckpointCodec.decodeRecords cert
    match orecs with
    | none => RuntimeLibrary.futureNone
    | some recs =>
      if !Quorum.supermajority size (CheckpointCodec.voters recs).card then
        RuntimeLibrary.futureNone
      else
        let checks := Dafny.Seq.gen recs.length (fun i : Fin recs.length =>
          let r := recs[i]
          let om := codec.dec r.raw
          if r.src ≥ size then
            RuntimeLibrary.futureFalse
          else
            match om with
            | some (.rawCheckpoint cnum _) =>
              if cnum ≠
                  num then RuntimeLibrary.futureFalse else
                            verify r.src r.raw r.sig
            | _ => RuntimeLibrary.futureFalse)
        let agreed := CheckpointCodec.agreed size recs 0
        fun () =>
          if agreed.isSome &&
              allHold checks () then some (stateOf codec agreed.get!) else none

def records (node : Node) (num : SeqNum) : List CheckpointCodec.Record :=
  if h : num ∈ node.ckvotes then node.ckvotes.get num h else []

def countedVote (codec : Codec.Bytes Message) (node : Node)
    (verify : Verifier) (evt : Event) : Option
      (SeqNum × CheckpointCodec.Record × Future) :=
  match evt with
  | .message emsg esigs =>
    if esigs.length ≠ 1 then
      none
    else
      let omsg := codec.dec emsg
      match omsg with
      | some (.checkpoint voter craw) =>
        let oraw := codec.dec craw
        if voter ≥ node.params.size then
          none
        else
          match oraw with
          | some (.rawCheckpoint cnum _) =>
            let num := cnum
            if num ≤ node.ledger.low || num > node.ledger.low +
               node.params.window
               || node.params.period = 0 || num % node.params.period ≠ 0
               || voter ∈ CheckpointCodec.voters (records node num) then
              none
            else
              some (num, { src := voter, raw := craw, sig := esigs[0]! },
                verify voter craw esigs[0]!)
          | _ => none
      | _ => none
  | _ => none

@[inline]
def count {Env LazySig : Type} (codec : Codec.Bytes Message) (node : Node)
    (rt : NodeRuntime.Input Env LogManagerAPI.Context LazySig) : Node :=
  let v := countedVote codec node rt.sys.verify rt.evt
  match v with
  | some (num, rec_, ok) =>
    if ok () then
      { node with ckvotes := node.ckvotes.insert num
                   (records node num ++ [rec_]) }
    else
      node
  | none => node

def nowStableHelper {LazySig : Type} (codec : Codec.Bytes Message) (node : Node)
    (input : NodeRuntime.QueryInput LazySig) : RuntimeLibrary.FutureOption
      (SeqNum × Runtime.Message × Runtime.Message) :=
  let v := countedVote codec node input.sys.verify input.evt
  match v with
  | some (num, rec_, ok) =>
    let recs := LogManagerImplementation.records node num ++ [rec_]
    let agreed := CheckpointCodec.agreed node.params.size recs 0
    fun () =>
      if ok () && Quorum.supermajority node.params.size
          (CheckpointCodec.voters recs).card && agreed.isSome then
        match resolveState codec input.sys.hash node num
            (stateOf codec agreed.get!) with
        | some st => some (num, CheckpointCodec.encodeRecords recs, st)
        | none => none
      else
        none
  | none =>
    match input.evt with
    | .message emsg _ =>
      let omsg := codec.dec emsg
      match omsg with
      | some (.stable snum payload) =>
        if snum > node.ledger.low then
          match RuntimeLibrary.unpackPair payload with
          | none => RuntimeLibrary.futureNone
          | some (scert, state) =>
            let f :=
                checkStable codec input.sys.verify node.params.size snum scert
            fun () =>
              let s := f ()
              match s with
              | none => none
              | some d =>
                if state.size == 0 then
                  (resolveState codec input.sys.hash node snum d).map
                    (fun st => (snum, scert, st))
                else if input.sys.hash state == d then some (snum, scert, state)
                else none
        else
          RuntimeLibrary.futureNone
      | _ => RuntimeLibrary.futureNone
    | _ => RuntimeLibrary.futureNone

@[inline]
def countedVoteOf (codec : Codec.Bytes Message) (node : Node)
    (verify : Verifier) (esigs : List Signature) (omsg : Option Message) :
    Option (SeqNum × CheckpointCodec.Record × Future) :=
  if esigs.length ≠ 1 then
    none
  else
    match omsg with
    | some (.checkpoint voter craw) =>
      let oraw := codec.dec craw
      if voter ≥ node.params.size then
        none
      else
        match oraw with
        | some (.rawCheckpoint cnum _) =>
          let num := cnum
          if num ≤ node.ledger.low || num > node.ledger.low + node.params.window
             || node.params.period = 0 || num % node.params.period ≠ 0
             || voter ∈ CheckpointCodec.voters (records node num) then
            none
          else
            some (num, { src := voter, raw := craw, sig := esigs[0]! },
              verify voter craw esigs[0]!)
        | _ => none
    | _ => none

def nowStableHelperImpl {LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (input : NodeRuntime.QueryInput LazySig) :
    RuntimeLibrary.FutureOption (SeqNum × Runtime.Message × Runtime.Message) :=
  match input.evt with
  | .message emsg esigs =>
    let omsg := codec.dec emsg
    let v := countedVoteOf codec node input.sys.verify esigs omsg
    match v with
    | some (num, rec_, ok) =>
      let recs := LogManagerImplementation.records node num ++ [rec_]
      let agreed := CheckpointCodec.agreed node.params.size recs 0
      fun () =>
        if ok () && Quorum.supermajority node.params.size
            (CheckpointCodec.voters recs).card && agreed.isSome then
          match resolveState codec input.sys.hash node num
              (stateOf codec agreed.get!) with
          | some st => some (num, CheckpointCodec.encodeRecords recs, st)
          | none => none
        else
          none
    | none =>
      match omsg with
      | some (.stable snum payload) =>
        if snum > node.ledger.low then
          match RuntimeLibrary.unpackPair payload with
          | none => RuntimeLibrary.futureNone
          | some (scert, state) =>
            let f :=
                checkStable codec input.sys.verify node.params.size snum scert
            fun () =>
              let s := f ()
              match s with
              | none => none
              | some d =>
                if state.size == 0 then
                  (resolveState codec input.sys.hash node snum d).map
                    (fun st => (snum, scert, st))
                else if input.sys.hash state == d then some (snum, scert, state)
                else none
        else
          RuntimeLibrary.futureNone
      | _ => RuntimeLibrary.futureNone
  | _ => RuntimeLibrary.futureNone

@[csimp] theorem nowStableHelper_eq_impl :
    @nowStableHelper = @nowStableHelperImpl := by
  funext LazySig codec node input
  unfold nowStableHelper nowStableHelperImpl
  cases input.evt with
  | message emsg esigs => rfl
  | interrupt => rfl
  | timeout _ => rfl

def stabilize (codec : Codec.Bytes Message)
    (verify : Verifier) (hash : Runtime.Hasher) (node : Node) (stable : Option
        (SeqNum × Runtime.Message × Runtime.Message)) : Node :=
  match stable with
  | some (num, cert, state) =>
    if num > node.ledger.low &&
        checkStable codec verify node.params.size num cert () ==
          some (stateDigest hash node num state) then
      let ledger := ExecutionLedger.install node.ledger num
        (CheckpointCodec.stateCnts state)
      { node with
        ledger := ledger,
        scert := cert,
        sstate := state,
        fetched := node.fetched.filter (fun n => decide (n ≥ num)),
        snaps := node.snaps.filter (fun n => decide (n > num)),
        sdigs := node.sdigs.filter (fun n => decide (n > num)),
        ckvotes := node.ckvotes.filter (fun n => decide (n > num)) }
    else
      node
  | none => node

def transmitVoteD {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (sys : NodeRuntime.Procedures Env LazySig) (env : Env)
    (num : SeqNum) (d : Runtime.Message) : Env :=
  let raw := codec.enc (.rawCheckpoint (cnum := num) (state := d))
  let sig := sys.sign raw
  RuntimeLibrary.transmitAll sys.transmit env
    (codec.enc (.checkpoint (voter := node.params.id) (craw := raw)))
      [sig] node.params.size

def transmitVote {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (sys : NodeRuntime.Procedures Env LazySig) (env : Env)
    (num : SeqNum) (state : Runtime.Message) : Env :=
  transmitVoteD codec node sys env num (sys.hash state)

@[inline]
def snapshot {Env LazySig : Type} (codec : Codec.Bytes Message) (node : Node)
    (rt : NodeRuntime.Input Env LogManagerAPI.Context LazySig) (env : Env)
    (before : ExecutionLedger.Ledger) : Node × Env :=
  if ExecutionLedger.reaches before node.ledger node.params.period &&
      decide (node.ledger.exec > node.ledger.low) then
    let num := node.ledger.exec
    let state := CheckpointCodec.encodeState
      { cnts := ExecutionLedger.counters node.ledger node.params.issuers,
        snapshot := rt.ctx.snapshot () }
    let d := rt.sys.hash state
    ({ node with snaps := node.snaps.insert num state,
                 sdigs := node.sdigs.insert num d },
     transmitVoteD codec node rt.sys env num d)
  else
    (node, env)

def retransmitVotes {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (sys : NodeRuntime.Procedures Env LazySig) (env : Env)
    (num : SeqNum) : Env :=
  if h : num ≤ node.ledger.low then
    env
  else
    let env' := if h2 : num ∈ node.snaps then
        transmitVote codec node sys env num (node.snaps.get num h2)
      else env
    retransmitVotes codec node sys env' (num - 1)
termination_by num
decreasing_by unfold SeqNum at *; omega

@[inline]
def answerStaleVote {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (rt : NodeRuntime.Input Env LogManagerAPI.Context LazySig)
    (env : Env) (now : Time) : Node × Env :=
  match rt.evt with
  | .message emsg esigs =>
    if esigs.length ≠ 1 || node.ledger.low == 0 then
      (node, env)
    else
      let omsg := codec.dec emsg
      match omsg with
      | some (.checkpoint voter craw) =>
        if voter ≥ node.params.size || voter == node.params.id ||
            !mayAnswer node voter now then
          (node, env)
        else
          let oraw := codec.dec craw
          match oraw with
          | some (.rawCheckpoint cnum _) =>
            if 0 < cnum && cnum ≤ node.ledger.low && rt.sys.verify voter craw
                esigs[0]! () then
              answerStable codec node rt.sys env voter
                (full := decide (cnum < node.ledger.low)) now
            else
              (node, env)
          | _ => (node, env)
      | _ => (node, env)
  | _ => (node, env)

@[inline]
def fetchFromVoter {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (rt : NodeRuntime.Input Env LogManagerAPI.Context LazySig)
    (env : Env) : Env :=
  match rt.evt with
  | .message emsg esigs =>
    if esigs.length ≠ 1 then
      env
    else
      let omsg := codec.dec emsg
      match omsg with
      | some (.checkpoint voter craw) =>
        if voter ≥ node.params.size || voter == node.params.id then
          env
        else
          let oraw := codec.dec craw
          match oraw with
          | some (.rawCheckpoint cnum _) =>
            if cnum > node.ledger.exec
               && (voter ∈ CheckpointCodec.voters (records node cnum)
                   || cnum > node.ledger.low + node.params.window)
               && rt.sys.verify voter craw esigs[0]! () then
              rt.sys.transmit env voter (codec.enc
                    (.fetch (asker := node.params.id) (num := rt.ctx.base)))
                  []
            else
              env
          | _ => env
      | _ => env
  | _ => env

def nudgeDests (node : Node) (num : SeqNum) (recs : List CheckpointCodec.Record) :
    List NodeID :=
  let vs := (recs.map (·.src)).filter
    (fun v => v != node.params.id && decide (v < node.params.size))
  if num ∈ node.snaps && decide (node.params.id < node.params.size) then
    node.params.id :: vs
  else vs

def sendNudge {Env LazySig : Type} (codec : Codec.Bytes Message) (node : Node)
    (sys : NodeRuntime.Procedures Env LazySig) (env : Env) (num : SeqNum)
    (cert : Runtime.Message) : Env :=
  match CheckpointCodec.decodeRecords cert with
  | none => env
  | some recs =>
    if (checkStable codec sys.verify node.params.size num cert ()).isSome then
      RuntimeLibrary.transmitTo sys.transmit env
        (codec.enc (.stable (snum := num)
          (scert := RuntimeLibrary.packPair cert ByteArray.empty))) []
        (nudgeDests node num recs)
    else env

def idle (node : Node) (holding peerInitial behind : Bool) : Bool :=
  !holding && node.snaps.size == 0
    && (!behind || (peerInitial && initLike node))

def dueAt (node : Node) (etime : Time) : Bool :=
  let time := if etime > node.time then etime else node.time
  decide (node.sent + node.params.duration < time)

def stepped (node : Node) (ctx : LogManagerAPI.Context) :
    ExecutionLedger.Ledger :=
  (ExecutionLedger.step ctx.wellformed node.params.issuers node.params.period
    node.ledger (ctx.record) (ctx.run)).1

@[inline]
def messageStep {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (rt : NodeRuntime.Input Env LogManagerAPI.Context LazySig)
    (ledger : ExecutionLedger.Ledger) : Node × Env :=
  let node := { node with awake := true }
  let now :=
      if rt.sys.clock () > node.time then rt.sys.clock ()
      else node.time
  let node0 := store node (rt.ctx.fetched)
  let node3 := count codec node0 rt
  let (node4a, env00) := answer codec node3 rt now
  let (node4', env01) := answerStaleVote codec node4a rt env00 now
  let env0 := fetchFromVoter codec node rt env01
  let (node6, env3) := snapshot codec
    { node4' with ledger := ledger } rt env0 node.ledger
  let node7 := stabilize codec rt.sys.verify rt.sys.hash node6
    (rt.ctx.stable)
  (node7, env3)

@[inline]
def handleHelper {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (rt : NodeRuntime.Input Env LogManagerAPI.Context LazySig) :
    Node × Env :=
  match rt.evt with
  | .timeout etime =>
    if !node.awake || idle node (rt.ctx.holding ()) (rt.ctx.peerInitial ())
        (rt.ctx.behind) then
      (node, rt.env)
    else
      let time := if etime > node.time then etime else node.time
      let due := dueAt node etime
      let env3 :=
          if due && (rt.ctx.behind || rt.ctx.holding ()) then
          sendFetch codec node rt.sys rt.env (rt.ctx.base)
        else rt.env
      let env4 :=
          if due && decide (rt.ctx.wm () > node.ledger.low) then
          sendNudge codec node rt.sys env3 (rt.ctx.wm ()) (rt.ctx.wmCert ())
        else env3
      let env5 :=
          if due then retransmitVotes codec node rt.sys env4
                       node.ledger.exec else env4
      ({ node with time := time, sent := if due then time else node.sent },
          env5)
  | _ => messageStep codec node rt (stepped node rt.ctx)

@[inline]
def handleHelperL {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (rt : NodeRuntime.Input Env LogManagerAPI.Context LazySig)
    (ledgerIn : ExecutionLedger.Ledger) : Node × Env :=
  match rt.evt with
  | .timeout _ => handleHelper codec node rt
  | _ => messageStep codec node rt ledgerIn

@[inline]
def handle {Env LazySig : Type} (codec : Codec.Bytes Message) :
    Runtime.Handler Node Env LogManagerAPI.Context LazySig :=
  fun (node : Node) (rt : Runtime.Input Env LogManagerAPI.Context LazySig) =>
    handleHelper codec node (rt.atNodes node.params.dir)

theorem handleHelper_asleep {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (rt : NodeRuntime.Input Env LogManagerAPI.Context LazySig)
    (ha : node.awake = false) (t : Time) (he : rt.evt = .timeout t) :
    handleHelper codec node rt = (node, rt.env) := by
  unfold handleHelper
  rw [he]
  simp only [ha, Bool.not_false, Bool.true_or, ↓reduceIte]

def delivered (node : Node) (wf : (Runtime.Message → Bool))
    (d : ExecutionLedger.Decision) : List ExecutionLedger.Command :=
  (ExecutionLedger.step wf node.params.issuers node.params.period
      node.ledger d true).2.1

def executed (node : Node) (wf : (Runtime.Message → Bool))
    (d : ExecutionLedger.Decision) : List Key :=
  (ExecutionLedger.step wf node.params.issuers node.params.period
      node.ledger d true).2.2

def expectedQ (node : Node) : CoreAPI.ExpectedQ :=
  fun (src : NodeID) => ExecutionLedger.expected node.ledger src

def expectedAfterQ (node : Node) (wf : (Runtime.Message → Bool))
    (d : ExecutionLedger.Decision) : CoreAPI.ExpectedQ :=
  fun (src : NodeID) =>
  ExecutionLedger.expected
    (ExecutionLedger.step wf node.params.issuers node.params.period
        node.ledger d true).1 src

def progressAfterQ (node : Node) (wf : (Runtime.Message → Bool))
    (d : ExecutionLedger.Decision) : SeqNum :=
  (ExecutionLedger.step wf node.params.issuers node.params.period
      node.ledger d true).1.exec

def low (node : Node) (_ : Unit) : SeqNum :=
  node.ledger.low

def stableCert (node : Node) (_ : Unit) : Runtime.Message :=
  node.scert

def stableState (node : Node) (_ : Unit) : Runtime.Message :=
  node.sstate

def checkCheckpoint {LazySig : Type} (codec : Codec.Bytes Message) (node : Node)
    (input : NodeRuntime.QueryInput LazySig) :
      CoreAPI.CheckCheckpointQ :=
  fun (num : SeqNum) (cert : Runtime.Message) =>
    if num == node.ledger.low && cert == node.scert then
      (fun () => some node.sstate)
    else
      let f := checkStable codec input.sys.verify node.params.size num cert
      fun () =>
        match f () with
        | none => none
        | some d =>
          some ((resolveState codec input.sys.hash node num d).getD
            ByteArray.empty)

def window (node : Node) (_ : Unit) : SeqNum :=
  node.params.window

def nowStable {LazySig : Type} (codec : Codec.Bytes Message) (node : Node)
    (input : NodeRuntime.QueryInput LazySig) (_ : Unit) :
    RuntimeLibrary.FutureOption (SeqNum × Runtime.Message × Runtime.Message) :=
  nowStableHelper codec node input

def progress (node : Node) (_ : Unit) : SeqNum :=
  node.ledger.exec

def recorded (node : Node) (num : SeqNum) : Bool :=
  node.ledger.log.contains num

def recordedImpl (node : Node) (num : SeqNum) : Bool :=
  node.ledger.containsQ num

@[csimp] theorem recorded_eq_impl : @recorded = @recordedImpl := by
  funext node num
  exact (ExecutionLedger.containsQ_eq _ _).symm

def recordedCount (node : Node) (_ : Unit) : Nat :=
  node.ledger.log.size

def recordedCountImpl (node : Node) : Unit → Nat :=
  fun () => node.ledger.count.1

@[csimp] theorem recordedCount_eq_impl :
    @recordedCount = @recordedCountImpl := by
  funext node u
  exact node.ledger.count.2.symm

def hi (node : Node) (_ : Unit) : SeqNum :=
  node.ledger.hi

@[noinline] def expectedOf (l : ExecutionLedger.Ledger) : CoreAPI.ExpectedQ :=
  fun src => ExecutionLedger.expected l src

def installedAt {LazySig : Type} (codec : Codec.Bytes Message) (node : Node)
    (input : NodeRuntime.QueryInput LazySig) (wf : Runtime.Message → Bool)
    (d : ExecutionLedger.Decision) (run : Bool)
    (st : Option (SeqNum × Runtime.Message × Runtime.Message)) :
    Option (SeqNum × CoreAPI.ExpectedQ) :=
  let l := (ExecutionLedger.step wf node.params.issuers node.params.period
    node.ledger d run).1
  match st with
  | some (num, cert, state) =>
    if num > l.low &&
        checkStable codec input.sys.verify node.params.size num cert ()
          == some (stateDigest input.sys.hash node num state)
    then
      let li := ExecutionLedger.install l num
        (CheckpointCodec.stateCnts state)
      some (num, expectedOf li)
    else none
  | none => none

def quiet (node : Node) (_ : Unit) : Bool :=
  node.snaps.size == 0

def initial (node : Node) (_ : Unit) : Bool :=
  initLike node

@[inline]
def interfaceHelper {LazySig : Type} (codec : Codec.Bytes Message) (node : Node)
    (input : NodeRuntime.QueryInput LazySig) : LogManagerAPI.Query :=
  { delivered := LogManagerImplementation.delivered node,
    executed := LogManagerImplementation.executed node,
    expected := expectedQ node,
    expectedAfter := expectedAfterQ node,
    progress := LogManagerImplementation.progress node,
    recorded := LogManagerImplementation.recorded node,
    recordedCount := LogManagerImplementation.recordedCount node,
    hi := LogManagerImplementation.hi node,
    low := LogManagerImplementation.low node,
    stableCert := LogManagerImplementation.stableCert node,
    stableState := LogManagerImplementation.stableState node,
    checkCheckpoint :=
      LogManagerImplementation.checkCheckpoint codec node input,
    window := LogManagerImplementation.window node,
    nowStable := LogManagerImplementation.nowStable codec node input,
    progressAfter := progressAfterQ node,
    installedAt := LogManagerImplementation.installedAt codec node input,
    quiet := LogManagerImplementation.quiet node,
    initial := LogManagerImplementation.initial node }

@[inline]
def interface {LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (input : ProgramQuery.Input LazySig) : LogManagerAPI.Query :=
  interfaceHelper codec node (input.atNodes node.params.dir)

abbrev ProgramT (Env LazySig : Type) :=
  ProgramCodec.ProgramT CoreAPI.Parameters Node Env Message
    LogManagerAPI.Context LazySig

def program {Env LazySig : Type} : ProgramT Env LazySig :=
  { init := LogManagerImplementation.init, empty :=
      LogManagerImplementation.empty, handle :=
      LogManagerImplementation.handle }

abbrev ProgramX (Env LazySig : Type) :=
  ProgramBuilder.Leaf CoreAPI.Parameters Node Env Message
    LogManagerAPI.Context LazySig LogManagerAPI.Query

def leafCodec : Codec.Bytes Message :=
  { enc := fun m => CoreImplementation.encodeMessage (CoreSplitCodec.logManagerToOld m),
    dec := fun data =>
      (CoreImplementation.decodeMessage data).bind CoreSplitCodec.logManagerOfOld }

@[inline]
def leaf {Env LazySig : Type} : ProgramX Env LazySig :=
  { pp0 := CoreImplementation.pp0, init :=
      LogManagerImplementation.init, empty := LogManagerImplementation.empty,
      handle := LogManagerImplementation.handle, iface := interface,
    codec := leafCodec }

end LogManagerImplementation
