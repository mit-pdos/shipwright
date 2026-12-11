import Lib4.Pbft3.ParamsQuorum
import Lib4.Pbft3.CoreAPI
import Lib4.Pbft3.ReplicatedLogServiceAPI
import Lib4.Pbft3.CheckpointCodec
import Lib4.Pbft3.ClientValueCodec
import Framework.Link.Spec

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractCore

variable {T Private Message Nonce K : Type}

abbrev Key := CoreAPI.Key

abbrev Counter := CoreAPI.Counter

abbrev Parameters := CoreAPI.PublicParameters

structure Node where
  time : Time
  sent : Time
  held : Dafny.Map Key (ProtocolDefinitions.Value × ViewProof)
  arrivals : List Key
  inflight : Dafny.Map Key SeqNum
  load : Nat
  allocation : Dafny.Map NodeID Nat
  since : Dafny.Map Key Time
  proposed : Finset SeqNum
  fetched : Dafny.Map SeqNum (Nat × ValueCertificate)
  epoch : Nat
  ecert : ViewProof
  suspected : Nat
  top : Nat
  slots : SeqNum
  ledger : ExecutionLedger.Ledger
  scert : Runtime.Message
  sstate : Runtime.Message
  snaps : Dafny.Map SeqNum Runtime.Message
  ckvotes : Dafny.Map SeqNum (Dafny.Map NodeID Runtime.Message)
  answered : Dafny.Map NodeID (SeqNum × Time)
  wm : SeqNum
  wmcert : Runtime.Message
  deriving Inhabited

structure ExtraState (Private : Type) where
  params : Parameters
  priv : Private
  clocks : Dafny.Map NodeID Time
  learn : NodeID × Nat × ViewProof → Option Time
  ckreach : NodeID × NodeID × SeqNum → Option Time
  fetchreach : NodeID × NodeID × SeqNum → Option Time
  decreach : NodeID × SeqNum × Nat × ValueCertificate → Option Time
  stablereach : NodeID × SeqNum → Option Time
  ckcast : SeqNum → Option (Dafny.Map NodeID Runtime.Message)

abbrev State (Private : Type) :=
    ProofBuilder.AbstractState (ExtraState Private) Node

structure ExtraTransition (Private : Type) where
  priv : Private
  learn : NodeID × Nat × ViewProof → Option Time
  ckreach : NodeID × NodeID × SeqNum → Option Time
  fetchreach : NodeID × NodeID × SeqNum → Option Time
  decreach : NodeID × SeqNum × Nat × ValueCertificate → Option Time
  stablereach : NodeID × SeqNum → Option Time

abbrev Transition (Private Nonce : Type) :=
  AbstractNetwork.Transition CoreAPI.Context Nonce
    (ExtraTransition Private)

abbrev sig (PC Private M : Type) :
    ProofBuilder.Sig CoreAPI.Parameters PC M where
  ExtraState := ExtraState Private
  ExtraTransition := ExtraTransition Private
  Node := Node
  Context := CoreAPI.Context
  Query := CoreAPI.Query
  Task := Empty
  Pub := Parameters
  toPublic := (·.toPublicParameters)
  paramsOf := (·.params)

structure PrivateCall (Private : Type) where
  relay : Runtime.Message → Option ViewProof
  epochcert : Runtime.Message → Option (Nat × ViewProof)
  fetch : Runtime.Message → Option (NodeID × SeqNum)
  decision : Runtime.Message → Option (SeqNum × Nat × ValueCertificate)
  ckvote : Private → Runtime.Message → List Signature →
    Option (NodeID × SeqNum × Runtime.Message)
  ckcheck : Private → SeqNum → Runtime.Message → Option Runtime.Message
  stablemsg : Runtime.Message →
    Option (SeqNum × Runtime.Message × Runtime.Message)
  nowstable : Private → NodeID → Event →
    Option (SeqNum × Runtime.Message × Runtime.Message)

def allocation (node : Node) (src : NodeID) : Nat :=
  if h : src ∈ node.allocation then node.allocation.get src h else 0

def initNode : Node :=
  { time := 0, sent := 0,
    held := Dafny.Map.empty, arrivals := [], inflight :=
      Dafny.Map.empty, load := 0,
    allocation := Dafny.Map.empty,
    since := Dafny.Map.empty, proposed := ∅, fetched :=
      Dafny.Map.empty, epoch := 0,
    ecert := ByteArray.empty, suspected := 0, top := 0, slots := 0,
    ledger := ExecutionLedger.init, scert := ByteArray.empty, sstate :=
      ByteArray.empty,
    snaps := Dafny.Map.empty, ckvotes := Dafny.Map.empty,
    answered := Dafny.Map.empty, wm := 0, wmcert := ByteArray.empty }

def InitNodes (nodes : List (Option Node)) : Prop :=
  ∀ id node, HonestNode nodes id node → node = initNode

abbrev seqHonest (nodes : List (Option T)) : Partition.T :=
  EnumeratedNetwork.honestNodes nodes

def Init (st : State Private) : Prop :=
  InitNodes st.nodes ∧
  st.extra.clocks = Dafny.Map.empty ∧
  st.extra.learn = (fun _ => none) ∧
  st.extra.ckreach = (fun _ => none) ∧
  st.extra.fetchreach = (fun _ => none) ∧
  st.extra.decreach = (fun _ => none) ∧
  st.extra.stablereach = (fun _ => none) ∧
  (∀ h : SeqNum, ∃ hm : Dafny.IMap.Mem st.extra.ckcast h,
    Dafny.IMap.get st.extra.ckcast h hm = Dafny.Map.empty)

def Clocked (node : Node) : Prop :=
  node.held.size > 0 ∨ node.snaps.size > 0

def ClocksOk (st : State Private) : Prop :=
  ∀ id node, HonestNode st.nodes id node →
    ∃ h : id ∈ st.extra.clocks, st.time ≤ st.extra.clocks.get id h + st.delay

def DeadlinesOk (st : State Private) : Prop :=
  (∀ k, ∀ h : Dafny.IMap.Mem st.extra.learn k, st.time ≤ Dafny.IMap.get
      st.extra.learn k h) ∧
  (∀ k, ∀ h : Dafny.IMap.Mem st.extra.ckreach k,
    st.time ≤ Dafny.IMap.get st.extra.ckreach k h) ∧
  (∀ k, ∀ h : Dafny.IMap.Mem st.extra.fetchreach k,
    st.time ≤ Dafny.IMap.get st.extra.fetchreach k h) ∧
  (∀ k, ∀ h : Dafny.IMap.Mem st.extra.decreach k,
    st.time ≤ Dafny.IMap.get st.extra.decreach k h) ∧
  (∀ k, ∀ h : Dafny.IMap.Mem st.extra.stablereach k,
    st.time ≤ Dafny.IMap.get st.extra.stablereach k h)

def TickOk (st : State Private) : Prop :=
  st.stable = true → ClocksOk st ∧ DeadlinesOk st

def clockAt (st : State Private) (id : NodeID) : Time :=
  if h : id ∈ st.extra.clocks then st.extra.clocks.get id h else 0

def releaseKey (node : Node) (key : Key) : Node :=
  if key ∈ node.held then
    { node with
      held := node.held.erase key,
      arrivals := CoreAPI.remove node.arrivals key,
      inflight := node.inflight.erase key,
      since := node.since.erase key,
      load := if node.load > 0 then node.load - 1 else 0,
      allocation := node.allocation.insert key.1
        (if AbstractCore.allocation node key.1 >
            0 then AbstractCore.allocation node key.1 - 1 else 0) }
  else
    node

def release (node : Node) (keys : List Key) : Node :=
  if h : keys.length = 0 then
    node
  else
    release (releaseKey node (keys[0]'(by omega))) (keys.drop 1)
termination_by keys.length
decreasing_by simp; omega

def unflight (node : Node) (slot : SeqNum) (keys : List Key) : Node :=
  { node with
    inflight := node.inflight.filter
      (fun k => !(node.inflight.get! k == slot && !keys.contains k)) }

def mark (node : Node) (marks : List (SeqNum × Option Key)) : Node :=
  if h : marks.length = 0 then
    node
  else
    let (slot, okey) := marks[0]'(by omega)
    let node1 := { node with
      proposed := node.proposed ∪ {slot},
      slots := if slot + 1 > node.slots then slot + 1 else node.slots }
    let node2 :=
      match okey with
      | some k => if k ∈ node1.held then { node1 with inflight :=
                                                       node1.inflight.insert k
                                                       slot }
        else node1
      | none => node1
    mark node2 (marks.drop 1)
termination_by marks.length
decreasing_by all_goals (simp; omega)

def offered (pcall : PrivateCall Private) (ctx : CoreAPI.Context) (evt : Event) :
    Option CoreAPI.Candidate :=
  match evt with
  | .interrupt => ctx.incoming ()
  | .message msg _ =>
    match pcall.relay msg with
    | some p => ctx.readRequest p
    | none => none
  | .timeout _ => none

def AdmitOk (params : Parameters) (node : Node) (size : NodeID)
    (expected : CoreAPI.ExpectedQ) (wellformed : Runtime.Message → Bool)
    (oc : Option CoreAPI.Candidate) : Prop :=
  match oc with
  | some c =>
    c.key.1 < size ∧
    c.key ∉ node.held ∧
    c.key.2 ≥ expected c.key.1 ∧
    wellformed (ClientValueCodec.decode c.val).pay = true ∧
    node.load < params.capacity ∧
    allocation node c.key.1 < params.allotment ∧
    c.ok () = true
  | none => False

noncomputable def admit_ (params : Parameters) (node : Node) (size : NodeID)
    (expected : CoreAPI.ExpectedQ) (wellformed : Runtime.Message → Bool)
    (oc : Option CoreAPI.Candidate) (now : Time) : Node :=
  if AdmitOk params node size expected wellformed oc then
    match oc with
    | some c =>
      { node with
        held := node.held.insert c.key (c.val, c.proof),
        arrivals := node.arrivals ++ [c.key],
        since := node.since.insert c.key now,
        load := node.load + 1,
        allocation := node.allocation.insert c.key.1
            (AbstractCore.allocation node c.key.1 + 1) }
    | none => node
  else
    node

def bound (node : Node) (params : Parameters) (size : NodeID) : Time :=
  ProtocolDefinitions.duration params.vduration size node.epoch

def Overdue (node : Node) (params : Parameters) (size : NodeID)
    (expected : CoreAPI.ExpectedQ) (time : Time) : Prop :=
  ∃ key : Key, ∃ h : key ∈ node.held ∧ key ∈ node.since,
    key.2 = expected key.1 ∧
    node.since.get key h.2 + AbstractCore.bound node params size < time

noncomputable def suspect (node : Node) (params : Parameters) (size : NodeID)
    (expected : CoreAPI.ExpectedQ) (time : Time) : Node :=
  if Overdue node params size expected time ∧
    node.epoch + 1 > node.suspected then
    { node with suspected := node.epoch + 1 }
  else
    node

def adopt (node : Node) (cert : Option (Nat × ViewProof)) (now : Time) : Node :=
  match cert with
  | some c =>
    if c.1 > node.epoch then
      { node with
        epoch := c.1, ecert := c.2,
        top := if c.1 > node.top then c.1 else node.top,
        proposed := ∅,
        inflight := Dafny.Map.empty,
        since := node.since.mapValues (fun _ _ => now) }
    else
      node
  | none => node

def track (node : Node) (entered : Option (SeqNum × Nat))
    (voting : Option Nat) : Node :=
  let node1 :=
    match entered with
    | some e =>
      { node with
        top := if e.2 > node.top then e.2 else node.top,
        slots := if e.1 + 1 > node.slots then e.1 + 1 else node.slots }
    | none => node
  match voting with
  | some v => if v > node1.top then { node1 with top := v } else node1
  | none => node1

def raise (node : Node) (c : Option (SeqNum × Runtime.Message)) : Node :=
  match c with
  | some (k, cert) => if k > node.wm then { node with wm := k, wmcert := cert } else node
  | none => node

def LearnOk (pcall : PrivateCall Private) (node : Node)
    (tr : Transition Private Nonce) (evt : Event) : Prop :=
  match tr.base with
  | .local_ _ ctx _ =>
    match evt with
    | .message msg _ =>
      let c := pcall.epochcert msg
      c.isSome = true ∧
      c.get!.1 > node.epoch ∧
      ctx.checkEpoch c.get!.1 c.get!.2 () = true
    | _ => False
  | .global _ => False

noncomputable def learn (pcall : PrivateCall Private) (node : Node)
    (tr : Transition Private Nonce) (evt : Event) (now : Time) : Node :=
  if LearnOk pcall node tr evt then
    match evt with
    | .message msg _ => adopt node (pcall.epochcert msg) now
    | _ => node
  else
    node

def store (node : Node) (fetched : Option (SeqNum × Nat ×
        ValueCertificate)) : Node :=
  match fetched with
  | some f =>
    if f.1 ≥ node.ledger.low ∧ f.1 ∉ node.fetched then
      { node with fetched := node.fetched.insert f.1 (f.2.1, f.2.2) }
    else
      node
  | none => node

def keepAnswer (pcall : PrivateCall Private) (node : Node)
    (size : NodeID) (tr : Transition Private Nonce) (evt : Event) : Node :=
  match tr.base with
  | .local_ _ ctx _ =>
    let f := match evt with
      | .message msg _ => pcall.fetch msg
      | _ => none
    match f with
    | some fv =>
      if fv.1 < size ∧ fv.2 ≥ node.ledger.low ∧ fv.2 ∉ node.fetched ∧
          (ctx.decisionOf fv.2).isSome = true then
        { node with fetched := node.fetched.insert fv.2
                     (ctx.decisionOf fv.2).get! }
      else
        node
    | none => node
  | .global _ => node

def MayAnswer (node : Node) (params : Parameters) (dest : NodeID)
    (now : Time) : Prop :=
  dest ∉ node.answered ∨ (node.answered.get! dest).1 < node.ledger.low ∨
    (node.answered.get! dest).2 + params.duration < now

def staleAsker (pcall : PrivateCall Private) (priv : Private)
    (size : NodeID) (node : Node) (id : NodeID) (evt : Event) : Option NodeID :=
  match evt with
  | .message msg sigs =>
    let f := pcall.fetch msg
    let v := pcall.ckvote priv msg sigs
    if f.isSome = true ∧ f.get!.1 < size ∧ f.get!.2 < node.ledger.low then
      some f.get!.1
    else if v.isSome = true ∧ node.ledger.low > 0 ∧ v.get!.1 < size ∧
          v.get!.1 ≠ id ∧
        0 < v.get!.2.1 ∧ v.get!.2.1 ≤ node.ledger.low then
      some v.get!.1
    else
      none
  | _ => none

noncomputable def answered (pcall : PrivateCall Private) (priv : Private)
    (params : Parameters) (size : NodeID) (node : Node)
    (id : NodeID) (evt : Event) (now : Time) :
    Dafny.Map NodeID (SeqNum × Time) :=
  let a := staleAsker pcall priv size node id evt
  match a with
  | some av =>
    if MayAnswer node params av
        now then node.answered.insert av (node.ledger.low, now)
    else node.answered
  | none => node.answered

noncomputable def agreeing (st : State Private)
    (votes : Dafny.Map NodeID Runtime.Message) (w : NodeID) : Finset NodeID :=
  votes.keys.filter (fun v =>
    (∃ node, HonestNode st.nodes v node) ∧ votes.get! v = votes.get! w)

def votes (node : Node) (num : SeqNum) : Dafny.Map NodeID Runtime.Message :=
  if h : num ∈ node.ckvotes then node.ckvotes.get num h else Dafny.Map.empty

def countedVote (pcall : PrivateCall Private) (priv : Private)
    (params : Parameters) (size : NodeID) (node : Node) (evt : Event) :
    Option (NodeID × SeqNum × Runtime.Message) :=
  match evt with
  | .message msg sigs =>
    let v := pcall.ckvote priv msg sigs
    if v.isSome = true ∧ v.get!.1 < size ∧ node.ledger.low < v.get!.2.1 ∧
        v.get!.2.1 ≤ node.ledger.low + params.window ∧
        params.period > 0 ∧ v.get!.2.1 % params.period = 0 ∧
          v.get!.1 ∉ votes node v.get!.2.1
    then v else none
  | _ => none

def count (pcall : PrivateCall Private) (priv : Private)
    (params : Parameters) (size : NodeID) (node : Node) (evt : Event) : Node :=
  let v := countedVote pcall priv params size node evt
  match v with
  | some vv =>
    { node with ckvotes := node.ckvotes.insert vv.2.1
                 ((votes node vv.2.1).insert vv.1 vv.2.2) }
  | none => node

def snapshot (params : Parameters) (size : NodeID)
    (before : ExecutionLedger.Ledger) (node : Node)
    (tr : Transition Private Nonce) : Node :=
  match tr.base with
  | .local_ _ ctx _ =>
    if ExecutionLedger.reaches before node.ledger params.period = true ∧
        node.ledger.exec > node.ledger.low then
      { node with
        snaps := node.snaps.insert node.ledger.exec (CheckpointCodec.encodeState
            { cnts := ExecutionLedger.counters node.ledger size, snapshot :=
                ctx.snapshot () }) }
    else
      node
  | .global _ => node

def staleKeys (keys : List Key) (l : ExecutionLedger.Ledger) : List Key :=
  if h : keys.length = 0 then
    []
  else
    (if (keys[0]'(by omega)).2 < ExecutionLedger.expected l
      (keys[0]'(by omega)).1
      then [keys[0]'(by omega)] else []) ++ staleKeys (keys.drop 1) l
termination_by keys.length
decreasing_by simp; omega

def stabilize (pcall : PrivateCall Private) (priv : Private) (node : Node)
    (stable : Option (SeqNum × Runtime.Message × Runtime.Message)) : Node :=
  match stable with
  | some sv =>
    if sv.1 > node.ledger.low ∧ pcall.ckcheck priv sv.1 sv.2.1 =
        some sv.2.2 then
      let num := sv.1
      let cert := sv.2.1
      let state := sv.2.2
      let st := CheckpointCodec.decodeState state
      let ledger := ExecutionLedger.install node.ledger num st.cnts
      let node1 :=
        { node with
          ledger := ledger,
          scert := cert,
          sstate := state,
          proposed := node.proposed.filter (fun n => n ≥ num),
          inflight := node.inflight.filter
              (fun k => decide (node.inflight.get! k ≥ num)),
          fetched := node.fetched.filter (fun n => decide (n ≥ num)),
          snaps := node.snaps.filter (fun n => decide (n > num)),
          ckvotes := node.ckvotes.filter (fun n => decide (n > num)) }
      release node1 (staleKeys node.arrivals ledger)
    else
      node
  | none => node

def TimeoutOk (node : Node) (time : Time)
    (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ _ _ (.timeout ltime) =>
    node.time < ltime ∧
    ltime ≤ time
  | _ => False

noncomputable def nextNodeLocal (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) (node : Node) : Node :=
  match tr.base with
  | .local_ dest ctx l =>
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    let params := st.extra.params
    let id := dest
    let expected := ctx.expected

    match l with
    | .timeout ltime =>
      if ¬ (Clocked node ∨ (ctx.behind = true ∧ node ≠ initNode)) ∨
          ltime > st.time then
        node
      else
        let time := if ltime > node.time then ltime else node.time
        let node1 := suspect node params st.nodes.length expected time
        let due : Bool := decide (node.sent + params.duration < time)
        { node1 with time := time, sent := if due then time else node.sent }
    | _ =>
      let c := clockAt st id
      let t0 := if c > node.time then c else node.time
      let now := if t0 > st.time then st.time else t0
      let node0 :=
          store (adopt node (ctx.newCertificate) now) (ctx.fetched)
      let node1 := release node0 (ctx.executed)
      let d := ctx.decided
      let node2 := match d with
        | some dv => unflight node1 dv.1 dv.2
        | none => node1
      let node2a := admit_ params node2 st.extra.params.issuers expected ctx.wellformed
          (offered pcall ctx evt) now
      let node3 :=
        match l with
        | .interrupt => node2a
        | _ =>
          count pcall st.extra.priv params st.nodes.length (keepAnswer pcall
              (learn pcall node2a tr evt now)
              st.nodes.length tr evt)
            evt
      let node4 :=
          raise (track (mark node3 (ctx.proposed)) (ctx.entered) (ctx.voting))
            (ctx.certified)
      let ledger :=
        (ExecutionLedger.step ctx.wellformed st.extra.params.issuers params.period
        node.ledger (ctx.record) (ctx.run)).1
      let node5 :=
          { node4 with ledger := ledger }
      let node6 := stabilize pcall st.extra.priv
        (snapshot params st.extra.params.issuers node.ledger node5 tr) (ctx.stable)
      { node6 with
        answered := AbstractCore.answered pcall st.extra.priv params
            st.nodes.length node id evt now }
  | .global _ => node

noncomputable def nextNode (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) (id : NodeID)
    (node : Node) : Node :=
  match tr.base with
  | .local_ dest _ _ =>
    if id = dest then
      nextNodeLocal pcall crypto codec st tr node
    else
      node
  | .global _ => node

def CheckpointMonotonic (pcall : PrivateCall Private) (priv : Private)
    (priv' : Private) : Prop :=
  (∀ (num : SeqNum) (cert : Runtime.Message),
    (pcall.ckcheck priv num cert).isSome = true →
      pcall.ckcheck priv' num cert = pcall.ckcheck priv num cert) ∧
  (∀ (msg : Runtime.Message) (sigs : List Signature),
    (pcall.ckvote priv msg sigs).isSome = true →
      pcall.ckvote priv' msg sigs = pcall.ckvote priv msg sigs)

def castAt (params : Parameters) (size : NodeID) (node : Node)
    (tr : Transition Private Nonce) : Option (SeqNum × Runtime.Message) :=
  match tr.base with
  | .local_ _ ctx l =>
    match l with
    | .timeout _ => none
    | _ =>
      let ledger :=
        (ExecutionLedger.step ctx.wellformed size params.period node.ledger
        (ctx.record) (ctx.run)).1
      if ExecutionLedger.reaches node.ledger ledger params.period = true ∧
          ledger.exec > ledger.low then
        some (ledger.exec, CheckpointCodec.encodeState
          { cnts := ExecutionLedger.counters ledger size, snapshot :=
              ctx.snapshot () })
      else
        none
  | .global _ => none

def nextCkcast (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) : SeqNum →
      Option (Dafny.Map NodeID Runtime.Message) :=
  match tr.base with
  | .local_ dest _ _ =>
    let node := st.nodes[dest]!.get!
    let c := castAt st.extra.params st.extra.params.issuers node tr
    Dafny.IMap.ofPred (fun _ => True) (fun h =>
      let casts :=
        if hm : Dafny.IMap.Mem st.extra.ckcast h then Dafny.IMap.get
                                                       st.extra.ckcast h hm
        else Dafny.Map.empty
      match c with
      | some cv => if cv.1 = h then casts.insert dest cv.2 else casts
      | none => casts)
  | .global _ => st.extra.ckcast

def nextClocks (st : State Private)
    (tr : Transition Private Nonce) : Dafny.Map NodeID Time :=
  match tr.base with
  | .local_ dest _ (.timeout ltime) =>
    if ltime ≤ st.time ∧ (dest ∉ st.extra.clocks ∨ ∃ h : dest ∈ st.extra.clocks,
            ltime > st.extra.clocks.get dest h)
    then
      st.extra.clocks.insert dest ltime
    else
      st.extra.clocks
  | _ => st.extra.clocks

def TicksDue (st : State Private) (tr : Transition Private Nonce)
    (node : Node) : Prop :=
  match tr.base with
  | .local_ _ ctx (.timeout ltime) =>
    (Clocked node ∨ (ctx.behind = true ∧ node ≠ initNode)) ∧
    ltime ≤ st.time ∧
    node.sent + st.extra.params.duration <
        (if ltime > node.time then ltime else node.time)
  | _ => False

def Gossips (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) (e : Nat)
    (c : ViewProof) : Prop :=
  match tr.base with
  | .local_ dest _ l =>
    let node := st.nodes[dest]!.get!
    let node' := nextNodeLocal pcall crypto codec st tr node
    e = node'.epoch ∧
    c = node'.ecert ∧
    ((¬ (match l with | .timeout _ => True | _ => False) ∧
      node'.epoch > node.epoch) ∨
      (TicksDue st tr node ∧ node.epoch > 0 ∧ node.held.size > 0))
  | .global _ => False

noncomputable def learnAt
    (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce)
    (k : NodeID × Nat × ViewProof) : Option Time :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  let prev :=
    if h : Dafny.IMap.Mem st.extra.learn k then some (Dafny.IMap.get
                                                 st.extra.learn k h)
    else none
  if ¬ ∃ node, HonestNode st.nodes k.1 node then
    none
  else if
        (match tr.base with | .local_ dest _ _ => dest =
                             k.1 | .global _ => False) ∧
      (match evt with
        | .message msg _ => pcall.epochcert msg = some (k.2.1, k.2.2)
        | _ => False) then
    if h : Dafny.IMap.Mem tr.abs.learn k then
      if st.time ≤ Dafny.IMap.get tr.abs.learn k h + 1 ∧
          Dafny.IMap.get tr.abs.learn k h ≤ st.time + st.delay
      then some (Dafny.IMap.get tr.abs.learn k h) else none
    else
      none
  else if st.stable = true ∧ Gossips pcall crypto codec st tr k.2.1 k.2.2 then
    let t := st.time + st.delay
    some (if prev.isSome = true ∧ prev.get! < t then prev.get! else t)
  else
    prev

noncomputable def nextLearn
    (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) :
    NodeID × Nat × ViewProof → Option Time :=
  Dafny.IMap.ofPred
    (fun k => (learnAt pcall crypto codec st tr k).isSome = true)
    (fun k => (learnAt pcall crypto codec st tr k).get!)

def stepNow (st : State Private) (id : NodeID) (node : Node) : Time :=
  let c := clockAt st id
  let t0 := if c > node.time then c else node.time
  if t0 > st.time then st.time else t0

def SendsVote (st : State Private) (tr : Transition Private Nonce)
    (k : NodeID × NodeID × SeqNum) : Prop :=
  match tr.base with
  | .local_ dest _ _ =>
    let node := st.nodes[dest]!.get!
    let c := castAt st.extra.params st.extra.params.issuers node tr
    k.1 = dest ∧
    ((c.isSome = true ∧ c.get!.1 = k.2.2) ∨
      (TicksDue st tr node ∧ k.2.2 ∈ node.snaps ∧ node.ledger.low < k.2.2 ∧
        k.2.2 ≤ node.ledger.exec))
  | .global _ => False

def DeliversVote (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) (k : NodeID × NodeID × SeqNum) : Prop :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  match tr.base with
  | .local_ dest _ _ =>
    dest = k.2.1 ∧
    match evt with
    | .message msg sigs =>
      let v := pcall.ckvote st.extra.priv msg sigs
      v.isSome = true ∧ v.get!.1 = k.1 ∧ v.get!.2.1 = k.2.2
    | _ => False
  | .global _ => False

noncomputable def ckreachAt
    (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce)
    (k : NodeID × NodeID × SeqNum) : Option Time :=
  let prev :=
    if h : Dafny.IMap.Mem st.extra.ckreach k then some (Dafny.IMap.get
                                                   st.extra.ckreach k h)
    else none
  if ¬ ∃ node, HonestNode st.nodes k.2.1 node then
    none
  else if DeliversVote pcall crypto st tr k then
    CoreAPI.witnessed tr.abs.ckreach k st.time st.delay
  else if st.stable = true ∧ SendsVote st tr k then
    some (CoreAPI.rearm prev (st.time + st.delay))
  else
    prev

noncomputable def nextCkreach
    (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) :
    NodeID × NodeID × SeqNum → Option Time :=
  Dafny.IMap.ofPred
    (fun k => (ckreachAt pcall crypto codec st tr k).isSome = true)
    (fun k => (ckreachAt pcall crypto codec st tr k).get!)

def voterAsked (pcall : PrivateCall Private) (priv : Private)
    (params : Parameters) (size : NodeID) (node : Node)
    (id : NodeID) (evt : Event) : Option NodeID :=
  match evt with
  | .message msg sigs =>
    let v := pcall.ckvote priv msg sigs
    if v.isSome = true ∧ v.get!.1 < size ∧ v.get!.1 ≠ id ∧
        v.get!.2.1 > node.ledger.exec ∧ (v.get!.1 ∈ votes node v.get!.2.1 ∨
            v.get!.2.1 > node.ledger.low + params.window)
    then some v.get!.1 else none
  | _ => none

def SendsFetch (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) (k : NodeID × NodeID × SeqNum) : Prop :=
  match tr.base with
  | .local_ dest ctx _ =>
    let id := dest
    let node := st.nodes[id]!.get!
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    k.1 = id ∧
    k.2.2 = ctx.base ∧
    ((TicksDue st tr node ∧ (ctx.behind = true ∨ node.held.size > 0)) ∨
      voterAsked pcall st.extra.priv st.extra.params st.nodes.length node id
        evt = some k.2.1)
  | .global _ => False

noncomputable def fetchreachAt
    (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce)
    (k : NodeID × NodeID × SeqNum) : Option Time :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  let prev :=
    if h : Dafny.IMap.Mem st.extra.fetchreach k then
      some (Dafny.IMap.get st.extra.fetchreach k h)
    else none
  if ¬ ∃ node, HonestNode st.nodes k.2.1 node then
    none
  else if
        (match tr.base with | .local_ dest _ _ => dest =
                             k.2.1 | .global _ => False) ∧
      (match evt with
        | .message msg _ => pcall.fetch msg = some (k.1, k.2.2)
        | _ => False) then
    CoreAPI.witnessed tr.abs.fetchreach k st.time st.delay
  else if st.stable = true ∧ SendsFetch pcall crypto st tr k then
    some (CoreAPI.rearm prev (st.time + st.delay))
  else
    prev

noncomputable def nextFetchreach
    (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) :
    NodeID × NodeID × SeqNum → Option Time :=
  Dafny.IMap.ofPred
    (fun k => (fetchreachAt pcall crypto codec st tr k).isSome = true)
    (fun k => (fetchreachAt pcall crypto codec st tr k).get!)

def answeredDecision (st : State Private) (tr : Transition Private Nonce)
    (num : SeqNum) : Option (Nat × ValueCertificate) :=
  match tr.base with
  | .local_ dest ctx _ =>
    let kept := (store (st.nodes[dest]!.get!) (ctx.fetched)).fetched
    if h : num ∈ kept then some (kept.get num h) else ctx.decisionOf num
  | .global _ => none

def SendsDecision (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) (k : NodeID × SeqNum × Nat ×
      ValueCertificate) : Prop :=
  match tr.base with
  | .local_ dest _ _ =>
    let node := st.nodes[dest]!.get!
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    match evt with
    | .message msg _ =>
      pcall.fetch msg = some (k.1, k.2.1) ∧
      k.1 < st.nodes.length ∧
      k.2.1 ≥ node.ledger.low ∧
      answeredDecision st tr k.2.1 = some (k.2.2.1, k.2.2.2)
    | _ => False
  | .global _ => False

noncomputable def decreachAt
    (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce)
    (k : NodeID × SeqNum × Nat × ValueCertificate) : Option Time :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  let prev :=
    if h : Dafny.IMap.Mem st.extra.decreach k then some (Dafny.IMap.get
                                                    st.extra.decreach k h)
    else none
  if ¬ ∃ node, HonestNode st.nodes k.1 node then
    none
  else if
        (match tr.base with | .local_ dest _ _ => dest =
                             k.1 | .global _ => False) ∧
      (match evt with
        | .message msg _ => pcall.decision msg = some (k.2.1, k.2.2.1, k.2.2.2)
        | _ => False) then
    CoreAPI.witnessed tr.abs.decreach k st.time st.delay
  else if st.stable = true ∧ SendsDecision pcall crypto st tr k then
    some (CoreAPI.rearm prev (st.time + st.delay))
  else
    prev

noncomputable def nextDecreach
    (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) :
    NodeID × SeqNum × Nat × ValueCertificate → Option Time :=
  Dafny.IMap.ofPred
    (fun k => (decreachAt pcall crypto codec st tr k).isSome = true)
    (fun k => (decreachAt pcall crypto codec st tr k).get!)

def HeldState (node : Node) (num : SeqNum) (s : Runtime.Message) : Prop :=
  (num = node.ledger.low ∧ s = node.sstate) ∨
    (∃ h : num ∈ node.snaps, node.snaps.get num h = s)

noncomputable def heldOrEmpty (node : Node) (num : SeqNum)
    (s : Runtime.Message) : Runtime.Message :=
  if HeldState node num s then s else ByteArray.empty

noncomputable def ckAt (pcall : PrivateCall Private) (priv : Private)
    (node : Node) (num : SeqNum) (cert : Runtime.Message) :
    Option Runtime.Message :=
  (pcall.ckcheck priv num cert).map (heldOrEmpty node num)

def StableUsable (pcall : PrivateCall Private) (priv : Private) (node : Node)
    (s : SeqNum × Runtime.Message × Runtime.Message) : Prop :=
  ∃ v, pcall.ckcheck priv s.1 s.2.1 = some v ∧
    (s.2.2 = v ∨ (s.2.2 = ByteArray.empty ∧ HeldState node s.1 v))

def StableDelivered (pcall : PrivateCall Private) (priv : Private)
    (node : Node) (s : SeqNum × Runtime.Message × Runtime.Message) : Prop :=
  ∃ v, pcall.ckcheck priv s.1 s.2.1 = some v ∧
    (s.2.2 = v ∨ (s.2.2 = ByteArray.empty ∧
      (s.1 ≤ node.ledger.low ∨ s.1 ∈ node.snaps)))

def HeldCasts (st : State Private) (id : NodeID) (node : Node) : Prop :=
  (∀ n, n ∈ node.snaps → node.ledger.low < n ∧ n ≤ node.ledger.exec) ∧
  (∀ n, node.ledger.low < n →
    (∃ hm : Dafny.IMap.Mem st.extra.ckcast n,
      id ∈ Dafny.IMap.get st.extra.ckcast n hm) → n ∈ node.snaps) ∧
  (∀ n (hn : n ∈ node.snaps), ∃ hm : Dafny.IMap.Mem st.extra.ckcast n,
    ∃ hh : id ∈ Dafny.IMap.get st.extra.ckcast n hm,
      (Dafny.IMap.get st.extra.ckcast n hm).get id hh = node.snaps.get n hn)

def SendsStableAns (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) (k : NodeID × SeqNum) : Prop :=
  match tr.base with
  | .local_ dest _ _ =>
    let id := dest
    let node := st.nodes[id]!.get!
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    staleAsker pcall st.extra.priv st.nodes.length node id evt = some k.1 ∧
    MayAnswer node st.extra.params k.1 (stepNow st id node) ∧
    k.2 = node.ledger.low
  | .global _ => False

def certVoters (cert : Runtime.Message) : Finset NodeID :=
  (CheckpointCodec.decodeRecords cert).elim ∅ CheckpointCodec.voters

noncomputable def nudgeDests (id : NodeID) (node : Node) (num : SeqNum)
    (cert : Runtime.Message) : Finset NodeID :=
  (certVoters cert).filter (· ≠ id) ∪ (if num ∈ node.snaps then {id} else ∅)

def SendsNudge (pcall : PrivateCall Private) (st : State Private)
    (tr : Transition Private Nonce) (k : NodeID × SeqNum) : Prop :=
  match tr.base with
  | .local_ dest _ _ =>
    let node := st.nodes[dest]!.get!
    TicksDue st tr node ∧ node.ledger.low < node.wm ∧
    (pcall.ckcheck st.extra.priv node.wm node.wmcert).isSome = true ∧
    k.1 ∈ nudgeDests dest node node.wm node.wmcert ∧ k.2 = node.wm
  | .global _ => False

def SendsStable (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) (k : NodeID × SeqNum) : Prop :=
  SendsStableAns pcall crypto st tr k ∨ SendsNudge pcall st tr k

noncomputable def stablereachAt
    (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce)
    (k : NodeID × SeqNum) : Option Time :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  let prev :=
    if h : Dafny.IMap.Mem st.extra.stablereach k then
      some (Dafny.IMap.get st.extra.stablereach k h)
    else none
  let s := match evt with
    | .message msg _ => pcall.stablemsg msg
    | _ => none
  if ¬ ∃ node, HonestNode st.nodes k.1 node then
    none
  else if
        (match tr.base with | .local_ dest _ _ => dest =
                             k.1 | .global _ => False) ∧
      s.isSome = true ∧ s.get!.1 ≥ k.2 ∧
      StableDelivered pcall st.extra.priv st.nodes[k.1]!.get! s.get! then
    CoreAPI.witnessed tr.abs.stablereach k st.time st.delay
  else if st.stable = true ∧ SendsStable pcall crypto st tr k then
    some (CoreAPI.rearm prev (st.time + st.delay))
  else
    prev

noncomputable def nextStablereach
    (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) :
    NodeID × SeqNum → Option Time :=
  Dafny.IMap.ofPred
    (fun k => (stablereachAt pcall crypto codec st tr k).isSome = true)
    (fun k => (stablereachAt pcall crypto codec st tr k).get!)

noncomputable def nextBase (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) : ExtraState Private :=
  match tr.base with
  | .global _ => st.extra
  | .local_ dest _ _ =>
    if ¬ ∃ node, HonestNode st.nodes dest node then
      st.extra
    else
      let priv :=
        if CheckpointMonotonic pcall st.extra.priv tr.abs.priv
        then tr.abs.priv else st.extra.priv
      { st.extra with
        priv := priv,
        clocks := nextClocks st tr,
        learn := nextLearn pcall crypto codec st tr,
        ckreach := nextCkreach pcall crypto codec st tr,
        fetchreach := nextFetchreach pcall crypto codec st tr,
        decreach := nextDecreach pcall crypto codec st tr,
        stablereach := nextStablereach pcall crypto codec st tr,
        ckcast := nextCkcast pcall crypto codec st tr }

def firstProposable (node : Node) (expected : CoreAPI.ExpectedQ)
    (i : Nat) : Option (ProtocolDefinitions.Value × ViewProof × Key) :=
  if h : i ≥ node.arrivals.length then
    none
  else
    let key := node.arrivals[i]'(by omega)
    if hk : key ∈ node.held ∧ key ∉ node.inflight ∧ key.2 = expected key.1 then
      some ((node.held.get key hk.1).1, (node.held.get key hk.1).2, key)
    else
      firstProposable node expected (i+1)
termination_by node.arrivals.length - i

def proposables (node : Node) (expected : CoreAPI.ExpectedQ)
    (i : Nat) : List (ProtocolDefinitions.Value × ViewProof × Key) :=
  if h : i ≥ node.arrivals.length then
    []
  else
    let key := node.arrivals[i]'(by omega)
    if hk : key ∈ node.held ∧ key ∉ node.inflight ∧ key.2 = expected key.1 then
      ((node.held.get key hk.1).1, (node.held.get key hk.1).2, key) ::
        proposables node expected (i+1)
    else
      proposables node expected (i+1)
termination_by node.arrivals.length - i

noncomputable def admitting (params : Parameters) (node : Node) (size : NodeID)
    (expected : CoreAPI.ExpectedQ) (wellformed : Runtime.Message → Bool)
    (oc : Option CoreAPI.Candidate) :
    Option (ProtocolDefinitions.Value × ViewProof × Key) :=
  if AdmitOk params node size expected wellformed oc then
    match oc with
    | some c =>
      if c.key.2 = expected c.key.1 then some (c.val, c.proof, c.key) else none
    | none => none
  else
    none

def WokenAt (node : Node) (slot : SeqNum) : Prop :=
  slot ∈ node.proposed

def LedgerQueryValid (size : NodeID) (period : SeqNum)
    (query : CoreAPI.Query) (l : ExecutionLedger.Ledger) : Prop :=
  (∀ (wf : Runtime.Message → Bool) (d : ExecutionLedger.Decision),
    query.delivered wf d = (ExecutionLedger.step wf size period l d true).2.1) ∧
  (∀ (wf : Runtime.Message → Bool) (d : ExecutionLedger.Decision),
    query.executed wf d = (ExecutionLedger.step wf size period l d true).2.2) ∧
  (∀ src : NodeID, query.expected src = ExecutionLedger.expected l src) ∧
  (∀ (wf : Runtime.Message → Bool) (d : ExecutionLedger.Decision)
    (src : NodeID), query.expectedAfter wf d src =
      ExecutionLedger.expected (ExecutionLedger.step wf size period l d true).1
        src) ∧
  (∀ (wf : Runtime.Message → Bool) (d : ExecutionLedger.Decision),
    query.progressAfter wf d =
      (ExecutionLedger.step wf size period l d true).1.exec) ∧
  query.progress () = l.exec ∧
  (∀ num : SeqNum, query.recorded num = l.log.contains num) ∧
  query.recordedCount () = l.log.size ∧
  query.hi () = l.hi

def CkcheckSecure (pcall : PrivateCall Private) (st : State Private) : Prop :=
  ∀ (num : SeqNum) (cert : Runtime.Message) (state : Runtime.Message),
    pcall.ckcheck st.extra.priv num cert = some state →
    if num = 0 then cert = ByteArray.empty ∧ state = ByteArray.empty
    else ∃ hm : Dafny.IMap.Mem st.extra.ckcast num,
      ∃ h : NodeID, (∃ node, HonestNode st.nodes h node) ∧
        ∃ hh : h ∈ Dafny.IMap.get st.extra.ckcast num hm,
          (Dafny.IMap.get st.extra.ckcast num hm).get h hh = state

def CkvoteAuthentic (pcall : PrivateCall Private) (st : State Private)
    (node : Node) : Prop :=
  (∀ (msg : Runtime.Message) (sigs : List Signature),
    (pcall.ckvote st.extra.priv msg sigs).isSome = true →
    let v := (pcall.ckvote st.extra.priv msg sigs).get!
    (∃ node, HonestNode st.nodes v.1 node) →
      ∃ hm : Dafny.IMap.Mem st.extra.ckcast v.2.1,
        ∃ hh : v.1 ∈ Dafny.IMap.get st.extra.ckcast v.2.1 hm,
          (Dafny.IMap.get st.extra.ckcast v.2.1 hm).get v.1 hh = v.2.2) ∧
  (∀ (num : SeqNum) (h : NodeID),
    ∀ hn : num ∈ node.ckvotes, ∀ hh : h ∈ node.ckvotes.get num hn,
    (∃ node, HonestNode st.nodes h node) →
      ∃ hm : Dafny.IMap.Mem st.extra.ckcast num,
        ∃ hh' : h ∈ Dafny.IMap.get st.extra.ckcast num hm,
          (Dafny.IMap.get st.extra.ckcast num hm).get h hh' =
            (node.ckvotes.get num hn).get h hh)

def NowStableOk (pcall : PrivateCall Private) (st : State Private)
    (evt : Event) (node : Node) (nowStable : Option
        (SeqNum × Runtime.Message × Runtime.Message)) : Prop :=
  let cv :=
    countedVote pcall st.extra.priv st.extra.params st.nodes.length node evt
  (nowStable.isSome = true →
    (match evt with | .message _ _ => True | _ => False) ∧
    nowStable.get!.1 > node.ledger.low ∧
    pcall.ckcheck st.extra.priv nowStable.get!.1 nowStable.get!.2.1 =
      some nowStable.get!.2.2) ∧
  (match evt with
    | .message msg _ =>
      (pcall.stablemsg msg).isSome = true →
      let s := (pcall.stablemsg msg).get!
      s.1 > node.ledger.low ∧ StableUsable pcall st.extra.priv node s →
        nowStable.isSome = true ∧ nowStable.get!.1 ≥ s.1
    | _ => True) ∧
  (cv.isSome = true →
      let votes := (AbstractCore.votes node cv.get!.2.1).insert
        cv.get!.1 cv.get!.2.2
      Quorum.supermajority st.nodes.length votes.keys.card = true ∧
      (∃ w, w ∈ votes ∧ Quorum.superminority st.nodes.length
          (AbstractCore.agreeing st votes w).card = true) ∧
      (∀ v, v ∈ votes.keys → (∃ n, HonestNode st.nodes v n) →
        ∃ hs : cv.get!.2.1 ∈ node.snaps,
          node.snaps.get cv.get!.2.1 hs = votes.get! v)
      → nowStable.isSome = true ∧ nowStable.get!.1 ≥ cv.get!.2.1)

def CkcheckVoters (pcall : PrivateCall Private) (st : State Private) : Prop :=
  ∀ (num : SeqNum) (cert v : Runtime.Message), 0 < num →
    pcall.ckcheck st.extra.priv num cert = some v →
    (∃ h ∈ certVoters cert, ∃ node, HonestNode st.nodes h node) ∧
    ∀ h ∈ certVoters cert, (∃ node, HonestNode st.nodes h node) →
      ∃ hm : Dafny.IMap.Mem st.extra.ckcast num, h ∈ Dafny.IMap.get st.extra.ckcast num hm

def CheckpointQueryValid (pcall : PrivateCall Private) (st : State Private)
    (id : NodeID) (evt : Event) (query : CoreAPI.Query)
    (node : Node) : Prop :=
  query.low () = node.ledger.low ∧
  query.stableCert () = node.scert ∧
  query.stableState () = node.sstate ∧
  (∀ (num : SeqNum) (cert : Runtime.Message),
    query.checkCheckpoint num cert () = ckAt pcall st.extra.priv node num cert) ∧
  query.window () = st.extra.params.window ∧
  query.nowStable () () = pcall.nowstable st.extra.priv id evt ∧
  query.self () = id ∧
  NowStableOk pcall st evt node (query.nowStable () ()) ∧
  CkcheckSecure pcall st ∧
  CkvoteAuthentic pcall st node ∧
  pcall.ckcheck st.extra.priv node.ledger.low node.scert = some node.sstate ∧
  HeldCasts st id node ∧
  CkcheckVoters pcall st

def QueryValidHelper (pcall : PrivateCall Private) (codec : Codec.Bytes Message)
    (st : State Private) (id : NodeID) (evt : Event)
    (query : CoreAPI.Query) (node : Node) : Prop :=
  query.epoch () = node.epoch ∧
  query.ecert () = node.ecert ∧
  query.suspected () = node.suspected ∧
  query.top () = node.top ∧
  query.slots () = node.slots ∧
  (∀ epoch : Nat, query.leads epoch = decide
      (ProtocolDefinitions.leader st.extra.params.leader0
        st.nodes.length epoch = id)) ∧
  (∀ slot : SeqNum, query.woken slot = decide (WokenAt node slot)) ∧
  query.pending () = node.proposed.card ∧
  (∀ expected : CoreAPI.ExpectedQ,
    query.heldBatch expected = proposables node expected 0) ∧
  (∀ k : Key, query.holds k = decide (k ∈ node.held)) ∧
  query.relayed () =
    (match evt with
      | .message msg _ => pcall.relay msg
      | _ => none) ∧
  (∀ (expected : CoreAPI.ExpectedQ) (wf : Runtime.Message → Bool)
      (oc : Option CoreAPI.Candidate),
    query.admitting expected wf oc =
      admitting st.extra.params node st.extra.params.issuers expected wf oc) ∧
  LedgerQueryValid st.extra.params.issuers st.extra.params.period query node.ledger ∧
  CheckpointQueryValid pcall st id evt query node ∧
  query.wm () = node.wm ∧ query.wmCert () = node.wmcert

def epochCertOf (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (msg : Runtime.Message) : Option (Nat × ViewProof) :=
  let om := codec.dec msg
  match om with
  | some (.second (.epochCert epoch cert)) => some (epoch, cert)
  | _ => none

def relayOf (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (msg : Runtime.Message) : Option ViewProof :=
  match codec.dec msg with
  | some (.second (.relay proof)) => some proof
  | _ => none

def fetchOf (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (msg : Runtime.Message) : Option (NodeID × SeqNum) :=
  let om := codec.dec msg
  match om with
  | some (.first (.fetch asker num)) => some (asker, num)
  | _ => none

def decisionOf (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (msg : Runtime.Message) : Option (SeqNum × Nat × ValueCertificate) :=
  let om := codec.dec msg
  match om with
  | some (.first (.decision num depoch dcert)) =>
    let oc := ProtocolDefinitions.decodeValueCertificate dcert
    match oc with
    | some c => some (num, depoch, c)
    | none => none
  | _ => none

def stableOf (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (msg : Runtime.Message) :
    Option (SeqNum × Runtime.Message × Runtime.Message) :=
  let om := codec.dec msg
  match om with
  | some (.first (.stable snum payload)) =>
    (RuntimeLibrary.unpackPair payload).map fun p => (snum, p.1, p.2)
  | _ => none

def QueryValid (pcall : PrivateCall Private)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (st : State Private)
    (id : NodeID) (evt : Event) (query : CoreAPI.Query) : Prop :=
  ifHonest st.nodes id (fun node =>
    QueryValidHelper pcall codec st id evt query node ∧
    (∀ msg : Runtime.Message, pcall.relay msg = relayOf codec msg) ∧
    (∀ msg : Runtime.Message, pcall.epochcert msg = epochCertOf codec msg) ∧
    (∀ msg : Runtime.Message, pcall.fetch msg = fetchOf codec msg) ∧
    (∀ (msg : Runtime.Message) (sigs : List Signature),
      (pcall.ckvote st.extra.priv msg sigs).isSome = true →
        fetchOf codec msg = none) ∧
    (∀ msg : Runtime.Message, pcall.decision msg = decisionOf codec msg) ∧
    (∀ msg : Runtime.Message, pcall.stablemsg msg = stableOf codec msg)) True

end AbstractCore
