import Lib4.Pbft3.ParamsQuorum
import Lib4.Pbft3.LogManagerAPI
import Lib4.Pbft3.CheckpointCodec
import Framework.Link.Spec

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractLogManager

variable {T Private Nonce K : Type}

abbrev Parameters := CoreAPI.PublicParameters
abbrev Message := LogManagerAPI.Message

abbrev Query := LogManagerAPI.Query

structure Node where
  fetched : Dafny.Map SeqNum (Nat × ValueCertificate)
  ledger : ExecutionLedger.Ledger
  scert : Runtime.Message
  sstate : Runtime.Message
  snaps : Dafny.Map SeqNum Runtime.Message
  ckvotes : Dafny.Map SeqNum (Dafny.Map NodeID Runtime.Message)
  answered : Dafny.Map NodeID (SeqNum × Time)
  awake : Bool
  time : Time
  sent : Time
  deriving Inhabited

structure ExtraState (Private : Type) where
  params : Parameters
  priv : Private
  clocks : Dafny.Map NodeID Time
  ckreach : NodeID × NodeID × SeqNum → Option Time
  fetchreach : NodeID × NodeID × SeqNum → Option Time
  decreach : NodeID × SeqNum × Nat × ValueCertificate → Option Time
  stablereach : NodeID × SeqNum → Option Time
  ckcast : SeqNum → Option (Dafny.Map NodeID Runtime.Message)

abbrev State (Private : Type) :=
    ProofBuilder.AbstractState (ExtraState Private) Node

structure ExtraTransition (Private : Type) where
  priv : Private
  ckreach : NodeID × NodeID × SeqNum → Option Time
  fetchreach : NodeID × NodeID × SeqNum → Option Time
  decreach : NodeID × SeqNum × Nat × ValueCertificate → Option Time
  stablereach : NodeID × SeqNum → Option Time

abbrev Transition (Private Nonce : Type) :=
  AbstractNetwork.Transition LogManagerAPI.Context Nonce
    (ExtraTransition Private)

inductive Task where
  | syncF (x : NodeID) (num : SeqNum)
  | heartbeatF (h : NodeID)

abbrev sig (PC Private M : Type) :
    ProofBuilder.Sig CoreAPI.Parameters PC M where
  ExtraState := ExtraState Private
  ExtraTransition := ExtraTransition Private
  Node := Node
  Context := LogManagerAPI.Context
  Query := Query
  Task := Task
  Pub := Parameters
  toPublic := (·.toPublicParameters)
  paramsOf := (·.params)

abbrev Vertex (PC Private Message Nonce : Type) :=
  ProofBuilder.Vertex (sig PC Private Message) Nonce

structure PrivateCall (Private : Type) where
  fetch : Runtime.Message → Option (NodeID × SeqNum)
  decision : Runtime.Message → Option (SeqNum × Nat × ValueCertificate)
  ckvote : Private → Runtime.Message → List Signature →
    Option (NodeID × SeqNum × Runtime.Message)
  ckcheck : Private → SeqNum → Runtime.Message → Option Runtime.Message
  stablemsg : Runtime.Message →
    Option (SeqNum × Runtime.Message × Runtime.Message)
  nowstable : Private → NodeID → Event →
    Option (SeqNum × Runtime.Message × Runtime.Message)

def initNode : Node :=
  { fetched := Dafny.Map.empty,
    ledger := ExecutionLedger.init, scert := ByteArray.empty,
    sstate := ByteArray.empty,
    snaps := Dafny.Map.empty, ckvotes := Dafny.Map.empty,
    answered := Dafny.Map.empty, awake := false, time := 0, sent := 0 }

def Initial (node : Node) : Prop :=
  { node with awake := false, time := 0, sent := 0 } = initNode

def InitNodes (nodes : List (Option Node)) : Prop :=
  ∀ id node, HonestNode nodes id node → node = initNode

def Init (st : State Private) : Prop :=
  InitNodes st.nodes ∧
  st.extra.clocks = Dafny.Map.empty ∧
  st.extra.ckreach = (fun _ => none) ∧
  st.extra.fetchreach = (fun _ => none) ∧
  st.extra.decreach = (fun _ => none) ∧
  st.extra.stablereach = (fun _ => none) ∧
  (∀ h : SeqNum, ∃ hm : Dafny.IMap.Mem st.extra.ckcast h,
    Dafny.IMap.get st.extra.ckcast h hm = Dafny.Map.empty)

def ClocksOk (st : State Private) : Prop :=
  ∀ id node, HonestNode st.nodes id node →
    ∃ h : id ∈ st.extra.clocks, st.time ≤ st.extra.clocks.get id h + st.delay

def DeadlinesOk (st : State Private) : Prop :=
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
      { node with
        ledger := ledger,
        scert := cert,
        sstate := state,
        fetched := node.fetched.filter (fun n => decide (n ≥ num)),
        snaps := node.snaps.filter (fun n => decide (n > num)),
        ckvotes := node.ckvotes.filter (fun n => decide (n > num)) }
    else
      node
  | none => node

def installedOver (pcall : PrivateCall Private) (priv : Private)
    (l : ExecutionLedger.Ledger)
    (stable : Option (SeqNum × Runtime.Message × Runtime.Message)) :
    Option (SeqNum × CoreAPI.ExpectedQ) :=
  match stable with
  | some sv =>
    if sv.1 > l.low ∧ pcall.ckcheck priv sv.1 sv.2.1 = some sv.2.2 then
      some (sv.1, fun src => ExecutionLedger.expected
        (ExecutionLedger.install l sv.1
          (CheckpointCodec.decodeState sv.2.2).cnts) src)
    else none
  | none => none

def Ticks (node : Node) (ctx : LogManagerAPI.Context) : Prop :=
  node.awake = true ∧
  (ctx.holding () = true ∨ node.snaps.size > 0 ∨
    (ctx.behind = true ∧ ¬ (ctx.peerInitial () = true ∧ Initial node)))

def DueAt (params : Parameters) (node : Node) (ltime : Time) : Prop :=
  node.sent + params.duration < (if ltime > node.time then ltime else node.time)

def TicksDue (st : State Private) (tr : Transition Private Nonce)
    (node : Node) : Prop :=
  match tr.base with
  | .local_ _ ctx (.timeout ltime) =>
    Ticks node ctx ∧
    ltime ≤ st.time ∧
    DueAt st.extra.params node ltime
  | _ => False

def stepNow (st : State Private) (id : NodeID) (time : Time) : Time :=
  let c := clockAt st id
  let t0 := if c > time then c else time
  if t0 > st.time then st.time else t0

noncomputable def nextNodeLocal (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) (node : Node) : Node :=
  match tr.base with
  | .local_ dest ctx l =>
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    let params := st.extra.params
    let id := dest
    match l with
    | .timeout ltime =>
      if ¬ Ticks node ctx ∨ ltime > st.time then
        node
      else
        let time := if ltime > node.time then ltime else node.time
        let due : Bool := decide (node.sent + params.duration < time)
        { node with time := time, sent := if due then time else node.sent }
    | _ =>
      let now := stepNow st id node.time
      let node0 := store node (ctx.fetched)
      let node3 :=
        match l with
        | .interrupt => node0
        | _ =>
          count pcall st.extra.priv params st.nodes.length
            (keepAnswer pcall node0 st.nodes.length tr evt) evt
      let ledger :=
        (ExecutionLedger.step ctx.wellformed st.extra.params.issuers
          params.period node.ledger (ctx.record) (ctx.run)).1
      let node5 := { node3 with ledger := ledger }
      let node6 := stabilize pcall st.extra.priv
        (snapshot params st.extra.params.issuers node.ledger node5 tr)
        (ctx.stable)
      { node6 with
        answered := answered pcall st.extra.priv params st.nodes.length node
          id evt now,
        awake := true }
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
    ((TicksDue st tr node ∧ (ctx.behind = true ∨ ctx.holding () = true)) ∨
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
  | .local_ dest ctx _ =>
    let id := dest
    let node := st.nodes[id]!.get!
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    staleAsker pcall st.extra.priv st.nodes.length node id evt = some k.1 ∧
    MayAnswer node st.extra.params k.1 (stepNow st id node.time) ∧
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
  | .local_ dest ctx _ =>
    let node := st.nodes[dest]!.get!
    TicksDue st tr node ∧ node.ledger.low < ctx.wm () ∧
    (pcall.ckcheck st.extra.priv (ctx.wm ()) (ctx.wmCert ())).isSome = true ∧
    k.1 ∈ nudgeDests dest node (ctx.wm ()) (ctx.wmCert ()) ∧ k.2 = ctx.wm ()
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
        ckreach := nextCkreach pcall crypto codec st tr,
        fetchreach := nextFetchreach pcall crypto codec st tr,
        decreach := nextDecreach pcall crypto codec st tr,
        stablereach := nextStablereach pcall crypto codec st tr,
        ckcast := nextCkcast pcall crypto codec st tr }

def LedgerQueryValid (size : NodeID) (period : SeqNum)
    (query : Query) (l : ExecutionLedger.Ledger) : Prop :=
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
      let votes := (AbstractLogManager.votes node cv.get!.2.1).insert
        cv.get!.1 cv.get!.2.2
      Quorum.supermajority st.nodes.length votes.keys.card = true ∧
      (∃ w, w ∈ votes ∧ Quorum.superminority st.nodes.length
          (AbstractLogManager.agreeing st votes w).card = true) ∧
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
    (id : NodeID) (evt : Event) (query : Query)
    (node : Node) : Prop :=
  query.low () = node.ledger.low ∧
  query.stableCert () = node.scert ∧
  query.stableState () = node.sstate ∧
  (∀ (num : SeqNum) (cert : Runtime.Message),
    query.checkCheckpoint num cert () = ckAt pcall st.extra.priv node num cert) ∧
  query.window () = st.extra.params.window ∧
  query.nowStable () () = pcall.nowstable st.extra.priv id evt ∧
  NowStableOk pcall st evt node (query.nowStable () ()) ∧
  CkcheckSecure pcall st ∧
  CkvoteAuthentic pcall st node ∧
  pcall.ckcheck st.extra.priv node.ledger.low node.scert = some node.sstate ∧
  (∀ (wf : Runtime.Message → Bool) (d : ExecutionLedger.Decision) (run : Bool)
      (stable : Option (SeqNum × Runtime.Message × Runtime.Message)),
    query.installedAt wf d run stable =
      installedOver pcall st.extra.priv
        (ExecutionLedger.step wf st.extra.params.issuers st.extra.params.period
          node.ledger d run).1 stable) ∧
  query.quiet () = decide (node.snaps.size = 0) ∧
  query.initial () = decide (Initial node) ∧
  HeldCasts st id node ∧
  CkcheckVoters pcall st

def fetchOf (codec : Codec.Bytes Message)
    (msg : Runtime.Message) : Option (NodeID × SeqNum) :=
  match codec.dec msg with
  | some (.fetch asker num) => some (asker, num)
  | _ => none

def decisionOf (codec : Codec.Bytes Message)
    (msg : Runtime.Message) : Option (SeqNum × Nat × ValueCertificate) :=
  match codec.dec msg with
  | some (.decision num depoch dcert) =>
    match ProtocolDefinitions.decodeValueCertificate dcert with
    | some c => some (num, depoch, c)
    | none => none
  | _ => none

def stableOf (codec : Codec.Bytes Message)
    (msg : Runtime.Message) :
    Option (SeqNum × Runtime.Message × Runtime.Message) :=
  match codec.dec msg with
  | some (.stable snum payload) =>
    (RuntimeLibrary.unpackPair payload).map fun p => (snum, p.1, p.2)
  | _ => none

def QueryValid (pcall : PrivateCall Private)
    (codec : Codec.Bytes Message) (st : State Private)
    (id : NodeID) (evt : Event) (query : Query) : Prop :=
  ifHonest st.nodes id (fun node =>
    LedgerQueryValid st.extra.params.issuers st.extra.params.period query
      node.ledger ∧
    CheckpointQueryValid pcall st id evt query node ∧
    (∀ msg : Runtime.Message, pcall.fetch msg = fetchOf codec msg) ∧
    (∀ (msg : Runtime.Message) (sigs : List Signature),
      (pcall.ckvote st.extra.priv msg sigs).isSome = true →
        fetchOf codec msg = none) ∧
    (∀ (msg : Runtime.Message) (sigs : List Signature),
      (pcall.ckvote st.extra.priv msg sigs).isSome = true →
        ∃ voter craw, codec.dec msg = some (.checkpoint voter craw)) ∧
    (∀ msg : Runtime.Message, pcall.decision msg = decisionOf codec msg) ∧
    (∀ msg : Runtime.Message, pcall.stablemsg msg = stableOf codec msg)) True

def FetchEnabled (st : State Private) (tr : Transition Private Nonce)
    (asker holder : NodeID) (num : SeqNum) : Prop :=
  ∃ anode hnode, HonestNode st.nodes asker anode ∧
    HonestNode st.nodes holder hnode ∧
  (num ∈ hnode.fetched ∨ num < hnode.ledger.low ∨
    (match tr.base with
      | .local_ d ctx _ => d = holder → (ctx.decisionOf num).isSome = true
      | .global _ => True)) ∧
  (match tr.base with
    | .local_ d ctx _ => d = asker → ctx.base = num ∧ Ticks anode ctx ∧
        (ctx.behind = true ∨ ctx.holding () = true)
    | .global _ => True) ∧
  st.stable = true

def HeartbeatEnabled (st : State Private) (tr : Transition Private Nonce)
    (h : NodeID) : Prop :=
  ∃ node, HonestNode st.nodes h node ∧
  node.awake = true ∧
  (match tr.base with
    | .local_ d ctx _ => d = h → ctx.holding () = true
    | .global _ => True) ∧
  st.stable = true

def HasSlotL (n : Node) (m : SeqNum) : Prop := m ∈ n.ledger.log ∨ m < n.ledger.low

def RecordedL (st : State Private) (m : SeqNum) : Prop :=
  ∃ i n, HonestNode st.nodes i n ∧ HasSlotL n m

noncomputable def holderL (st : State Private) (m : SeqNum) : NodeID :=
  if h : RecordedL st m then Nat.find h else 0

def SyncEnabled (pcall : PrivateCall Private) (st : State Private)
    (tr : Transition Private Nonce) (x : NodeID) (num : SeqNum) : Prop :=
  ∃ xn, HonestNode st.nodes x xn ∧ xn.awake = true ∧ xn.ledger.exec = num ∧
  RecordedL st num ∧ st.stable = true ∧
  (∀ h hn, HonestNode st.nodes h hn → num ∈ hn.ledger.log →
    num ∈ hn.fetched ∨
    (match tr.base with
      | .local_ d ctx _ => d = h → (ctx.decisionOf num).isSome = true
      | .global _ => True)) ∧
  (match tr.base with
    | .local_ d ctx l => d = x → ctx.holding () = true ∧ ctx.base = num ∧
      (match l with
        | .message _ _ m _ =>
          ctx.run = true ∧
          (∀ h hn, HonestNode st.nodes h hn → num ∈ hn.fetched →
            pcall.decision m = some (num, (hn.fetched.get! num).1, (hn.fetched.get! num).2) →
            (ctx.record).map (·.1) = some num) ∧
          (∀ sv, pcall.stablemsg m = some sv → sv.1 > xn.ledger.low →
            StableUsable pcall st.extra.priv xn sv →
            ∃ sv', ctx.stable = some sv' ∧ sv'.1 ≥ sv.1 ∧
              pcall.ckcheck st.extra.priv sv'.1 sv'.2.1 = some sv'.2.2)
        | _ => True)
    | .global _ => True)

def FetchFair (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (asker holder : NodeID) (num : SeqNum) (st : State Private)
    (tr : Transition Private Nonce) : Prop :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  FetchEnabled st tr asker holder num
  →
  match tr.base with
  | .local_ d _ (.message _ _ _ _) =>
    d = asker ∧
    (if num < (st.nodes[holder]!.get!).ledger.low then
      match evt with
      | .message msg _ =>
        (pcall.stablemsg msg).isSome = true ∧
        (pcall.stablemsg msg).get!.1 > num ∧
        StableDelivered pcall st.extra.priv (st.nodes[asker]!.get!)
          (pcall.stablemsg msg).get!
      | _ => False
    else
      num ∈ (st.nodes[holder]!.get!).fetched ∧
      match evt with
      | .message msg _ =>
        pcall.decision msg =
          some (num, ((st.nodes[holder]!.get!).fetched.get! num).1,
            ((st.nodes[holder]!.get!).fetched.get! num).2)
      | _ => False)
  | _ => False

def HeartbeatFair (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (h : NodeID) (st : State Private) (tr : Transition Private Nonce) : Prop :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  HeartbeatEnabled st tr h
  →
  match tr.base, evt with
  | .local_ d _ _, .message msg _ => d = h ∧ ∃ b, pcall.fetch msg = some (h, b)
  | _, _ => False

def SyncFair (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (x : NodeID) (num : SeqNum) (st : State Private)
    (tr : Transition Private Nonce) : Prop :=
  SyncEnabled pcall st tr x num →
    num < (nextNode pcall crypto codec st tr x (st.nodes[x]!.get!)).ledger.exec

def Fair (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (task : Task) (st : State Private)
    (tr : Transition Private Nonce) : Prop :=
  match task with
  | .syncF x num => SyncFair pcall crypto codec x num st tr
  | .heartbeatF h => HeartbeatFair pcall crypto h st tr

noncomputable def spec :
    Vertex (Codec.Bytes Message → PrivateCall Private) Private Message Nonce :=
  ProofBuilder.Vertex.build
    { Init := fun _ _ => Init,
      Tickp := TickOk,
      Qyp := fun _ codec pcall0 => QueryValid (pcall0 codec) codec,
      extra' := fun crypto codec pcall0 => nextBase (pcall0 codec) crypto codec,
      node' := fun crypto codec pcall0 => nextNode (pcall0 codec) crypto codec,
      Fair := fun crypto codec pcall0 => Fair (pcall0 codec) crypto codec }

noncomputable def proofSpec :
    ProofBuilder.Spec (sig (Codec.Bytes Message → PrivateCall Private) Private
      Message) Nonce :=
  ProofBuilder.Spec.build { vx := spec }

end AbstractLogManager
