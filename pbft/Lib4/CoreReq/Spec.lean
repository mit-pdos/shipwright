import Lib4.Pbft3.ParamsQuorum
import Lib4.Pbft3.CoreReqAPI
import Lib4.Pbft3.ClientValueCodec
import Framework.Link.Spec

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractCoreReq

variable {T Nonce K : Type}

abbrev Key := CoreAPI.Key
abbrev Parameters := CoreAPI.PublicParameters
abbrev Message := CoreReqAPI.Message

abbrev Query := CoreReqAPI.Query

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
  epoch : Nat
  ecert : ViewProof
  suspected : Nat
  top : Nat
  slots : SeqNum
  awake : Bool
  wm : SeqNum
  wmcert : Runtime.Message
  deriving Inhabited

structure ExtraState where
  params : Parameters
  clocks : Dafny.Map NodeID Time
  learn : NodeID × Nat × ViewProof → Option Time

abbrev State := ProofBuilder.AbstractState ExtraState Node

structure ExtraTransition where
  learn : NodeID × Nat × ViewProof → Option Time

abbrev Transition (Nonce : Type) :=
  AbstractNetwork.Transition CoreReqAPI.Context Nonce ExtraTransition

inductive Task where
  | suspectF (id : NodeID) (key : Key) (epoch : Nat)
  | gossipF (src : NodeID) (dest : NodeID) (epoch : Nat)

abbrev sig (PC M : Type) :
    ProofBuilder.Sig CoreAPI.Parameters PC M where
  ExtraState := ExtraState
  ExtraTransition := ExtraTransition
  Node := Node
  Context := CoreReqAPI.Context
  Query := Query
  Task := Task
  Pub := Parameters
  toPublic := (·.toPublicParameters)
  paramsOf := (·.params)

abbrev Vertex (PC Message Nonce : Type) :=
  ProofBuilder.Vertex (sig PC Message) Nonce

structure PrivateCall where
  relay : Runtime.Message → Option ViewProof
  epochcert : Runtime.Message → Option (Nat × ViewProof)

def allocation (node : Node) (src : NodeID) : Nat :=
  if h : src ∈ node.allocation then node.allocation.get src h else 0

def initNode : Node :=
  { time := 0, sent := 0,
    held := Dafny.Map.empty, arrivals := [], inflight :=
      Dafny.Map.empty, load := 0,
    allocation := Dafny.Map.empty,
    since := Dafny.Map.empty, proposed := ∅, epoch := 0,
    ecert := ByteArray.empty, suspected := 0, top := 0, slots := 0,
    awake := false, wm := 0, wmcert := ByteArray.empty }

def Initial (node : Node) : Prop :=
  { node with awake := false } = initNode

def InitNodes (nodes : List (Option Node)) : Prop :=
  ∀ id node, HonestNode nodes id node → node = initNode

def Init (st : State) : Prop :=
  InitNodes st.nodes ∧
  st.extra.clocks = Dafny.Map.empty ∧
  st.extra.learn = (fun _ => none)

def ClocksOk (st : State) : Prop :=
  ∀ id node, HonestNode st.nodes id node →
    ∃ h : id ∈ st.extra.clocks, st.time ≤ st.extra.clocks.get id h + st.delay

def DeadlinesOk (st : State) : Prop :=
  ∀ k, ∀ h : Dafny.IMap.Mem st.extra.learn k, st.time ≤ Dafny.IMap.get
      st.extra.learn k h

def TickOk (st : State) : Prop :=
  st.stable = true → ClocksOk st ∧ DeadlinesOk st

def clockAt (st : State) (id : NodeID) : Time :=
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
        (if AbstractCoreReq.allocation node key.1 >
            0 then AbstractCoreReq.allocation node key.1 - 1 else 0) }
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

def offered (pcall : PrivateCall) (ctx : CoreReqAPI.Context) (evt : Event) :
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
            (AbstractCoreReq.allocation node c.key.1 + 1) }
    | none => node
  else
    node

def bound (node : Node) (params : Parameters) (size : NodeID) : Time :=
  ProtocolDefinitions.duration params.vduration size node.epoch

def Overdue (node : Node) (params : Parameters) (size : NodeID)
    (expected : CoreAPI.ExpectedQ) (time : Time) : Prop :=
  ∃ key : Key, ∃ h : key ∈ node.held ∧ key ∈ node.since,
    key.2 = expected key.1 ∧
    node.since.get key h.2 + AbstractCoreReq.bound node params size < time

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

def LearnOk (pcall : PrivateCall) (node : Node)
    (tr : Transition Nonce) (evt : Event) : Prop :=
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

noncomputable def learn (pcall : PrivateCall) (node : Node)
    (tr : Transition Nonce) (evt : Event) (now : Time) : Node :=
  if LearnOk pcall node tr evt then
    match evt with
    | .message msg _ => adopt node (pcall.epochcert msg) now
    | _ => node
  else
    node

def staleKeys (keys : List Key) (expected : CoreAPI.ExpectedQ) : List Key :=
  if h : keys.length = 0 then
    []
  else
    (if (keys[0]'(by omega)).2 < expected (keys[0]'(by omega)).1
      then [keys[0]'(by omega)] else []) ++ staleKeys (keys.drop 1) expected
termination_by keys.length
decreasing_by simp; omega

def install (node : Node) (installed : Option (SeqNum × CoreAPI.ExpectedQ)) :
    Node :=
  match installed with
  | some (num, expected) =>
    let node1 :=
      { node with
        proposed := node.proposed.filter (fun n => n ≥ num),
        inflight := node.inflight.filter
            (fun k => decide (node.inflight.get! k ≥ num)) }
    release node1 (staleKeys node.arrivals expected)
  | none => node

def Ticks (node : Node) (ctx : CoreReqAPI.Context) : Prop :=
  node.awake = true ∧
  (node.held.size > 0 ∨ ctx.peerQuiet () = false ∨
    (ctx.behind = true ∧ ¬ (Initial node ∧ ctx.peerInitial () = true)))

def DueAt (params : Parameters) (node : Node) (ltime : Time) : Prop :=
  node.sent + params.duration < (if ltime > node.time then ltime else node.time)

def TicksDue (st : State) (tr : Transition Nonce) (node : Node) : Prop :=
  match tr.base with
  | .local_ _ ctx (.timeout ltime) =>
    Ticks node ctx ∧
    ltime ≤ st.time ∧
    DueAt st.extra.params node ltime
  | _ => False

def stepNow (st : State) (id : NodeID) (node : Node) : Time :=
  let c := clockAt st id
  let t0 := if c > node.time then c else node.time
  if t0 > st.time then st.time else t0

noncomputable def nextNodeLocal (pcall : PrivateCall)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State) (tr : Transition Nonce) (node : Node) : Node :=
  match tr.base with
  | .local_ dest ctx l =>
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    let params := st.extra.params
    let id := dest
    let expected := ctx.expected
    match l with
    | .timeout ltime =>
      if ¬ Ticks node ctx ∨ ltime > st.time then
        node
      else
        let time := if ltime > node.time then ltime else node.time
        let node1 := suspect node params st.nodes.length expected time
        let due : Bool := decide (node.sent + params.duration < time)
        { node1 with time := time, sent := if due then time else node.sent }
    | _ =>
      let now := stepNow st id node
      let node0 := adopt node (ctx.newCertificate) now
      let node1 := release node0 (ctx.executed)
      let d := ctx.decided
      let node2 := match d with
        | some dv => unflight node1 dv.1 dv.2
        | none => node1
      let node2a := admit_ params node2 st.extra.params.issuers expected
          ctx.wellformed (offered pcall ctx evt) now
      let node3 :=
        match l with
        | .interrupt => node2a
        | _ => learn pcall node2a tr evt now
      let node4 :=
          raise (track (mark node3 (ctx.proposed)) (ctx.entered) (ctx.voting))
            (ctx.certified)
      { install node4 (ctx.installed ()) with awake := true }
  | .global _ => node

noncomputable def nextNode (pcall : PrivateCall)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State) (tr : Transition Nonce) (id : NodeID)
    (node : Node) : Node :=
  match tr.base with
  | .local_ dest _ _ =>
    if id = dest then
      nextNodeLocal pcall crypto codec st tr node
    else
      node
  | .global _ => node

def nextClocks (st : State) (tr : Transition Nonce) : Dafny.Map NodeID Time :=
  match tr.base with
  | .local_ dest _ (.timeout ltime) =>
    if ltime ≤ st.time ∧ (dest ∉ st.extra.clocks ∨ ∃ h : dest ∈ st.extra.clocks,
            ltime > st.extra.clocks.get dest h)
    then
      st.extra.clocks.insert dest ltime
    else
      st.extra.clocks
  | _ => st.extra.clocks

def Gossips (pcall : PrivateCall) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (st : State) (tr : Transition Nonce) (e : Nat) (c : ViewProof) : Prop :=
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
    (pcall : PrivateCall) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (st : State) (tr : Transition Nonce)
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
    (pcall : PrivateCall) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (st : State) (tr : Transition Nonce) :
    NodeID × Nat × ViewProof → Option Time :=
  Dafny.IMap.ofPred
    (fun k => (learnAt pcall crypto codec st tr k).isSome = true)
    (fun k => (learnAt pcall crypto codec st tr k).get!)

noncomputable def nextBase (pcall : PrivateCall)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State) (tr : Transition Nonce) : ExtraState :=
  match tr.base with
  | .global _ => st.extra
  | .local_ dest _ _ =>
    if ¬ ∃ node, HonestNode st.nodes dest node then
      st.extra
    else
      { st.extra with
        clocks := nextClocks st tr,
        learn := nextLearn pcall crypto codec st tr }

def SuspectEnabled (st : State) (tr : Transition Nonce)
    (id : NodeID) (key : Key) (epoch : Nat) : Prop :=
  ∃ node, HonestNode st.nodes id node ∧
  node.epoch = epoch ∧
  node.suspected ≤ node.epoch ∧
  key ∈ node.held ∧
  (match tr.base with
    | .local_ d ctx _ => d = id → key.2 = ctx.expected key.1 ∧
        key ∉ ctx.executed
    | .global _ => True) ∧
  st.stable = true

def GossipEnabled (st : State) (tr : Transition Nonce)
    (src : NodeID) (dest : NodeID) (epoch : Nat) : Prop :=
  ∃ snode dnode, HonestNode st.nodes src snode ∧
    HonestNode st.nodes dest dnode ∧
  snode.epoch = epoch ∧
  dnode.epoch < epoch ∧
  snode.held.size > 0 ∧
  (match tr.base with
    | .local_ d ctx _ => d = dest → ctx.checkEpoch epoch snode.ecert () = true
    | .global _ => True) ∧
  st.stable = true

def FairHelper (pcall : PrivateCall)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (task : Task) (st : State) (tr : Transition Nonce) : Prop :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  match task with
  | .suspectF id key epoch =>
    SuspectEnabled st tr id key epoch
    →
    match tr.base with
    | .local_ d ctx (.timeout ltime) =>
      d = id ∧
      ltime ≤ st.time ∧
      (suspect (st.nodes[id]!.get!) st.extra.params st.nodes.length ctx.expected
        (if ltime > (st.nodes[id]!.get!).time then
            ltime else (st.nodes[id]!.get!).time)).suspected
        = (st.nodes[id]!.get!).epoch + 1
    | _ => False
  | .gossipF src dest epoch =>
    GossipEnabled st tr src dest epoch
    →
    match tr.base with
    | .local_ d _ (.message _ _ _ _) =>
      d = dest ∧
      LearnOk pcall (st.nodes[dest]!.get!) tr evt ∧
      (match evt with
        | .message msg _ => (pcall.epochcert msg).get!.1 ≥ epoch
        | _ => False)
    | _ => False

def Fair (pcall : PrivateCall) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (task : Task) (st : State)
    (tr : Transition Nonce) : Prop :=
  FairHelper pcall crypto codec task st tr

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

def QueryValidHelper (pcall : PrivateCall) (st : State) (id : NodeID)
    (evt : Event) (query : Query) (node : Node) : Prop :=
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
  query.self () = id ∧
  query.holding () = decide (node.held.size > 0) ∧
  query.initial () = decide (Initial node) ∧
  query.wm () = node.wm ∧ query.wmCert () = node.wmcert

def epochCertOf (codec : Codec.Bytes Message)
    (msg : Runtime.Message) : Option (Nat × ViewProof) :=
  match codec.dec msg with
  | some (.epochCert epoch cert) => some (epoch, cert)
  | _ => none

def relayOf (codec : Codec.Bytes Message)
    (msg : Runtime.Message) : Option ViewProof :=
  match codec.dec msg with
  | some (.relay proof) => some proof
  | _ => none

def QueryValid (pcall : PrivateCall) (codec : Codec.Bytes Message) (st : State)
    (id : NodeID) (evt : Event) (query : Query) : Prop :=
  ifHonest st.nodes id (fun node =>
    QueryValidHelper pcall st id evt query node ∧
    (∀ msg : Runtime.Message, pcall.relay msg = relayOf codec msg) ∧
    (∀ msg : Runtime.Message, pcall.epochcert msg = epochCertOf codec msg)) True

noncomputable def spec :
    Vertex (Codec.Bytes Message → PrivateCall) Message Nonce :=
  ProofBuilder.Vertex.build
    { Init := fun _ _ => Init,
      Tickp := TickOk,
      Qyp := fun _ codec pcall0 => QueryValid (pcall0 codec) codec,
      extra' := fun crypto codec pcall0 => nextBase (pcall0 codec) crypto codec,
      node' := fun crypto codec pcall0 => nextNode (pcall0 codec) crypto codec,
      Fair := fun crypto codec pcall0 => Fair (pcall0 codec) crypto codec }

noncomputable def proofSpec :
    ProofBuilder.Spec (sig (Codec.Bytes Message → PrivateCall) Message) Nonce :=
  ProofBuilder.Spec.build { vx := spec }

end AbstractCoreReq
