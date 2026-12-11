import Lib4.Pbft3.ParamsQuorum
import Lib4H.HotStuff.ChainStateAPI
import Framework.Link.Spec

open Runtime (NodeID Time Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractChainState

variable {Private Message Nonce CNode Prefix : Type}

abbrev Parameters := ChainStateAPI.PublicParameters

abbrev Block := HotStuffBlock.Block

abbrev QC := ValueCertificate × ViewValue

structure Node where
  time : Time
  curView : View
  entry : ViewProof
  commitEntries : Nat
  prepareQC : Option QC
  lockedQC : Option QC
  store : Dafny.Map View Block
  certs : Dafny.Map View QC
  commitQC : Option QC
  frontier : Nat
  fetching : Option (View × Time)
  pushed : Option Time
  target : Option QC
  decidedQC : Option QC
  deriving DecidableEq, Inhabited

def initNode : Node :=
  { time := 0,
    curView := 0,
    entry := HotStuffBlock.entryGenesis,
    commitEntries := 0,
    prepareQC := none,
    lockedQC := none,
    store := Dafny.Map.empty,
    certs := Dafny.Map.empty,
    commitQC := none,
    frontier := 0,
    fetching := none,
    pushed := none,
    target := none,
    decidedQC := none }

def learnQC (node : Node) (cv : QC) : Node :=
  let prepareQC := match node.prepareQC with
    | none => some cv
    | some (p, _) => if cv.1.view > p.view then some cv else node.prepareQC
  match HotStuffBlock.blockOfValue cv.2 with
  | none => { node with prepareQC := prepareQC }
  | some b =>
    let certs :=
      if node.certs.contains cv.1.view then node.certs
      else node.certs.insert cv.1.view cv
    { node with prepareQC := prepareQC,
                store := node.store.insert cv.1.view b, certs := certs }

def learnLock (node : Node) (cv : QC) : Node :=
  match node.lockedQC with
  | none => { node with lockedQC := some cv }
  | some (l, _) =>
    if cv.1.view > l.view then { node with lockedQC := some cv } else node

def learnCommit (node : Node) (cv : QC) : Node :=
  match node.commitQC with
  | none => { node with commitQC := some cv }
  | some (c, _) =>
    if cv.1.view > c.view then { node with commitQC := some cv } else node

def enter (node : Node) (wp : View × ViewProof) : Node :=
  if wp.1 > node.curView then
    let ce := match HotStuffBlock.decodeEntry wp.2 with
      | some (.commit _) => node.commitEntries + 1
      | _ => node.commitEntries
    { node with curView := wp.1, entry := wp.2, commitEntries := ce }
  else
    node

def applyOpt {α : Type} (f : Node → α → Node) (node : Node) :
    Option α → Node
  | none => node
  | some a => f node a

def applyCommitted (node : Node) (c : View × QC) : Node :=
  learnCommit (learnLock (learnQC node c.2) c.2) c.2

def applyLearned (node : Node) (c : View × QC) : Node :=
  learnCommit (learnQC node c.2) c.2

def applyPrecommitted (node : Node) (c : View × QC) : Node :=
  learnLock (learnQC node c.2) c.2

def applyPrepared (node : Node) (c : View × QC) : Node :=
  learnQC node c.2

def applyContext (node : Node) (ctx : ChainStateAPI.Context) : Node :=
  let n1 := applyOpt learnQC node (ctx.proposalQC ())
  let n2 := applyOpt applyPrepared n1 (ctx.prepared ())
  let n3 := applyOpt applyPrecommitted n2 (ctx.precommitted ())
  let n4 := applyOpt applyCommitted n3 (ctx.committed ())
  let n5 := applyOpt learnQC n4 (ctx.enteredQC ())
  applyOpt enter n5 (ctx.entered ())

def heightViewFrom (store : Dafny.Map View Block) (v : View) (blk : Block)
    (h : Nat) : Option View :=
  if blk.height = h then
    some v
  else if blk.height < h then
    none
  else
    match blk.parentView with
    | none => none
    | some pv =>
      match store.get? pv with
      | none => none
      | some pb =>
        if _hp : pb.height + 1 = blk.height then
          heightViewFrom store pv pb h
        else
          none
termination_by blk.height

def heightView (node : Node) (h : Nat) : Option View :=
  match node.decidedQC with
  | none => none
  | some (c, val) =>
    match HotStuffBlock.blockOfValue val with
    | none => none
    | some b => heightViewFrom node.store c.view b h

def missingFrom (store : Dafny.Map View Block) (blk : Block) (target : Nat) :
    Option View :=
  if blk.height ≤ target then
    none
  else
    match blk.parentView with
    | none => none
    | some pv =>
      match store.get? pv with
      | none => some pv
      | some pb =>
        if _hp : pb.height + 1 = blk.height then
          missingFrom store pb target
        else
          none
termination_by blk.height

def missing (node : Node) : Option View :=
  match node.target with
  | none => none
  | some (_, val) =>
    match HotStuffBlock.blockOfValue val with
    | none => none
    | some b => missingFrom node.store b node.frontier

def decidedAt (node : Node) : Option (Nat × Block) :=
  match node.decidedQC with
  | none => none
  | some (_, val) =>
    match HotStuffBlock.blockOfValue val with
    | none => none
    | some cb =>
      if node.frontier ≤ cb.height then
        match heightView node node.frontier with
        | none => none
        | some v =>
          match node.store.get? v with
          | none => none
          | some b => some (node.frontier, b)
      else
        none

def nowDecided (node : Node) (evt : Event)
    (committed : Option (View × QC)) : Option (Nat × Block) :=
  match evt with
  | .timeout _ => none
  | _ => decidedAt (applyOpt applyCommitted node committed)

def higherQC (cur new : Option (QC)) :
    Option (QC) :=
  match cur, new with
  | some (t, _), some (c, _) => if c.view > t.view then new else cur
  | none, _ => new
  | some _, none => cur

def retargetOnce (node : Node) : Node :=
  match missing node with
  | some _ => node
  | none =>
    { node with
      decidedQC := match node.target with
        | some t => some t
        | none => node.decidedQC,
      target := higherQC node.target node.commitQC }

def retarget (node : Node) : Node :=
  retargetOnce (retargetOnce node)

def entryProof (node : Node) (w : View) : Option ViewProof :=
  if w = node.curView then some node.entry
  else if w = 0 then some HotStuffBlock.entryGenesis
  else none

structure ExtraState (Private : Type) where
  params : Parameters
  priv : Private
  clocks : Dafny.Map NodeID Time
  fetchreach : NodeID × NodeID × View → Option Time
  blockreach : NodeID × View × Block × ValueCertificate → Option Time
  commitreach : NodeID × ValueCertificate → Option Time

abbrev State (Private : Type) :=
  ProofBuilder.AbstractState (ExtraState Private) Node

structure ExtraTransition (Private : Type) where
  priv : Private
  fetchreach : NodeID × NodeID × View → Option Time
  blockreach : NodeID × View × Block × ValueCertificate → Option Time
  commitreach : NodeID × ValueCertificate → Option Time

abbrev Transition (Private Nonce : Type) :=
  AbstractNetwork.Transition ChainStateAPI.Context Nonce
    (ExtraTransition Private)

inductive Task where
  | fetchF (asker : NodeID) (holder : NodeID) (view : View)
  | learnF (learner : NodeID) (holder : NodeID)
  deriving DecidableEq, Repr, Inhabited

structure PrivateCall where
  fetch : Runtime.Message → Option (NodeID × View)
  block : Runtime.Message → Option (View × Block × ValueCertificate)
  commitCert : Runtime.Message → Option ValueCertificate

abbrev sig (PC Private M : Type) :
    ProofBuilder.Sig ChainStateAPI.Parameters PC M where
  ExtraState := ExtraState Private
  ExtraTransition := ExtraTransition Private
  Node := Node
  Context := ChainStateAPI.Context
  Query := ChainStateAPI.Query
  Task := Task
  Pub := Parameters
  toPublic := (·.toPublicParameters)
  paramsOf := (·.params)

abbrev Vertex (PC Private Message Nonce : Type) :=
  ProofBuilder.Vertex (sig PC Private Message) Nonce

def InitNodes (nodes : List (Option Node)) : Prop :=
  ∀ (id : Nat) (node : Node), HonestNode nodes id node → node = initNode

def Init (st : State Private) : Prop :=
  InitNodes st.nodes ∧
  st.extra.clocks = Dafny.Map.empty ∧
  st.extra.fetchreach = (fun _ => none) ∧
  st.extra.blockreach = (fun _ => none) ∧
  st.extra.commitreach = (fun _ => none)

def ClocksOk (st : State Private) : Prop :=
  ∀ id node, HonestNode st.nodes id node →
    ∃ h : id ∈ st.extra.clocks, st.time ≤ st.extra.clocks.get id h + st.delay

def DeadlinesOk (st : State Private) : Prop :=
  (∀ k t, st.extra.fetchreach k = some t → st.time ≤ t) ∧
  (∀ k t, st.extra.blockreach k = some t → st.time ≤ t) ∧
  (∀ k t, st.extra.commitreach k = some t → st.time ≤ t)

def TickOk (st : State Private) : Prop :=
  st.stable = true → ClocksOk st ∧ DeadlinesOk st

def clockAt (st : State Private) (id : NodeID) : Time :=
  if h : id ∈ st.extra.clocks then st.extra.clocks.get id h else 0

def nextClocks (st : State Private) (tr : Transition Private Nonce) :
    Dafny.Map NodeID Time :=
  match tr.base with
  | .local_ dest _ (.timeout ltime) =>
    if ltime ≤ st.time ∧ (dest ∉ st.extra.clocks ∨
        ∃ h : dest ∈ st.extra.clocks, ltime > st.extra.clocks.get dest h)
    then st.extra.clocks.insert dest ltime
    else st.extra.clocks
  | _ => st.extra.clocks

def acceptBlock (pcall : PrivateCall) (ctx : ChainStateAPI.Context)
    (evt : Event) : Option QC :=
  match evt with
  | .message msg _ =>
    match pcall.block msg with
    | some (v, b, cert) =>
      if cert.view = v then
        match ctx.checkCertificate cert () with
        | some val =>
          if HotStuffBlock.blockOfValue val = some b then some (cert, val)
          else none
        | none => none
      else none
    | none => none
  | _ => none

def commitAbove (node : Node) (cert : ValueCertificate) : Bool :=
  match node.commitQC with
  | none => true
  | some (c, _) => decide (cert.view > c.view)

def acceptCommit (pcall : PrivateCall) (ctx : ChainStateAPI.Context)
    (node : Node) (evt : Event) : Option (View × QC) :=
  match evt with
  | .message msg _ =>
    match pcall.commitCert msg with
    | some cert =>
      match ctx.checkCommit cert () with
      | some val =>
        if commitAbove node cert then some (cert.view, cert, val) else none
      | none => none
    | none => none
  | _ => none

def ownMessage (pcall : PrivateCall) (evt : Event) : Bool :=
  match evt with
  | .message msg _ =>
    (pcall.fetch msg).isSome || (pcall.block msg).isSome ||
      (pcall.commitCert msg).isSome
  | _ => false

def acceptEntered (ctx : ChainStateAPI.Context) (node : Node) :
    Option (View × QC) :=
  (ctx.enteredCommit ()).bind fun cert =>
    match ctx.checkCommit cert () with
    | some val =>
      if commitAbove node cert then some (cert.view, cert, val) else none
    | none => none

def C4 (PC : QC → Prop) (ctx : ChainStateAPI.Context) : Prop :=
  ∀ c val, ctx.checkCommit c () = some val → PC (c, val)

def fetchDue (duration : Time) (node : Node) (time : Time) : Option View :=
  match missing node with
  | none => none
  | some v =>
    let due := match node.fetching with
      | none => true
      | some (v', t) => v' != v || decide (t + duration < time)
    if due then some v else none

def fetchedNode (duration : Time) (node : Node) (time : Time) : Node :=
  match fetchDue duration node time with
  | some v => { node with fetching := some (v, time) }
  | none => node

def pushDue (duration : Time) (node : Node) (time : Time) :
    Option ValueCertificate :=
  match node.commitQC with
  | none => none
  | some (c, _) =>
    let due := match node.pushed with
      | none => true
      | some t => decide (t + duration < time)
    if due then some c else none

def timeoutNode (node : Node) (ctx : ChainStateAPI.Context) (time : Time) :
    Node :=
  retarget { applyContext node ctx with time := time }

def stepNode (node : Node) (ctx : ChainStateAPI.Context) (evt : Event)
    (now : Time) : Node :=
  let decided :=
    if ctx.runs () then nowDecided node evt (ctx.committed ()) else none
  { applyContext node ctx with
    time := now,
    frontier := if decided.isSome then node.frontier + 1 else node.frontier }

noncomputable def nextNodeLocal (pcall : PrivateCall)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) (node : Node) : Node :=
  match tr.base with
  | .local_ dest ctx l =>
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    match l with
    | .timeout ltime =>
      if ltime > st.time ∨ node = initNode then
        node
      else
        let time := if ltime > node.time then ltime else node.time
        let node2 := timeoutNode node ctx time
        let node3 := fetchedNode st.extra.params.duration node2 time
        match pushDue st.extra.params.duration node3 time with
        | some _ => { node3 with pushed := some time }
        | none => node3
    | _ =>
      let c := clockAt st dest
      let now := if c > node.time then c else node.time
      let node2 := stepNode node ctx evt now
      let node3 := applyOpt applyLearned
        (applyOpt learnQC node2 (acceptBlock pcall ctx evt))
        (acceptCommit pcall ctx node2 evt)
      if ownMessage pcall evt then retarget node3
      else retarget (applyOpt applyLearned node3 (acceptEntered ctx node3))
  | .global _ => node

noncomputable def nextNode (pcall : PrivateCall) (crypto : Cryptosystem Nonce)
    (st : State Private) (tr : Transition Private Nonce) (id : NodeID)
    (node : Node) : Node :=
  match tr.base with
  | .local_ dest _ _ =>
    if id = dest then nextNodeLocal pcall crypto st tr node else node
  | .global _ => node

def witnessed {K : Type} (w : K → Option Time) (k : K) (time : Time)
    (delay : Time) : Option Time :=
  match w k with
  | some t => if time ≤ t + 1 ∧ t ≤ time + delay then some t else none
  | none => none

def rearm (prev : Option Time) (t : Time) : Time :=
  match prev with
  | some p => if p < t then p else t
  | none => t

def SendsFetch (st : State Private) (tr : Transition Private Nonce)
    (k : NodeID × NodeID × View) : Prop :=
  match tr.base with
  | .local_ dest ctx (.timeout ltime) =>
    let node := st.nodes[dest]!.get!
    let time := if ltime > node.time then ltime else node.time
    k.1 = dest ∧
    k.2.1 < st.nodes.length ∧
    ltime ≤ st.time ∧
    node ≠ initNode ∧
    fetchDue st.extra.params.duration (timeoutNode node ctx time) time =
      some k.2.2
  | _ => False

noncomputable def fetchreachAt (pcall : PrivateCall)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) (k : NodeID × NodeID × View) :
    Option Time :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  let prev := st.extra.fetchreach k
  if ¬ ∃ node, HonestNode st.nodes k.2.1 node then
    none
  else if (match tr.base with
        | .local_ dest _ _ => dest = k.2.1
        | .global _ => False) ∧
      (match evt with
        | .message msg _ => pcall.fetch msg = some (k.1, k.2.2)
        | _ => False) then
    witnessed tr.abs.fetchreach k st.time st.delay
  else if st.stable = true ∧ SendsFetch st tr k then
    some (rearm prev (st.time + st.delay))
  else
    prev

def answerOf (pcall : PrivateCall) (size : NodeID) (node : Node)
    (evt : Event) : Option (NodeID × View × Block × ValueCertificate) :=
  match evt with
  | .message msg _ =>
    match pcall.fetch msg with
    | some (asker, v) =>
      if asker < size then
        match node.store.get? v, node.certs.get? v with
        | some b, some (c, _) => some (asker, v, b, c)
        | _, _ => none
      else none
    | none => none
  | _ => none

def SendsBlock (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) (pcall : PrivateCall)
    (k : NodeID × View × Block × ValueCertificate) : Prop :=
  match tr.base with
  | .local_ dest ctx (.message ..) =>
    let node := st.nodes[dest]!.get!
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    let c := clockAt st dest
    let now := if c > node.time then c else node.time
    answerOf pcall st.nodes.length (stepNode node ctx evt now) evt = some k
  | _ => False

noncomputable def blockreachAt (pcall : PrivateCall)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce)
    (k : NodeID × View × Block × ValueCertificate) : Option Time :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  let prev := st.extra.blockreach k
  if ¬ ∃ node, HonestNode st.nodes k.1 node then
    none
  else if (match tr.base with
        | .local_ dest _ _ => dest = k.1
        | .global _ => False) ∧
      (match evt with
        | .message msg _ => pcall.block msg = some k.2
        | _ => False) then
    witnessed tr.abs.blockreach k st.time st.delay
  else if st.stable = true ∧ SendsBlock crypto st tr pcall k then
    some (rearm prev (st.time + st.delay))
  else
    prev

def SendsCommit (st : State Private) (tr : Transition Private Nonce)
    (k : NodeID × ValueCertificate) : Prop :=
  match tr.base with
  | .local_ dest ctx (.timeout ltime) =>
    let node := st.nodes[dest]!.get!
    let time := if ltime > node.time then ltime else node.time
    (∃ n, HonestNode st.nodes dest n) ∧
    k.1 < st.nodes.length ∧
    ltime ≤ st.time ∧
    node ≠ initNode ∧
    pushDue st.extra.params.duration
      (fetchedNode st.extra.params.duration (timeoutNode node ctx time) time)
      time = some k.2
  | _ => False

noncomputable def commitreachAt (pcall : PrivateCall)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) (k : NodeID × ValueCertificate) :
    Option Time :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  let prev := st.extra.commitreach k
  if ¬ ∃ node, HonestNode st.nodes k.1 node then
    none
  else if (match tr.base with
        | .local_ dest _ _ => dest = k.1
        | .global _ => False) ∧
      (match evt with
        | .message msg _ => pcall.commitCert msg = some k.2
        | _ => False) ∧
      prev.isSome = true then
    witnessed tr.abs.commitreach k st.time st.delay
  else if st.stable = true ∧ SendsCommit st tr k then
    some (rearm prev (st.time + st.delay))
  else
    prev

noncomputable def nextBase (pcall : PrivateCall) (crypto : Cryptosystem Nonce)
    (st : State Private) (tr : Transition Private Nonce) :
    ExtraState Private :=
  match tr.base with
  | .global _ => st.extra
  | .local_ dest _ _ =>
    if ¬ ∃ node, HonestNode st.nodes dest node then
      st.extra
    else
      { st.extra with
        priv := tr.abs.priv,
        clocks := nextClocks st tr,
        fetchreach := fetchreachAt pcall crypto st tr,
        blockreach := blockreachAt pcall crypto st tr,
        commitreach := commitreachAt pcall crypto st tr }

def FetchEnabled (st : State Private) (tr : Transition Private Nonce)
    (asker holder : NodeID) (view : View) : Prop :=
  ∃ anode hnode b cv, HonestNode st.nodes asker anode ∧
    HonestNode st.nodes holder hnode ∧
    missing anode = some view ∧
    hnode.store.get? view = some b ∧
    hnode.certs.get? view = some cv ∧
    HotStuffBlock.blockOfValue cv.2 = some b ∧
    (match tr.base with
      | .local_ d ctx _ => d = asker →
        ∃ val, ctx.checkCertificate cv.1 () = some val ∧
          HotStuffBlock.blockOfValue val = some b
      | .global _ => True) ∧
    st.stable = true

def LearnEnabled (st : State Private) (_tr : Transition Private Nonce)
    (learner holder : NodeID) (cv : QC) : Prop :=
  ∃ lnode hnode, HonestNode st.nodes learner lnode ∧
    HonestNode st.nodes holder hnode ∧
    hnode.commitQC = some cv ∧
    st.stable = true

def Fair (pcall : PrivateCall) (crypto : Cryptosystem Nonce)
    (task : Task) (st : State Private) (tr : Transition Private Nonce) :
    Prop :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  match task with
  | .fetchF asker holder view =>
    FetchEnabled st tr asker holder view →
    match tr.base with
    | .local_ d ctx (.message ..) =>
      d = asker ∧ ∃ cv, acceptBlock pcall ctx evt = some cv ∧
        cv.1.view = view
    | _ => False
  | .learnF learner holder =>
    ∀ cv, LearnEnabled st tr learner holder cv →
    ∃ c, SendsCommit st tr (learner, c) ∧ c.view ≥ cv.1.view

def QueryValidHelper (evt : Event) (query : ChainStateAPI.Query)
    (node : Node) : Prop :=
  query.curView () = node.curView ∧
  (∀ w, query.entryProof w = entryProof node w) ∧
  query.prepareQC () = node.prepareQC ∧
  query.lockedQC () = node.lockedQC.map (·.1) ∧
  query.commitQC () = node.commitQC ∧
  (∀ v, query.blockAt v = node.store.get? v) ∧
  query.frontier () = node.frontier ∧
  (∀ committed, query.nowDecided committed =
    nowDecided node evt committed) ∧
  query.behind () = (missing node).isSome ∧
  query.failures () = node.curView - node.commitEntries

def QueryValid (st : State Private) (id : NodeID) (evt : Event)
    (query : ChainStateAPI.Query) : Prop :=
  ifHonest st.nodes id (QueryValidHelper evt query) True

noncomputable def spec :
    Vertex (Codec.Bytes Message → PrivateCall) Private Message Nonce :=
  ProofBuilder.Vertex.build
    { Init := fun _ _ => Init,
      Tickp := TickOk,
      Qyp := fun _ _ _ => QueryValid,
      extra' := fun crypto codec pcall0 => nextBase (pcall0 codec) crypto,
      node' := fun crypto codec pcall0 => nextNode (pcall0 codec) crypto,
      Fair := fun crypto codec pcall0 => Fair (pcall0 codec) crypto }

abbrev Route (Private Params CNode Message Nonce Prefix : Type) :=
  ProofBuilder.Route Params CNode (ExtraState Private)
    (ExtraTransition Private) Node Message ChainStateAPI.Context Nonce Task
    Prefix

def Reachable (pcall : Codec.Bytes Message → PrivateCall)
    (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members) (codec : Codec.Bytes Message)
    (params : List (Option ChainStateAPI.Parameters))
    (rte : Route Private ChainStateAPI.Parameters CNode Message Nonce Prefix)
    (prog : NetworkAbstraction.Program ChainStateAPI.Parameters CNode Message
      ChainStateAPI.Context)
    (iface : ProofBuilder.Interface CNode Message ChainStateAPI.Query) :
    Prop :=
  ProofBuilder.ReducedConditions crypto addr codec params rte prog iface spec pcall
    none

noncomputable def proofSpec : ProofBuilder.Spec
    (sig (Codec.Bytes Message → PrivateCall) Private Message) Nonce :=
  ProofBuilder.Spec.build { vx := spec }

end AbstractChainState
