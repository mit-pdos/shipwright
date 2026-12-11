import Lib4.Pbft3.ParamsQuorum
import Framework.Std.Program.ProgramBuilder
import Lib4H.HotStuff.ChainStateAPI

open Runtime (NodeID Time Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)

namespace ChainStateImplementation

def implParamsOk (params : List (Option ChainStateAPI.Parameters)) : Prop :=
  ProofBuilder.Params.Identities ChainStateAPI.Parameters.size
    ChainStateAPI.Parameters.id params ∧
    ∃ (i : Nat) (p : ChainStateAPI.Parameters), HonestNode params i p

def implParamsOkAt (dir : Runtime.Directory)
    (params : List (Option ChainStateAPI.Parameters)) : Prop :=
  implParamsOk params ∧
    ProofBuilder.Params.DirectoryAt ChainStateAPI.Parameters.dir dir params

structure Node where
  params : ChainStateAPI.Parameters
  time : Time
  curView : View
  entry : ViewProof
  commitEntries : Nat
  prepareQC : Option (ValueCertificate × ViewValue)
  lockedQC : Option (ValueCertificate × ViewValue)
  store : Dafny.Map View HotStuffBlock.Block
  certs : Dafny.Map View (ValueCertificate × ViewValue)
  commitQC : Option (ValueCertificate × ViewValue)
  frontier : Nat
  fetching : Option (View × Time)
  pushed : Option Time
  target : Option (ValueCertificate × ViewValue)
  decidedQC : Option (ValueCertificate × ViewValue)
  deriving DecidableEq, Repr, Inhabited

def init (params : ChainStateAPI.Parameters) : Node :=
  { params := params,
    time := 0,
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

def empty (params : ChainStateAPI.Parameters) (node : Node) : Bool :=
  node == init params

inductive Message where
  | fetch (asker : NodeID) (view : View)
  | block (view : View) (block : HotStuffBlock.Block) (cert : ValueCertificate)
  | commitCert (cert : ValueCertificate)
  deriving DecidableEq, Repr, Inhabited

def encodeMessage (msg : Message) : Codec.BytesT :=
  match msg with
  | .fetch asker view =>
    [0].toByteArray ++ StreamCodec.encodeNat asker ++ StreamCodec.encodeNat view
  | .block view block cert =>
    let bytes := HotStuffBlock.encodeBlock block
    [1].toByteArray ++ StreamCodec.encodeNat view ++
      StreamCodec.encodeNat bytes.size ++ bytes ++
      ProtocolDefinitions.encodeValueCertificate cert
  | .commitCert cert =>
    [2].toByteArray ++ ProtocolDefinitions.encodeValueCertificate cert

def decodeMessage (data : Codec.BytesT) : Option Message :=
  if h : data.size < 2 then
    none
  else if data[0]'(by omega) = 0 then
    let r1 := StreamCodec.decodeNat (data.drop 1)
    if r1.2.size < 1 then
      none
    else
      some (.fetch r1.1 (StreamCodec.decodeNat r1.2).1)
  else if data[0]'(by omega) = 1 then
    let r1 := StreamCodec.decodeNat (data.drop 1)
    if r1.2.size < 1 then
      none
    else
      let r2 := StreamCodec.decodeNat r1.2
      if r2.2.size < r2.1 then
        none
      else
        match HotStuffBlock.decodeBlock (r2.2.take r2.1) with
        | none => none
        | some block =>
          match ProtocolDefinitions.decodeValueCertificate (r2.2.drop r2.1) with
          | none => none
          | some cert => some (.block r1.1 block cert)
  else if data[0]'(by omega) = 2 then
    match ProtocolDefinitions.decodeValueCertificate (data.drop 1) with
    | none => none
    | some cert => some (.commitCert cert)
  else
    none

def messageCodec : Codec.Bytes Message :=
  { enc := encodeMessage, dec := decodeMessage }

def learnQC (node : Node) (cv : ValueCertificate × ViewValue) : Node :=
  let cert := cv.1
  let prepareQC := match node.prepareQC with
    | none => some cv
    | some (p, _) => if cert.view > p.view then some cv else node.prepareQC
  match HotStuffBlock.blockOfValue cv.2 with
  | none => { node with prepareQC := prepareQC }
  | some b =>
    let certs :=
      if node.certs.contains cert.view then node.certs
      else node.certs.insert cert.view cv
    { node with prepareQC := prepareQC,
                store := node.store.insert cert.view b, certs := certs }

def learnLock (node : Node) (cv : ValueCertificate × ViewValue) : Node :=
  match node.lockedQC with
  | none => { node with lockedQC := some cv }
  | some (l, _) =>
    if cv.1.view > l.view then { node with lockedQC := some cv } else node

def learnCommit (node : Node) (cv : ValueCertificate × ViewValue) : Node :=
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

def applyOpt {α : Type} (f : Node → α → Node) (node : Node) : Option α → Node
  | none => node
  | some a => f node a

def applyCommitted (node : Node) (c : View × ValueCertificate × ViewValue) :
    Node :=
  learnCommit (learnLock (learnQC node c.2) c.2) c.2

def applyLearned (node : Node) (c : View × ValueCertificate × ViewValue) : Node :=
  learnCommit (learnQC node c.2) c.2

def applyPrecommitted (node : Node)
    (c : View × ValueCertificate × ViewValue) : Node :=
  learnLock (learnQC node c.2) c.2

def applyPrepared (node : Node) (c : View × ValueCertificate × ViewValue) :
    Node :=
  learnQC node c.2

def applyContext (node : Node) (ctx : ChainStateAPI.Context) : Node :=
  let n1 := applyOpt learnQC node (ctx.proposalQC ())
  let n2 := applyOpt applyPrepared n1 (ctx.prepared ())
  let n3 := applyOpt applyPrecommitted n2 (ctx.precommitted ())
  let n4 := applyOpt applyCommitted n3 (ctx.committed ())
  let n5 := applyOpt learnQC n4 (ctx.enteredQC ())
  applyOpt enter n5 (ctx.entered ())

def applyDecisionInputs (node : Node)
    (committed : Option (View × ValueCertificate × ViewValue)) : Node :=
  applyOpt applyCommitted node committed

def learnFetched (node : Node) (cv : ValueCertificate × ViewValue) : Node :=
  learnQC node cv

def heightViewFrom (store : Dafny.Map View HotStuffBlock.Block) (v : View)
    (blk : HotStuffBlock.Block) (h : Nat) : Option View :=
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

def missingFrom (store : Dafny.Map View HotStuffBlock.Block)
    (blk : HotStuffBlock.Block) (target : Nat) : Option View :=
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

def decidedAt (node : Node) : Option (Nat × HotStuffBlock.Block) :=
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

def nowDecidedOf (node : Node) (evt : Event)
    (committed : Option (View × ValueCertificate × ViewValue)) :
    Option (Nat × HotStuffBlock.Block) :=
  match evt with
  | .timeout _ => none
  | _ => decidedAt (applyDecisionInputs node committed)

def higherQC (cur new : Option (ValueCertificate × ViewValue)) :
    Option (ValueCertificate × ViewValue) :=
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

def commitAbove (node : Node) (cert : ValueCertificate) : Bool :=
  match node.commitQC with
  | none => true
  | some (c, _) => decide (cert.view > c.view)

def learnPushed (node : Node) (ctx : ChainStateAPI.Context)
    (cert : ValueCertificate) : Node :=
  match ctx.checkCommit cert () with
  | some val =>
    if commitAbove node cert then applyLearned node (cert.view, cert, val)
    else node
  | none => node

def learnEntered (node : Node) (ctx : ChainStateAPI.Context) : Node :=
  match ctx.enteredCommit () with
  | some cert => learnPushed node ctx cert
  | none => node

def applyMessage {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (rt : NodeRuntime.Input Env ChainStateAPI.Context LazySig) :
    Node × Env :=
  match rt.evt with
  | .message emsg _ =>
    match codec.dec emsg with
    | some (.fetch asker v) =>
      if asker < node.params.size then
        match node.store.get? v, node.certs.get? v with
        | some b, some (c, _) =>
          (node, rt.sys.transmit rt.env asker (codec.enc (.block v b c)) [])
        | _, _ => (node, rt.env)
      else
        (node, rt.env)
    | some (.block v b cert) =>
      if cert.view = v then
        match rt.ctx.checkCertificate cert () with
        | some val =>
          if HotStuffBlock.blockOfValue val == some b then
            (learnFetched node (cert, val), rt.env)
          else
            (node, rt.env)
        | none => (node, rt.env)
      else
        (node, rt.env)
    | some (.commitCert cert) => (learnPushed node rt.ctx cert, rt.env)
    | none => (node, rt.env)
  | _ => (node, rt.env)

def sendFetch {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (sys : NodeRuntime.Procedures Env LazySig) (env : Env)
    (time : Time) : Node × Env :=
  match missing node with
  | none => (node, env)
  | some v =>
    let due := match node.fetching with
      | none => true
      | some (v', t) => v' != v || decide (t + node.params.duration < time)
    if due then
      let msg := codec.enc (.fetch (asker := node.params.id) (view := v))
      ({ node with fetching := some (v, time) },
        RuntimeLibrary.transmitAll sys.transmit env msg [] node.params.size)
    else
      (node, env)

def sendCommit {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (sys : NodeRuntime.Procedures Env LazySig) (env : Env)
    (time : Time) : Node × Env :=
  match node.commitQC with
  | none => (node, env)
  | some (c, _) =>
    let due := match node.pushed with
      | none => true
      | some t => decide (t + node.params.duration < time)
    if due then
      let msg := codec.enc (.commitCert (cert := c))
      ({ node with pushed := some time },
        RuntimeLibrary.transmitAll sys.transmit env msg [] node.params.size)
    else
      (node, env)

def handleStep {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (rt : NodeRuntime.Input Env ChainStateAPI.Context LazySig) :
    Node × Env :=
  let time := match rt.evt with
    | .timeout etime => if etime > node.time then etime else node.time
    | _ => if rt.sys.clock () > node.time then rt.sys.clock () else node.time
  let decided :=
    if rt.ctx.runs () then nowDecidedOf node rt.evt (rt.ctx.committed ())
    else none
  let node1 := applyContext node rt.ctx
  let node2 := { node1 with
    time := time,
    frontier := if decided.isSome then node.frontier + 1 else node.frontier }
  let (node3, env) := applyMessage codec node2 rt
  match rt.evt with
  | .timeout _ =>
    let (node4, env2) := sendFetch codec (retarget node3) rt.sys env time
    sendCommit codec node4 rt.sys env2 time
  | .message emsg _ =>
    if (codec.dec emsg).isSome then (retarget node3, env)
    else (retarget (learnEntered node3 rt.ctx), env)
  | _ => (retarget (learnEntered node3 rt.ctx), env)

def handleHelper {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (rt : NodeRuntime.Input Env ChainStateAPI.Context LazySig) :
    Node × Env :=
  match rt.evt with
  | .timeout _ =>
    if empty node.params node then (node, rt.env)
    else handleStep codec node rt
  | _ => handleStep codec node rt

def entryProof (node : Node) (w : View) : Option ViewProof :=
  if w = node.curView then some node.entry
  else if w = 0 then some HotStuffBlock.entryGenesis
  else none

def interface {LazySig : Type} (_codec : Codec.Bytes Message) (node : Node)
    (input : ProgramQuery.Input LazySig) : ChainStateAPI.Query :=
  { curView := fun () => node.curView,
    entryProof := entryProof node,
    prepareQC := fun () => node.prepareQC,
    lockedQC := fun () => node.lockedQC.map (·.1),
    commitQC := fun () => node.commitQC,
    blockAt := fun v => node.store.get? v,
    frontier := fun () => node.frontier,
    nowDecided := nowDecidedOf node input.evt,
    behind := fun () => (missing node).isSome,
    failures := fun () => node.curView - node.commitEntries }

def handle {Env LazySig : Type} (codec : Codec.Bytes Message) :
    Runtime.Handler Node Env ChainStateAPI.Context LazySig :=
  fun (node : Node) (rt : Runtime.Input Env ChainStateAPI.Context LazySig) =>
    handleHelper codec node (rt.atNodes node.params.dir)

abbrev ProgramT (Env LazySig : Type) :=
  ProgramCodec.ProgramT ChainStateAPI.Parameters Node Env Message
    ChainStateAPI.Context LazySig

def program {Env LazySig : Type} : ProgramT Env LazySig :=
  { init := ChainStateImplementation.init,
    empty := ChainStateImplementation.empty,
    handle := ChainStateImplementation.handle }

abbrev ProgramX (Env LazySig : Type) :=
  ProgramBuilder.Leaf ChainStateAPI.Parameters Node Env Message
    ChainStateAPI.Context LazySig ChainStateAPI.Query

def pp0 : ChainStateAPI.Parameters := { duration := 0, dir := default, id := 0 }

def leaf {Env LazySig : Type} : ProgramX Env LazySig :=
  { pp0 := ChainStateImplementation.pp0,
    init := ChainStateImplementation.init,
    empty := ChainStateImplementation.empty,
    handle := ChainStateImplementation.handle,
    iface := interface,
    codec := messageCodec }

instance instIds : ProofBuilder.Params.Ids ChainStateAPI.Parameters :=
  ⟨ChainStateAPI.Parameters.dir, ChainStateAPI.Parameters.id⟩

theorem implParamsOk_of_uie {dir : Runtime.Directory}
    {params : List (Option ChainStateAPI.Parameters)}
    (h : ProofBuilder.Params.UIE dir params) : implParamsOkAt dir params :=
  h

end ChainStateImplementation
