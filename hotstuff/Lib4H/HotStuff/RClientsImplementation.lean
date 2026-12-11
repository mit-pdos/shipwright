import Lib4.Pbft3.ParamsQuorum
import Framework.Std.Program.ProgramBuilder
import Lib4.Pbft3.ClientValueCodec
import Lib4H.HotStuff.RClientsAPI
import Mathlib.Data.Erased

open Runtime (NodeID Time Event Signature Future)
open ProtocolDefinitions (SeqNum View ViewProof Value)

namespace RClientsImplementation

def implParamsOk (params : List (Option RClientsAPI.Parameters)) : Prop :=
  ProofBuilder.Params.Identities RClientsAPI.Parameters.size
      RClientsAPI.Parameters.id params ∧
    ProofBuilder.Params.HonestQuorum params

def implParamsOkAt (dir : Runtime.Directory)
    (params : List (Option RClientsAPI.Parameters)) : Prop :=
  implParamsOk params ∧
    ProofBuilder.Params.DirectoryAt RClientsAPI.Parameters.dir dir params

abbrev Key := RClientsAPI.Key

abbrev Counter := RClientsAPI.Counter

structure Node where
  params : RClientsAPI.Parameters
  held : Dafny.Map Key (Value × ViewProof)
  arrivals : List Key
  inflight : Dafny.Map Key View
  load : Nat
  allocation : Dafny.Map NodeID Nat
  proposedIn : Option View
  decided : Dafny.Map Key SeqNum
  ledger : ExecutionLedger.Ledger
  castsG : Erased (Set RClientsAPI.Cast)

instance : Repr Node :=
  ⟨fun n _ => s!"<rclients node {n.params.id}: load {n.load}, " ++
    s!"exec {n.ledger.exec}>"⟩

def init (params : RClientsAPI.Parameters) : Node :=
  { params := params,
    held := Dafny.Map.empty,
    arrivals := [],
    inflight := Dafny.Map.empty,
    load := 0,
    allocation := Dafny.Map.empty,
    proposedIn := none,
    decided := Dafny.Map.empty,
    ledger := ExecutionLedger.init,
    castsG := Erased.mk ∅ }

instance : Inhabited Node := ⟨init default⟩

def empty (params : RClientsAPI.Parameters) (node : Node) : Bool :=
  false

def allocation (node : Node) (src : NodeID) : Nat :=
  if h : src ∈ node.allocation then node.allocation.get src h else 0

inductive Message where
  | relay (proof : ViewProof)
  deriving DecidableEq, Repr, Inhabited

def encodeMessage (msg : Message) : Codec.BytesT :=
  match msg with
  | .relay proof => [5].toByteArray ++ proof

def decodeMessage (data : Codec.BytesT) : Option Message :=
  if h : data.size < 1 then
    none
  else if data[0]'(by omega) = 5 then
    some (.relay (data.drop 1))
  else
    none

def messageCodec : Codec.Bytes Message :=
  { enc := encodeMessage, dec := decodeMessage }

def stepLedger (node : Node) (wf : Runtime.Message → Bool)
    (d : ExecutionLedger.Decision) (run : Bool) :
    ExecutionLedger.Ledger × List ExecutionLedger.Command × List Key :=
  ExecutionLedger.step wf node.params.issuers 0 node.ledger d run

def castsAfter (params : RClientsAPI.PublicParameters)
    (casts : Set RClientsAPI.Cast) (l l' : ExecutionLedger.Ledger)
    (snap : Runtime.Message) : Set RClientsAPI.Cast :=
  if ExecutionLedger.reaches l l' params.period = true then
    casts ∪ {(l'.exec, ExecutionLedger.counters l' params.issuers, snap)}
  else casts

def remove (xs : List Key) (key : Key) : List Key :=
  if h : xs.length = 0 then
    []
  else
    (if xs[0]'(by omega) = key then [] else [xs[0]'(by omega)]) ++
        remove (xs.drop 1) key
termination_by xs.length
decreasing_by simp; omega

def releaseKey (node : Node) (key : Key) : Node :=
  if key ∈ node.held then
    { node with
      held := node.held.erase key,
      arrivals := remove node.arrivals key,
      inflight := node.inflight.erase key,
      load := if node.load > 0 then node.load - 1 else 0,
      allocation := node.allocation.insert key.1
        (if RClientsImplementation.allocation node key.1 >
            0 then RClientsImplementation.allocation node key.1 - 1 else 0) }
  else
    node

def release (node : Node) (keys : List Key) : Node :=
  if h : keys.length = 0 then
    node
  else
    release (releaseKey node (keys[0]'(by omega))) (keys.drop 1)
termination_by keys.length
decreasing_by simp; omega

def unflightDecided (node : Node) (d : Option (Nat × Option Key)) : Node :=
  match d with
  | some (_, some key) => { node with inflight := node.inflight.erase key }
  | _ => node

def noteDecided (decided : Dafny.Map Key SeqNum)
    (d : Option (Nat × Option Key)) (exec : SeqNum) : Dafny.Map Key SeqNum :=
  let decided1 := match d with
    | some (h, some key) => decided.insert key h
    | _ => decided
  if decided1.size == 0 then decided1
  else decided1.filter (fun key => decide (decided1.getD key 0 ≥ exec))

def mark (node : Node) (p : Option (View × Option Key)) : Node :=
  match p with
  | none => node
  | some (v, okey) =>
    let node1 := { node with proposedIn := some v }
    match okey with
    | some key =>
      if node1.held.contains key then
        { node1 with inflight := node1.inflight.insert key v }
      else
        node1
    | none => node1

def offered (codec : Codec.Bytes Message) (evt : Event)
    (incoming : Unit → Option CoreAPI.Candidate)
    (readRequest : ViewProof → Option CoreAPI.Candidate) :
    Option CoreAPI.Candidate :=
  match evt with
  | .interrupt => incoming ()
  | .message emsg _ =>
    match codec.dec emsg with
    | some (.relay proof) => readRequest proof
    | none => none
  | _ => none

def admits (node : Node) (expected : RClientsAPI.ExpectedQ)
    (wellformed : Runtime.Message → Bool) (c : CoreAPI.Candidate) :
    Option (Key × Value × ViewProof) :=
  let src := c.key.1
  let cnt := c.key.2
  if src ≥ node.params.issuers then
    none
  else if c.key ∈ node.held then
    none
  else if cnt < expected src then
    none
  else if !wellformed (ClientValueCodec.decode c.val).pay then
    none
  else if node.load ≥ node.params.capacity then
    none
  else if allocation node src ≥ node.params.allotment then
    none
  else if !c.ok () then
    none
  else
    some (c.key, c.val, c.proof)

def candidate (codec : Codec.Bytes Message) (node : Node) (evt : Event)
    (incoming : Unit → Option CoreAPI.Candidate)
    (readRequest : ViewProof → Option CoreAPI.Candidate)
    (expected : RClientsAPI.ExpectedQ) (wellformed : Runtime.Message → Bool) :
    Option (Key × Value × ViewProof) :=
  match offered codec evt incoming readRequest with
  | some c => admits node expected wellformed c
  | none => none

def leaderOf (node : Node) (view : View) : NodeID :=
  ProtocolDefinitions.leader (leader0 := node.params.leader0)
    (size := node.params.size) (view := view)

def admit_ {Env LazySig : Type} (codec : Codec.Bytes Message) (node : Node)
    (rt : NodeRuntime.Input Env RClientsAPI.Context LazySig)
    (expected : RClientsAPI.ExpectedQ) (env : Env) : Node × Env :=
  let c := candidate codec node rt.evt rt.ctx.incoming rt.ctx.readRequest
    expected rt.ctx.wellformed
  match c with
  | none => (node, env)
  | some (key, val, proof) =>
    let node' :=
      { node with
        held := node.held.insert key (val, proof),
        arrivals := node.arrivals ++ [key],
        load := node.load + 1,
        allocation := node.allocation.insert key.1
            (RClientsImplementation.allocation node key.1 + 1) }
    let leader := leaderOf node (rt.ctx.curView ())
    let env' :=
      if leader != node.params.id then
        rt.sys.transmit env leader (codec.enc (.relay (proof := proof))) []
      else
        env
    (node', env')

def relayHeld {Env LazySig : Type} (codec : Codec.Bytes Message) (node : Node)
    (sys : NodeRuntime.Procedures Env LazySig) (env : Env)
    (expected : RClientsAPI.ExpectedQ) (view : View) (i : Nat) : Env :=
  if h : i ≥ node.arrivals.length then
    env
  else
    let key := node.arrivals[i]'(by omega)
    let leader := leaderOf node view
    let env' :=
      if node.held.contains key && key.2 == expected key.1 &&
        leader != node.params.id then
        sys.transmit env leader
            (codec.enc (.relay (proof := (node.held.get! key).2))) []
      else
        env
    relayHeld codec node sys env' expected view (i + 1)
termination_by node.arrivals.length - i
decreasing_by omega

def handleStep {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (rt : NodeRuntime.Input Env RClientsAPI.Context LazySig) :
    Node × Env :=
  let s := stepLedger node rt.ctx.wellformed (rt.ctx.record ()) (rt.ctx.run ())
  let expected := ExecutionLedger.expected s.1
  let node1 := release node s.2.2
  let node2 := unflightDecided node1 (rt.ctx.decided ())
  let (node3, env3) := admit_ codec node2 rt expected rt.env
  let node4 := mark node3 (rt.ctx.proposed ())
  let env4 :=
    match rt.ctx.entered () with
    | some v => relayHeld codec node4 rt.sys env3 expected v 0
    | none => env3
  ({ node4 with ledger := s.1,
                decided := noteDecided node4.decided (rt.ctx.decided ())
                  s.1.exec,
                castsG := Erased.mk (castsAfter node.params.toPublicParameters
                  node.castsG.out node.ledger s.1 (rt.ctx.snapshot ())) },
    env4)

def handleHelper {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (rt : NodeRuntime.Input Env RClientsAPI.Context LazySig) :
    Node × Env :=
  match rt.evt with
  | .timeout _ => (node, rt.env)
  | _ => handleStep codec node rt

def handle {Env LazySig : Type} (codec : Codec.Bytes Message) :
    Runtime.Handler Node Env RClientsAPI.Context LazySig :=
  fun (node : Node) (rt : Runtime.Input Env RClientsAPI.Context LazySig) =>
    handleHelper codec node (rt.atNodes node.params.dir)

theorem handleHelper_timeout {Env LazySig : Type}
    (codec : Codec.Bytes Message) (node : Node)
    (rt : NodeRuntime.Input Env RClientsAPI.Context LazySig) (t : Time)
    (h : rt.evt = .timeout t) :
    handleHelper codec node rt = (node, rt.env) := by
  unfold handleHelper
  rw [h]

def firstProposable (node : Node) (view : View)
    (expected : RClientsAPI.ExpectedQ) (i : Nat) :
    Option (Value × ViewProof × Key) :=
  if h : i ≥ node.arrivals.length then
    none
  else
    let key := node.arrivals[i]'(by omega)
    let flying := match node.inflight.get? key with
      | some v => decide (v ≥ view)
      | none => false
    if node.held.contains key && !flying && !node.decided.contains key &&
        key.2 == expected key.1 then
      some ((node.held.get! key).1, (node.held.get! key).2, key)
    else
      firstProposable node view expected (i+1)
termination_by node.arrivals.length - i
decreasing_by omega

def heldRequest (node : Node) (view : View)
    (expected : RClientsAPI.ExpectedQ) : Option (Value × ViewProof × Key) :=
  firstProposable node view expected 0

def proposedIn (node : Node) (_ : Unit) : Option View :=
  node.proposedIn

def packRequest (p : ViewProof) (v : Value) : ViewProof :=
  RuntimeLibrary.packPair p v

def unpackRequest (q : ViewProof) : Option (ViewProof × Value) :=
  RuntimeLibrary.unpackPair q

def valueOfRequest (q : ViewProof) : Value :=
  match unpackRequest q with
  | some (_, v) => v
  | none => ByteArray.empty

def delivered (node : Node) (wf : (Runtime.Message → Bool))
    (d : ExecutionLedger.Decision) : List ExecutionLedger.Command :=
  (stepLedger node wf d true).2.1

def executed (node : Node) (wf : (Runtime.Message → Bool))
    (d : ExecutionLedger.Decision) : List Key :=
  (stepLedger node wf d true).2.2

def expectedQ (node : Node) : RClientsAPI.ExpectedQ :=
  fun (src : NodeID) => ExecutionLedger.expected node.ledger src

def expectedAfterQ (node : Node) (wf : (Runtime.Message → Bool))
    (d : ExecutionLedger.Decision) : RClientsAPI.ExpectedQ :=
  fun (src : NodeID) =>
  ExecutionLedger.expected (stepLedger node wf d true).1 src

def progressAfterQ (node : Node) (wf : (Runtime.Message → Bool))
    (d : ExecutionLedger.Decision) : SeqNum :=
  (stepLedger node wf d true).1.exec

def self (node : Node) (_ : Unit) : NodeID :=
  node.params.id

def progress (node : Node) (_ : Unit) : SeqNum :=
  node.ledger.exec

def recorded (node : Node) (num : SeqNum) : Bool :=
  node.ledger.log.contains num

def hi (node : Node) (_ : Unit) : SeqNum :=
  node.ledger.hi

def leads (node : Node) (view : View) : Bool :=
  leaderOf node view == node.params.id

def holds (node : Node) (view : View) : Bool :=
  (heldRequest node view (expectedQ node)).isSome

def interfaceHelper {LazySig : Type} (node : Node)
    (_ : NodeRuntime.QueryInput LazySig) : RClientsAPI.Query :=
  { heldRequest := RClientsImplementation.heldRequest node,
    proposedIn := RClientsImplementation.proposedIn node,
    requestValue := valueOfRequest,
    delivered := RClientsImplementation.delivered node,
    executed := RClientsImplementation.executed node,
    expected := expectedQ node,
    expectedAfter := expectedAfterQ node,
    progress := RClientsImplementation.progress node,
    recorded := RClientsImplementation.recorded node,
    hi := RClientsImplementation.hi node,
    progressAfter := progressAfterQ node,
    self := RClientsImplementation.self node,
    holds := RClientsImplementation.holds node,
    leads := RClientsImplementation.leads node }

def interface {LazySig : Type} (_ : Codec.Bytes Message) (node : Node)
    (input : ProgramQuery.Input LazySig) : RClientsAPI.Query :=
  interfaceHelper node (input.atNodes node.params.dir)

abbrev ProgramT (Env LazySig : Type) :=
  ProgramCodec.ProgramT RClientsAPI.Parameters Node Env Message
    RClientsAPI.Context LazySig

def program {Env LazySig : Type} : ProgramT Env LazySig :=
  { init := RClientsImplementation.init, empty :=
      RClientsImplementation.empty, handle :=
      RClientsImplementation.handle }

abbrev ProgramX (Env LazySig : Type) :=
  ProgramBuilder.Leaf RClientsAPI.Parameters Node Env Message
    RClientsAPI.Context LazySig RClientsAPI.Query

def pp0 : RClientsAPI.Parameters :=
  { dir := default, capacity := 0, allotment := 0, period := 0, window := 0,
    issuers := 0, leader0 := 0, id := 0 }

def leaf {Env LazySig : Type} : ProgramX Env LazySig :=
  { pp0 := RClientsImplementation.pp0, init :=
      RClientsImplementation.init, empty := RClientsImplementation.empty,
      handle := RClientsImplementation.handle, iface := interface,
    codec := messageCodec }

instance instIds : ProofBuilder.Params.Ids RClientsAPI.Parameters :=
  ⟨RClientsAPI.Parameters.dir, RClientsAPI.Parameters.id⟩

theorem implParamsOk_of_ui {dir : Runtime.Directory}
    {params : List (Option RClientsAPI.Parameters)}
    (h : ProofBuilder.Params.UI dir params) : implParamsOkAt dir params :=
  h

end RClientsImplementation
