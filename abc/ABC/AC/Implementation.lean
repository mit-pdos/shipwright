import Async.Std.Program.ProgramBuilder
import Async.NodeRuntime
import Framework.Std.Program.RuntimeLibrary
import ABC.AC.API
import ABC.AC.Message

open Runtime (NodeID Signature)

namespace ACImplementation

abbrev Message := ACMessage.Message

structure Submit where
  value : ByteArray
  signer : NodeID
  sig : Signature
  share : Signature
  deriving DecidableEq, Repr, Inhabited

structure Node where
  params : ACAPI.Parameters
  submitted : Option ByteArray
  submits : List Submit
  confirmed : Option ByteArray
  light : Option ByteArray
  lights : List (ByteArray × Signature)
  alarmed : Option ByteArray
  fulls : List (ByteArray × List (NodeID × Signature))
  detected : Option (List (NodeID × ByteArray))
  notified : Bool
  deriving DecidableEq, Repr, Inhabited

def init (params : ACAPI.Parameters) : Node :=
  { params := params, submitted := none, submits := [], confirmed := none,
    light := none, lights := [], alarmed := none, fulls := [],
    detected := none, notified := false }

def empty (params : ACAPI.Parameters) (node : Node) : Bool :=
  node == init params

abbrev Input (Env LazySig : Type) :=
  Async.NodeRuntime.Input Env ACAPI.Context LazySig

def hasSubmit (submits : List Submit) (j : NodeID) (v : ByteArray) : Bool :=
  submits.any fun s => s.signer == j && s.value == v

def submitsOf (submits : List Submit) (v : ByteArray) : List Submit :=
  submits.filter fun s => s.value == v

def count (submits : List Submit) (v : ByteArray) : Nat :=
  (submitsOf submits v).length

def sharesOf (submits : List Submit) (v : ByteArray) :
    Dafny.Map NodeID Signature :=
  (submitsOf submits v).foldl (fun m s => m.insert s.signer s.share) ∅

def certOf (submits : List Submit) (v : ByteArray) :
    List (NodeID × Signature) :=
  (submitsOf submits v).map fun s => (s.signer, s.sig)

def submitValid (codec : Codec.Bytes Message)
    (verify : Async.NodeRuntime.Verifier)
    (verifyShare : Async.NodeRuntime.Verifier) (size j : NodeID)
    (v : ByteArray) (esigs : List Signature) : Bool :=
  match esigs with
  | [sig, share] =>
    decide (j < size) && verify j (codec.enc (.submit j v)) sig () &&
      verifyShare j (codec.enc (.target v)) share ()
  | _ => false

def fullValid (codec : Codec.Bytes Message)
    (verify : Async.NodeRuntime.Verifier) (size : NodeID) (v : ByteArray)
    (cert : List (NodeID × Signature)) : Bool :=
  decide (ABCCommon.quorum size ≤ cert.length) &&
    decide (cert.map Prod.fst).Nodup &&
    cert.all fun p =>
      decide (p.1 < size) && verify p.1 (codec.enc (.submit p.1 v)) p.2 ()

def checkCulprit (codec : Codec.Bytes Message)
    (verify : Async.NodeRuntime.Verifier) (size j : NodeID)
    (proof : ByteArray) : Bool :=
  match ACAPI.decodeProof proof with
  | some p =>
    decide (j < size) && p.v1 != p.v2 &&
      verify j (codec.enc (.submit j p.v1)) p.sig1 () &&
      verify j (codec.enc (.submit j p.v2)) p.sig2 ()
  | none => false

def culprits (v1 : ByteArray) (c1 : List (NodeID × Signature))
    (v2 : ByteArray) (c2 : List (NodeID × Signature)) :
    List (NodeID × ByteArray) :=
  c1.filterMap fun p =>
    (c2.find? fun q => q.1 == p.1).map fun q =>
      (p.1, ACAPI.encodeProof { v1 := v1, sig1 := p.2, v2 := v2, sig2 := q.2 })

def submitFirst {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (rt : Input Env LazySig) : Node × Env :=
  match node.submitted, rt.ctx.submit () with
  | none, some v =>
    let bytes := codec.enc (.submit node.params.id v)
    let sig := rt.sys.sign bytes
    let share := rt.sys.threshold.signShare (codec.enc (.target v))
    let env := RuntimeLibrary.transmitAll rt.sys.transmit rt.env bytes
      [sig, share] node.params.size
    ({ node with submitted := some v }, env)
  | _, _ => (node, rt.env)

def keepSubmit {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (rt : Input Env LazySig) (esigs : List Signature)
    (j : NodeID) (v : ByteArray) : Node :=
  if node.confirmed.isNone && !hasSubmit node.submits j v &&
      submitValid codec rt.sys.verify rt.sys.threshold.verifyShare
        node.params.size j v esigs then
    match esigs with
    | [sig, share] =>
      { node with
        submits := { value := v, signer := j, sig := sig, share := share } ::
          node.submits }
    | _ => node
  else
    node

def keepLight {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (rt : Input Env LazySig) (v : ByteArray) (ts : Signature) :
    Node :=
  if node.alarmed.isNone && !(node.lights.any fun l => l.1 == v) &&
      rt.sys.threshold.verifyThreshold (codec.enc (.target v)) ts () then
    { node with lights := node.lights ++ [(v, ts)] }
  else
    node

def keepFull {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (rt : Input Env LazySig) (v : ByteArray)
    (cert : List (NodeID × Signature)) : Node :=
  if node.detected.isNone && !(node.fulls.any fun f => f.1 == v) &&
      fullValid codec rt.sys.verify node.params.size v cert then
    { node with fulls := node.fulls ++ [(v, cert)] }
  else
    node

def handleMessage {Env LazySig : Type} (codec : Codec.Bytes Message)
    (pre node : Node) (rt : Input Env LazySig)
    (emsg : Runtime.Message) (esigs : List Signature) : Node :=
  let node :=
    if pre.confirmed.isSome then { node with notified := true } else node
  match codec.dec emsg with
  | some (.submit j v) => keepSubmit codec node rt esigs j v
  | some (.light v ts) => keepLight codec node rt v ts
  | some (.full v cert) => keepFull codec node rt v cert
  | some (.target _) => node
  | some .wake => node
  | none => node

def confirmIfQuorum {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (rt : Input Env LazySig) (env : Env) : Node × Env :=
  match node.submitted with
  | some v =>
    if node.confirmed.isNone &&
        decide (ABCCommon.quorum node.params.size ≤ count node.submits v) then
      let node := { node with confirmed := some v }
      let (node, env) :=
        match rt.sys.threshold.combine (codec.enc (.target v))
            (sharesOf node.submits v) with
        | some ts =>
          ({ node with light := some v },
           RuntimeLibrary.transmitAll rt.sys.transmit env
             (codec.enc (.light v ts)) [] node.params.size)
        | none => (node, env)
      (node, rt.sys.transmit env node.params.id (codec.enc .wake) [])
    else
      (node, env)
  | none => (node, env)

def alarmIfConflict {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (rt : Input Env LazySig) (env : Env) : Node × Env :=
  match node.confirmed with
  | some v =>
    if node.alarmed.isNone && node.lights.any (fun l => l.1 != v) then
      ({ node with alarmed := some v },
       RuntimeLibrary.transmitAll rt.sys.transmit env
         (codec.enc (.full v (certOf node.submits v))) [] node.params.size)
    else
      (node, env)
  | none => (node, env)

def detectIfConflict (node : Node) : Node :=
  if node.detected.isNone then
    match node.fulls with
    | (v1, c1) :: (v2, c2) :: _ =>
      { node with detected := some (culprits v1 c1 v2 c2) }
    | _ => node
  else
    node

def handleHelper {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (rt : Input Env LazySig) : Node × Env :=
  let (node1, env1) := submitFirst codec node rt
  let node2 := match rt.evt with
    | .message emsg esigs => handleMessage codec node node1 rt emsg esigs
    | _ => node1
  let (node3, env3) := confirmIfQuorum codec node2 rt env1
  let (node4, env4) := alarmIfConflict codec node3 rt env3
  (detectIfConflict node4, env4)

def handle {Env LazySig : Type} (codec : Codec.Bytes Message) :
    Async.Runtime.Handler Node Env ACAPI.Context LazySig :=
  fun (node : Node) (rt : Async.Runtime.Input Env ACAPI.Context LazySig) =>
    handleHelper codec node (rt.atNodes node.params.dir)

def interfaceHelper {LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (input : Async.NodeRuntime.QueryInput LazySig) :
    ACAPI.Query :=
  { confirmed := fun () => node.confirmed,
    detected := fun () => node.detected,
    checkCulprit := checkCulprit codec input.sys.verify node.params.size }

def interface {LazySig : Type} (codec : Codec.Bytes Message) (node : Node)
    (input : Async.ProgramQuery.Input LazySig) : ACAPI.Query :=
  interfaceHelper codec node (input.atNodes node.params.dir)

abbrev ProgramX (Env LazySig : Type) :=
  Async.ProgramBuilder.Leaf ACAPI.Parameters Node Env Message ACAPI.Context
    LazySig ACAPI.Query

def pp0 : ACAPI.Parameters := { dir := default, id := 0 }

def leaf {Env LazySig : Type} : ProgramX Env LazySig :=
  { pp0 := ACImplementation.pp0, init := ACImplementation.init,
    empty := ACImplementation.empty, handle := ACImplementation.handle,
    iface := interface, codec := ACMessage.messageCodec }

end ACImplementation
