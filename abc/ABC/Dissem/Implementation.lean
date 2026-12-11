import Async.Std.Program.ProgramBuilder
import Async.NodeRuntime
import Framework.Std.Program.RuntimeLibrary
import ABC.Dissem.API
import ABC.Dissem.Message

open Runtime (NodeID Signature)

namespace DissemImplementation

abbrev Message := DissemMessage.Message

structure Node where
  params : DissemAPI.Parameters
  proposed : Option ByteArray
  recorded : Option ByteArray
  notified : Bool
  deriving DecidableEq, Repr, Inhabited

def init (params : DissemAPI.Parameters) : Node :=
  { params := params, proposed := none, recorded := none, notified := false }

def empty (params : DissemAPI.Parameters) (node : Node) : Bool :=
  node == init params

abbrev Input (Env LazySig : Type) :=
  Async.NodeRuntime.Input Env DissemAPI.Context LazySig

def proposalValid (codec : Codec.Bytes Message)
    (verify : Async.NodeRuntime.Verifier) (size leader : NodeID)
    (v : ByteArray) (esigs : List Signature) : Bool :=
  match esigs with
  | [sig] =>
    decide (leader < size) && verify leader (codec.enc (.propose v)) sig ()
  | _ => false

def proposeFirst {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (rt : Input Env LazySig) : Node × Env :=
  match node.proposed, rt.ctx.propose () with
  | none, some v =>
    if node.params.id = node.params.leader then
      let bytes := codec.enc (.propose v)
      let env := RuntimeLibrary.transmitAll rt.sys.transmit rt.env bytes
        [rt.sys.sign bytes] node.params.size
      ({ node with proposed := some v }, env)
    else
      (node, rt.env)
  | _, _ => (node, rt.env)

def handleMessage {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (rt : Input Env LazySig) (env : Env)
    (emsg : Runtime.Message) (esigs : List Signature) : Node × Env :=
  let node :=
    if node.recorded.isSome then { node with notified := true } else node
  match codec.dec emsg with
  | some (.propose v) =>
    if node.recorded.isNone && proposalValid codec rt.sys.verify
        node.params.size node.params.leader v esigs then
      ({ node with recorded := some v },
       rt.sys.transmit env node.params.id (codec.enc .wake) [])
    else
      (node, env)
  | _ => (node, env)

def handleHelper {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (rt : Input Env LazySig) : Node × Env :=
  match rt.evt with
  | .message emsg esigs =>
    let (node1, env1) := proposeFirst codec node rt
    handleMessage codec node1 rt env1 emsg esigs
  | .interrupt => proposeFirst codec node rt

def handle {Env LazySig : Type} (codec : Codec.Bytes Message) :
    Async.Runtime.Handler Node Env DissemAPI.Context LazySig :=
  fun (node : Node) (rt : Async.Runtime.Input Env DissemAPI.Context LazySig) =>
    handleHelper codec node (rt.atNodes node.params.dir)

def interface {LazySig : Type} (_codec : Codec.Bytes Message) (node : Node)
    (_input : Async.ProgramQuery.Input LazySig) : DissemAPI.Query :=
  { recorded := fun () => node.recorded }

abbrev ProgramX (Env LazySig : Type) :=
  Async.ProgramBuilder.Leaf DissemAPI.Parameters Node Env Message
    DissemAPI.Context LazySig DissemAPI.Query

def pp0 : DissemAPI.Parameters := { leader := 0, dir := default, id := 0 }

def leaf {Env LazySig : Type} : ProgramX Env LazySig :=
  { pp0 := DissemImplementation.pp0, init := DissemImplementation.init,
    empty := DissemImplementation.empty, handle := DissemImplementation.handle,
    iface := interface, codec := DissemMessage.messageCodec }

end DissemImplementation
