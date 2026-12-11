import Framework.Std.Program.ProgramBuilder
import FrameworkTest.LatchAPI

namespace LatchImplementation

structure Node where
  owner : Bool
  busy : Bool
  deriving DecidableEq, Repr, Inhabited

def init (params : LatchAPI.Parameters) : Node :=
  { owner := params.id == params.user, busy := false }

def empty (params : LatchAPI.Parameters) (node : Node) : Bool :=
  node == init params

set_option linter.dupNamespace false in
inductive Message where
  | message
  deriving DecidableEq, Repr, Inhabited

def encodeMessage (_msg : Message) : Codec.BytesT :=
  ByteArray.empty

def decodeMessage (data : Codec.BytesT) : Option Message :=
  if data.size = 0 then some Message.message else none

def messageCodec : Codec.Bytes Message :=
  { enc := encodeMessage, dec := decodeMessage }

def handleHelper {Env LazySig : Type} (node : Node)
    (rt : Runtime.Input Env LatchAPI.Context LazySig) : Node × Env :=
  match rt.evt with
  | .timeout _ => (node, rt.env)
  | _ =>
    let w := rt.ctx.write ()
    match w with
    | some v => ({ node with busy := v }, rt.env)
    | none => (node, rt.env)

def handle {Env LazySig : Type} (_codec : Codec.Bytes Message) :
    Runtime.Handler Node Env LatchAPI.Context LazySig :=
  fun (node : Node) (rt : Runtime.Input Env LatchAPI.Context LazySig) =>
    handleHelper node rt

def interfaceHelper (node : Node) : LatchAPI.Query :=
  { owner := fun () => node.owner, busy := fun () => node.busy }

def interface {LazySig : Type} (_codec : Codec.Bytes Message) (node : Node)
    (_input : ProgramQuery.Input LazySig) : LatchAPI.Query :=
  interfaceHelper node

abbrev ProgramT (Env LazySig : Type) :=
  ProgramCodec.ProgramT LatchAPI.Parameters Node Env Message LatchAPI.Context
    LazySig

def program {Env LazySig : Type} : ProgramT Env LazySig :=
  { init := LatchImplementation.init, empty := LatchImplementation.empty,
      handle := LatchImplementation.handle }

abbrev ProgramX (Env LazySig : Type) :=
  ProgramBuilder.Leaf LatchAPI.Parameters Node Env Message LatchAPI.Context
    LazySig LatchAPI.Query

def pp0 : LatchAPI.Parameters := { user := 0, id := 0 }

def leaf {Env LazySig : Type} : ProgramX Env LazySig :=
  { pp0 := LatchImplementation.pp0, init := LatchImplementation.init, empty :=
      LatchImplementation.empty, handle := LatchImplementation.handle,
      iface := interface,
    codec := messageCodec }

end LatchImplementation
