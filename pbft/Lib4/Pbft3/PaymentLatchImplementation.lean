import Framework.HonestNode
import Framework.Std.Program.ProgramBuilder
import Lib4.Pbft3.PaymentLatchAPI

namespace PaymentLatchImplementation

def implParamsOk (params : List (Option PaymentLatchAPI.Parameters)) : Prop :=
  ∀ (i : Nat) (p : PaymentLatchAPI.Parameters), HonestNode params i p → p.id = i

structure Node where
  owner : Bool
  busy : Bool
  deriving DecidableEq, Repr, Inhabited

def init (params : PaymentLatchAPI.Parameters) : Node :=
  { owner := params.id == params.user, busy := false }

def empty (params : PaymentLatchAPI.Parameters) (node : Node) : Bool :=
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
    (rt : Runtime.Input Env PaymentLatchAPI.Context LazySig) : Node × Env :=
  match rt.evt with
  | .timeout _ => (node, rt.env)
  | _ =>
    let w := rt.ctx.write ()
    match w with
    | some v => ({ node with busy := v }, rt.env)
    | none => (node, rt.env)

def handle {Env LazySig : Type} (_codec : Codec.Bytes Message) :
    Runtime.Handler Node Env PaymentLatchAPI.Context LazySig :=
  fun (node : Node) (rt : Runtime.Input Env PaymentLatchAPI.Context LazySig) =>
    handleHelper node rt

def interfaceHelper (node : Node) : PaymentLatchAPI.Query :=
  { owner := fun () => node.owner, busy := fun () => node.busy }

def interface {LazySig : Type} (_codec : Codec.Bytes Message) (node : Node)
    (_input : ProgramQuery.Input LazySig) : PaymentLatchAPI.Query :=
  interfaceHelper node

abbrev ProgramT (Env LazySig : Type) :=
  ProgramCodec.ProgramT PaymentLatchAPI.Parameters Node Env Message
    PaymentLatchAPI.Context LazySig

def program {Env LazySig : Type} : ProgramT Env LazySig :=
  { init := PaymentLatchImplementation.init, empty :=
      PaymentLatchImplementation.empty, handle :=
      PaymentLatchImplementation.handle }

abbrev ProgramX (Env LazySig : Type) :=
  ProgramBuilder.Leaf PaymentLatchAPI.Parameters Node Env Message
    PaymentLatchAPI.Context LazySig PaymentLatchAPI.Query

def pp0 : PaymentLatchAPI.Parameters := { user := 0, id := 0 }

def leaf {Env LazySig : Type} : ProgramX Env LazySig :=
  { pp0 := PaymentLatchImplementation.pp0, init :=
      PaymentLatchImplementation.init, empty :=
      PaymentLatchImplementation.empty, handle :=
      PaymentLatchImplementation.handle, iface := interface,
    codec := messageCodec }

end PaymentLatchImplementation
