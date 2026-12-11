import Lib4.Pbft3.ParamsQuorum
import Framework.Std.Program.ProgramBuilder
import Lib4.Pbft3.ExecutorAPI
import Lib4.Pbft3.ReplicationServiceAPI

open Runtime (NodeID)
open ProtocolDefinitions (SeqNum)

namespace ExecutorImplementation

def implParamsOk {Machine : Type}
    (params : List (Option (ExecutorAPI.Parameters Machine))) : Prop :=
  ProofBuilder.Params.Identities ExecutorAPI.Parameters.size
    ExecutorAPI.Parameters.id params

abbrev Key := ExecutorAPI.Key

abbrev Counter := ExecutorAPI.Counter

def init {Machine Result : Type} (params : ExecutorAPI.Parameters Machine) :
    ExecutorAPI.Node Machine Result :=
  { params := params, mach := params.init, recent := NatMap.empty,
      height := 0 }

def empty {Machine Result : Type} [DecidableEq Machine] [DecidableEq Result]
    (params : ExecutorAPI.Parameters Machine) (node : ExecutorAPI.Node Machine Result) :
      Bool :=
  node == init params

def encodeMessage (_msg : ExecutorAPI.Message) : Codec.BytesT :=
  ByteArray.empty

def decodeMessage (data : Codec.BytesT) : Option ExecutorAPI.Message :=
  if data.size = 0 then some ExecutorAPI.Message.message else none

def messageCodec : Codec.Bytes ExecutorAPI.Message :=
  { enc := encodeMessage, dec := decodeMessage }

def handleHelper {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    (node : ExecutorAPI.Node A.Machine A.Result)
    (rt : Runtime.Input Env ExecutorAPI.Context LazySig) :
    ExecutorAPI.Node A.Machine A.Result × Env :=
  match rt.evt with
  | .timeout _ => (node, rt.env)
  | _ => (ExecutorAPI.next A node (rt.ctx.cmds ()) (rt.ctx.install ()), rt.env)

def handle {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    (_codec : Codec.Bytes ExecutorAPI.Message) :
    Runtime.Handler (ExecutorAPI.Node A.Machine A.Result) Env ExecutorAPI.Context LazySig :=
  fun (node : ExecutorAPI.Node A.Machine A.Result)
      (rt : Runtime.Input Env ExecutorAPI.Context LazySig) =>
    handleHelper A node rt

def stepR (A : ReplicationServiceAPI.App) (node : ExecutorAPI.Node A.Machine A.Result)
    (install : ExecutorAPI.Install) (cmds : List ExecutorAPI.Command) :
    ExecutorAPI.Node A.Machine A.Result :=
  let r := ExecutorAPI.apply A node.params.dir.dir node.params.allotment
    node.mach node.recent cmds
  ExecutorAPI.installing A.mcodec A.rcodec
    { node with mach := r.1, recent := r.2 } install

theorem stepR_eq (A : ReplicationServiceAPI.App)
    (node : ExecutorAPI.Node A.Machine A.Result) (install : ExecutorAPI.Install)
    (cmds : List ExecutorAPI.Command) :
    stepR A node install cmds = ExecutorAPI.next A node cmds install := rfl

def snapOf (A : ReplicationServiceAPI.App)
    (node : ExecutorAPI.Node A.Machine A.Result) : Runtime.Message :=
  ExecutorAPI.encodeSnapshot A.mcodec A.rcodec node.params.dir.size node.mach
    node.recent

def interfaceHelper (A : ReplicationServiceAPI.App)
    (node : ExecutorAPI.Node A.Machine A.Result) : ExecutorAPI.Query A.Result :=
  { snapshotAfter := ExecutorAPI.snapshotAfter A node,
    allResults := ExecutorAPI.allResults A node }

def interface {LazySig : Type} (A : ReplicationServiceAPI.App)
    (_codec : Codec.Bytes ExecutorAPI.Message) (node : ExecutorAPI.Node A.Machine A.Result)
    (_input : ProgramQuery.Input LazySig) : ExecutorAPI.Query A.Result :=
  interfaceHelper A node

abbrev ProgramX (Env LazySig Machine Result : Type) :=
  ProgramBuilder.Leaf (ExecutorAPI.Parameters Machine)
    (ExecutorAPI.Node Machine Result) Env ExecutorAPI.Message
    ExecutorAPI.Context LazySig (ExecutorAPI.Query Result)

def pp0 {Machine : Type} (init0 : Machine) : ExecutorAPI.Parameters Machine :=
  { size := 0, init := init0, id := 0, allotment := 0, dir := default }

@[inline]
def leaf {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) :
    ProgramX Env LazySig A.Machine A.Result :=
  { pp0 := ExecutorImplementation.pp0 init0, init :=
      ExecutorImplementation.init, empty := ExecutorImplementation.empty,
    handle := ExecutorImplementation.handle A,
    iface := interface A, codec := messageCodec }

end ExecutorImplementation
