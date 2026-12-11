import Lib4.Pbft3.ParamsQuorum
import Framework.Std.Program.ProgramBuilder
import Lib4.Pbft3.PreprepareAPI

open Runtime (NodeID Signature Future)
open NodeRuntime (Verifier)
open ProtocolDefinitions (ViewValue ViewProof ValueCertificate)

namespace PreprepareImplementation

def implParamsOk (params : List (Option PreprepareAPI.Parameters)) : Prop :=
  ProofBuilder.Params.Identities PreprepareAPI.Parameters.size
    PreprepareAPI.Parameters.id params ∧
    ∃ (i : Nat) (p : PreprepareAPI.Parameters), HonestNode params i p

def implParamsOkAt (dir : Runtime.Directory)
    (params : List (Option PreprepareAPI.Parameters)) : Prop :=
  implParamsOk params ∧
    ProofBuilder.Params.DirectoryAt PreprepareAPI.Parameters.dir dir params

structure Node where
  params : PreprepareAPI.Parameters
  send : Option (ViewValue × Option ValueCertificate × ViewProof)
  recv : Option (ViewValue × Option ValueCertificate × ViewProof)
  sdig : Runtime.Message := ByteArray.empty
  deriving DecidableEq, Repr, Inhabited

def leader (node : Node) : NodeID :=
  ProtocolDefinitions.leader (leader0 := node.params.leader0)
    (size := node.params.size) (view := node.params.view)

def init (params : PreprepareAPI.Parameters) : Node :=
  { params := params, send := none, recv := none, sdig := ByteArray.empty }

def empty (params : PreprepareAPI.Parameters) (node : Node) : Bool :=
  node == init params

inductive Message where
  | proposal (pay : ViewProof)
  | rawDigest (d : Runtime.Message)
  deriving DecidableEq, Repr, Inhabited

def encodeMessage (msg : Message) : Codec.BytesT :=
  match msg with
  | .proposal pay => [0].toByteArray ++ pay
  | .rawDigest d => [1].toByteArray ++ d

def decodeMessage (data : Codec.BytesT) : Option Message :=
  if h : data.size < 1 then none
  else if data[0]'(by omega) = 0 then some (.proposal (data.drop 1))
  else if data[0]'(by omega) = 1 then some (.rawDigest (data.drop 1))
  else none

def decodeMessageAt (data : Codec.BytesT) (i : Nat) : Option Message :=
  if h : i < data.size then
    if data[i] = 0 then some (.proposal (data.drop (i + 1)))
    else if data[i] = 1 then some (.rawDigest (data.drop (i + 1)))
    else none
  else none

theorem decodeMessageAt_spec (data : Codec.BytesT) (i : Nat) :
    decodeMessageAt data i = decodeMessage (data.drop i) := by
  unfold decodeMessage decodeMessageAt
  by_cases h0 : i < data.size
  · have h0' : ¬ data.size - i < 1 := by omega
    simp [h0, h0', ByteArray.getElem_drop, ByteArray.drop_drop]
  · have h0' : data.size - i < 1 := by omega
    simp [h0, h0']

def encodeMessageTo (buf : Codec.BytesT) (msg : Message) : Codec.BytesT :=
  match msg with
  | .proposal pay => buf.push 0 ++ pay
  | .rawDigest d => buf.push 1 ++ d

theorem encodeMessageTo_spec (buf : Codec.BytesT) (msg : Message) :
    encodeMessageTo buf msg = buf ++ encodeMessage msg := by
  cases msg <;> exact ByteArray.ext_toList (by simp [encodeMessageTo,
    encodeMessage])

def messageCodec : Codec.Bytes Message :=
  { enc := encodeMessage, dec := decodeMessage }

def decodePay (codec : Codec.Bytes Message) (data : Runtime.Message) :
    Option ViewProof :=
  match codec.dec data with
  | some (.proposal pay) => some pay
  | _ => none

def ppData (hash : Runtime.Hasher) (codec : Codec.Bytes Message)
    (pay : ViewProof) : Runtime.Message :=
  codec.enc (.rawDigest (hash pay))

def currentLeader (node : Node) (_ : Unit) : NodeID :=
  leader node

def doCheckSendableMessage (unseal_ : PreprepareAPI.UnsealQ)
    (verify : Verifier) (src : NodeID)
    (rawmsg : Runtime.Message) (msg : ViewProof) (sig : Signature) :
    RuntimeLibrary.FutureOption (ViewValue × Option ValueCertificate × ViewProof) :=
  let ok1 := verify src rawmsg sig
  let res := unseal_ msg
  { get := fun () =>
      let ores := res ()
      if ok1 () && ores.isSome then some (ores.get!.1, ores.get!.2, msg)
      else none }

def checkSendableMessageHelper {LazySig : Type}
    (unseal_ : PreprepareAPI.UnsealQ) (codec : Codec.Bytes Message)
    (node : Node) (rt : NodeRuntime.QueryInput LazySig) :
    RuntimeLibrary.FutureOption (ViewValue × Option ValueCertificate × ViewProof) :=
  match rt.evt with
  | .message emsg esigs =>
    if node.recv.isNone && esigs.length == 1 && (decodePay codec emsg).isSome then
      doCheckSendableMessage unseal_ rt.sys.verify (leader node)
        (ppData rt.sys.hash codec (decodePay codec emsg).get!)
        (decodePay codec emsg).get! esigs[0]!
    else
      RuntimeLibrary.futureNone
  | _ => RuntimeLibrary.futureNone

def checkSendableMessage {LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (rt : NodeRuntime.QueryInput LazySig)
    (unseal_ : PreprepareAPI.UnsealQ) : RuntimeLibrary.FutureOption (ViewValue × Option
        ValueCertificate × ViewProof) :=
  checkSendableMessageHelper unseal_ codec node rt

@[inline]
def interfaceHelper {LazySig : Type} (codec : Codec.Bytes Message) (node : Node)
    (input : NodeRuntime.QueryInput LazySig) : PreprepareAPI.Query :=
  { currentLeader := PreprepareImplementation.currentLeader node,
    nowSendableMessage := checkSendableMessage codec node input }

@[inline]
def interface {LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (input : ProgramQuery.Input LazySig) : PreprepareAPI.Query :=
  interfaceHelper codec node (input.atNodes node.params.dir)

def doCheckReceivedMessage {LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (rt : NodeRuntime.QueryInput LazySig) (msg : Runtime.Message)
    (sig : Signature) : Future :=
  if (decodePay codec msg).isSome then
    rt.sys.verify (leader node) (ppData rt.sys.hash codec (decodePay codec msg).get!)
      sig
  else
    RuntimeLibrary.futureFalse

def checkReceivedMessage {LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (rt : NodeRuntime.QueryInput LazySig) (msg : Runtime.Message)
    (sig : Signature) : Future :=
  doCheckReceivedMessage codec node rt msg sig

abbrev Input (Env LazySig : Type) :=
  NodeRuntime.Input Env PreprepareAPI.Context LazySig

@[macro_inline]
def handleActive {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (rt : Input Env LazySig) : Node × Env :=
  let leader := PreprepareImplementation.leader node
  match rt.evt with
  | .interrupt =>
    if leader = node.params.id then
      if node.send.isSome then
        (node, rt.env)
      else
        let ctrl := rt.ctx.interrupt ()
        match ctrl with
        | .send val pay ocert =>
          let msgbytes := codec.enc (.proposal pay)
          let sdig := ppData rt.sys.hash codec pay
          let sig := rt.sys.sign sdig
          let env :=
            RuntimeLibrary.transmitAll rt.sys.transmit rt.env msgbytes [sig]
            node.params.size
          ({ node with send := some (val, ocert, pay), sdig := sdig }, env)
        | .noop => (node, rt.env)
    else
      (node, rt.env)

  | .message emsg esigs =>
    if node.recv.isSome then
      (node, rt.env)
    else if esigs.length ≠ 1 then
      (node, rt.env)
    else
      let sig := esigs[0]!
      let pay := decodePay codec emsg
      if pay.isSome && rt.sys.verify leader (ppData rt.sys.hash codec pay.get!)
          sig () then
        let res := rt.ctx.unseal_ pay.get! ()
        match res with
        | some v =>
          ({ node with recv := some (v.1, v.2, pay.get!) }, rt.env)
        | none => (node, rt.env)
      else
        (node, rt.env)

  | .timeout _ => (node, rt.env)

@[macro_inline]
def handleHelper {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (rt : Input Env LazySig) : Node × Env :=
  if rt.ctx.retire () then
    (init node.params, rt.env)
  else
    handleActive codec node rt

def handle {Env LazySig : Type} (codec : Codec.Bytes Message) :
    Runtime.Handler Node Env PreprepareAPI.Context LazySig :=
  fun (node : Node) (rt : Runtime.Input Env PreprepareAPI.Context LazySig) =>
    handleHelper codec node (rt.atNodes node.params.dir)

abbrev ProgramT (Env LazySig : Type) :=
  ProgramCodec.ProgramT PreprepareAPI.Parameters Node Env Message
    PreprepareAPI.Context LazySig

def program {Env LazySig : Type} : ProgramT Env LazySig :=
  { init := PreprepareImplementation.init, empty :=
      PreprepareImplementation.empty, handle :=
      PreprepareImplementation.handle }

abbrev ProgramX (Env LazySig : Type) :=
  ProgramBuilder.Leaf PreprepareAPI.Parameters Node Env Message
    PreprepareAPI.Context LazySig PreprepareAPI.Query

def pp0 : PreprepareAPI.Parameters :=
    { dir := default, leader0 := 0, id := 0, view := 0 }

@[inline]
def leaf {Env LazySig : Type} : ProgramX Env LazySig :=
  { pp0 := PreprepareImplementation.pp0, init := PreprepareImplementation.init,
      empty := PreprepareImplementation.empty, handle :=
      PreprepareImplementation.handle, iface := interface,
    codec := messageCodec }

instance instIds : ProofBuilder.Params.Ids PreprepareAPI.Parameters :=
  ⟨PreprepareAPI.Parameters.dir, PreprepareAPI.Parameters.id⟩

theorem implParamsOk_of_uie {dir : Runtime.Directory}
    {params : List (Option PreprepareAPI.Parameters)}
    (h : ProofBuilder.Params.UIE dir params) : implParamsOkAt dir params :=
  h

end PreprepareImplementation
