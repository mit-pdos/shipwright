import Async.Std.Program.ProgramBuilder
import Async.NodeRuntime
import Framework.Std.Program.RuntimeLibrary
import PB.API

open Runtime (NodeID Signature)

namespace PBImplementation

structure Node where
  params : PBAPI.Parameters
  proposed : Option (ByteArray × ByteArray)
  echoed : Option (ByteArray × ByteArray)
  shares : Dafny.Map NodeID Signature
  cert : Option (ByteArray × ByteArray × ByteArray)
  notified : Bool
  deriving DecidableEq, Repr, Inhabited

def init (params : PBAPI.Parameters) : Node :=
  { params := params, proposed := none, echoed := none, shares := ∅,
    cert := none, notified := false }

def empty (params : PBAPI.Parameters) (node : Node) : Bool :=
  node == init params

inductive Message where
  | propose (v p : ByteArray)
  | echo (id : NodeID)
  deriving DecidableEq, Repr, Inhabited

def encodeMessage (msg : Message) : Codec.BytesT :=
  match msg with
  | .propose v p => [0].toByteArray ++ StreamCodec.encodeNat v.size ++ v ++ p
  | .echo id => [1].toByteArray ++ StreamCodec.encodeNat id

def decodeMessage (data : Codec.BytesT) : Option Message :=
  if h : data.size = 0 then
    none
  else
    let tag := data[0]'(by omega)
    let rest := data.drop 1
    if tag = 0 then
      let r := StreamCodec.decodeNat rest
      if r.1 ≤ r.2.size then
        some (.propose (r.2.take r.1) (r.2.drop r.1))
      else
        none
    else if tag = 1 then
      let r := StreamCodec.decodeNat rest
      if r.2.size = 0 then some (.echo r.1) else none
    else
      none

def messageCodec : Codec.Bytes Message :=
  { enc := encodeMessage, dec := decodeMessage }

theorem decode_encode (msg : Message) :
    decodeMessage (encodeMessage msg) = some msg := by
  cases msg with
  | propose v p =>
    have := StreamCodec.size_encodeNat_pos v.size
    simp [encodeMessage, decodeMessage]
  | echo id =>
    have := StreamCodec.size_encodeNat_pos id
    simp [encodeMessage, decodeMessage]

theorem codec_invertible : Codec.Invertible messageCodec := by
  intro msg
  simp [Codec.invertibleFor, messageCodec, decode_encode]

theorem encodeMessage_injective {a b : Message}
    (h : encodeMessage a = encodeMessage b) : a = b := by
  have ha := decode_encode a
  rw [h, decode_encode] at ha
  exact (Option.some.inj ha).symm

theorem eq_of_decode_encode {msg : Message} {data : Codec.BytesT}
    (h : decodeMessage data = some msg) (hd : ∃ m, encodeMessage m = data) :
    encodeMessage msg = data := by
  obtain ⟨m, rfl⟩ := hd
  rw [decode_encode] at h
  rw [Option.some.inj h]

abbrev Input (Env LazySig : Type) :=
  Async.NodeRuntime.Input Env PBAPI.Context LazySig

def handleInterrupt {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (rt : Input Env LazySig) : Node × Env :=
  if node.params.id == node.params.sender && node.proposed.isNone then
    match rt.ctx.propose () with
    | some (v, p) =>
      let bytes := codec.enc (.propose v p)
      let sig := rt.sys.sign bytes
      let env := RuntimeLibrary.transmitAll rt.sys.transmit rt.env bytes [sig]
        node.params.size
      ({ node with proposed := some (v, p) }, env)
    | none => (node, rt.env)
  else
    (node, rt.env)

def handlePropose {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (rt : Input Env LazySig) (emsg : Runtime.Message)
    (esigs : List Signature) (v p : ByteArray) : Node × Env :=
  if node.echoed.isNone && esigs.length == 1 then
    let ok := rt.sys.verify node.params.sender emsg esigs[0]!
    if ok () && rt.ctx.ev v p then
      let bytes := codec.enc (.propose v p)
      let share := rt.sys.threshold.signShare bytes
      let env := rt.sys.transmit rt.env node.params.sender
        (codec.enc (.echo node.params.id)) [share]
      ({ node with echoed := some (v, p) }, env)
    else
      (node, rt.env)
  else
    (node, rt.env)

def hasShare (shares : Dafny.Map NodeID Signature) (j : NodeID) : Bool :=
  shares.contains j

def handleEcho {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (rt : Input Env LazySig) (esigs : List Signature)
    (j : NodeID) : Node × Env :=
  match node.proposed with
  | some (v, p) =>
    if node.params.id == node.params.sender && node.cert.isNone &&
        esigs.length == 1 && decide (j < node.params.size) &&
        !hasShare node.shares j then
      let bytes := codec.enc (.propose v p)
      let share := esigs[0]!
      let ok := rt.sys.threshold.verifyShare j bytes share
      if ok () then
        let shares := node.shares.insert j share
        if PBAPI.quorum node.params.size ≤ shares.size then
          match rt.sys.threshold.combine bytes shares with
          | some ts =>
            let env := rt.sys.transmit rt.env node.params.sender
              (codec.enc (.echo node.params.id)) []
            ({ node with shares := shares, cert := some (v, p, ts) }, env)
          | none => ({ node with shares := shares }, rt.env)
        else
          ({ node with shares := shares }, rt.env)
      else
        (node, rt.env)
    else
      (node, rt.env)
  | none => (node, rt.env)

def handleMessage {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (rt : Input Env LazySig) (emsg : Runtime.Message)
    (esigs : List Signature) : Node × Env :=
  if node.cert.isSome then
    ({ node with notified := true }, rt.env)
  else
    match codec.dec emsg with
    | some (.propose v p) => handlePropose codec node rt emsg esigs v p
    | some (.echo j) => handleEcho codec node rt esigs j
    | none => (node, rt.env)

def handleHelper {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (rt : Input Env LazySig) : Node × Env :=
  match rt.evt with
  | .interrupt => handleInterrupt codec node rt
  | .message emsg esigs => handleMessage codec node rt emsg esigs

def handle {Env LazySig : Type} (codec : Codec.Bytes Message) :
    Async.Runtime.Handler Node Env PBAPI.Context LazySig :=
  fun (node : Node) (rt : Async.Runtime.Input Env PBAPI.Context LazySig) =>
    handleHelper codec node (rt.atNodes node.params.dir)

def interfaceHelper {LazySig : Type} (codec : Codec.Bytes Message) (node : Node)
    (input : Async.NodeRuntime.QueryInput LazySig) : PBAPI.Query :=
  { echoed := fun () => node.echoed,
    cert := fun () => node.cert,
    verifyCert := fun v p ts =>
      input.sys.threshold.verifyThreshold (codec.enc (.propose v p)) ts () }

def interface {LazySig : Type} (codec : Codec.Bytes Message) (node : Node)
    (input : Async.ProgramQuery.Input LazySig) : PBAPI.Query :=
  interfaceHelper codec node (input.atNodes node.params.dir)

abbrev ProgramX (Env LazySig : Type) :=
  Async.ProgramBuilder.Leaf PBAPI.Parameters Node Env Message PBAPI.Context
    LazySig PBAPI.Query

def pp0 : PBAPI.Parameters := { sender := 0, dir := default, id := 0 }

def leaf {Env LazySig : Type} : ProgramX Env LazySig :=
  { pp0 := PBImplementation.pp0, init := PBImplementation.init,
    empty := PBImplementation.empty, handle := PBImplementation.handle,
    iface := interface, codec := messageCodec }

end PBImplementation
