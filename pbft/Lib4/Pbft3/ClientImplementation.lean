import Lib4.Pbft3.ParamsQuorum
import Framework.Quorum
import Framework.Std.Program.ProgramBuilder
import Lib4.Pbft3.ClientAPI

open Runtime (NodeID Time Signature)
open NodeRuntime (Verifier)
open ProtocolDefinitions (View ViewValue ViewProof)

namespace ClientImplementation

@[ext]
structure PrivateParameters where
  leader0 : NodeID
  deriving DecidableEq, Repr, Inhabited

abbrev ImplParameters := ClientAPI.Parameters PrivateParameters

def implParamsOk (params : List (Option ImplParameters)) : Prop :=
  ProofBuilder.Params.Identities ClientAPI.Parameters.size
    ClientAPI.Parameters.id params ∧ ProofBuilder.Params.HonestQuorum params ∧
    ProofBuilder.Params.Agree ClientAPI.Parameters.priv params

def NamedNodes (params : List (Option ImplParameters)) : Prop :=
  ∀ (i : Nat) (p : ImplParameters), HonestNode params i p →
    p.priv.leader0 < p.size ∧ p.client < p.size

def implParamsOkAt (dir : Runtime.Directory)
    (params : List (Option ImplParameters)) : Prop :=
  implParamsOk params ∧
    ProofBuilder.Params.DirectoryAt ClientAPI.Parameters.dir dir params ∧
    NamedNodes params

structure Certificate where
  val : ViewValue
  voters : List (NodeID × Signature)
  deriving DecidableEq, Repr, Inhabited

structure Node where
  params : ImplParameters
  time : Time
  sent : Time
  view : View
  sendreqval : Option ProtocolDefinitions.Value
  recvreq : Option (ProtocolDefinitions.Value × ViewProof)
  sendrespval : Option ViewValue
  recvresp : Dafny.Map NodeID (Runtime.Message × Signature)
  voters : Dafny.Map Runtime.Message (List (NodeID × Signature))
  cert : Option Certificate
  deriving DecidableEq, Repr, Inhabited

def init (params : ImplParameters) : Node :=
  { params := params,
    time := 0,
    sent := 0,
    view := 0,
    sendreqval := none,
    recvreq := none,
    sendrespval := none,
    recvresp := Dafny.Map.empty,
    voters := Dafny.Map.empty,
    cert := none }

def empty (params : ImplParameters) (node : Node) : Bool :=
  node == init params

inductive Message where
  | request (val : ProtocolDefinitions.Value)
  | response (src : NodeID) (raw : Runtime.Message)
  | rawResponse (oval : ViewValue)
  deriving DecidableEq, Repr, Inhabited

def encodeViewValue (val : ViewValue) : Runtime.Message :=
  match val with
  | none => [0].toByteArray
  | some v => [1].toByteArray ++ v

def encodeMessage (msg : Message) : Codec.BytesT :=
  let p0 : Codec.BytesT := [0].toByteArray
  let p1 : Codec.BytesT := [1].toByteArray
  let p2 : Codec.BytesT := [2].toByteArray

  match msg with
  | .request val => p0 ++ val
  | .response src raw =>
    let srcbytes := StreamCodec.encodeNat src
    p1 ++ srcbytes ++ raw
  | .rawResponse oval => p2 ++ encodeViewValue oval

def decodeMessage (data : Codec.BytesT) : Option Message :=
  if h : data.size < 1 then
    none
  else
    let p := data[0]'(by omega)
    if p = 0 then
      some (.request (data.drop 1))
    else if p = 1 then
      let (src, data1) := StreamCodec.decodeNat (data.drop 1)
      some (.response src data1)
    else
      let rest := data.drop 1
      if rest.size = 0 then
        none
      else if rest = [0].toByteArray then
        some (.rawResponse none)
      else
        let val := rest.drop 1
        some (.rawResponse (some val))

def messageCodec : Codec.Bytes Message :=
  { enc := encodeMessage, dec := decodeMessage }

def issueEchoMessage {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (rt : NodeRuntime.Input Env ClientAPI.Context LazySig) :
      Env :=
  match node.sendrespval with
  | some sendrespval =>
    let rmsg := Message.rawResponse (oval := sendrespval)
    let rmsgbytes := codec.enc rmsg
    let sig := rt.sys.sign rmsgbytes
    let msg := Message.response (src := node.params.id) (raw := rmsgbytes)
    let msgbytes := codec.enc msg
    rt.sys.transmit rt.env node.params.client msgbytes [sig]
  | none => rt.env

def handleHelper {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (rt : NodeRuntime.Input Env ClientAPI.Context LazySig) :
    Node × Env :=
  match rt.evt with
  | .interrupt =>
    let view :=
        if rt.ctx.nowCommitView node.view then node.view + 1 else node.view
    let ctrl := rt.ctx.interrupt ()
    let leader :=
      ProtocolDefinitions.leader (leader0 := node.params.priv.leader0)
      (size := node.params.size) (view := view)

    match ctrl with
    | .sendRequest val =>
      if node.params.id = node.params.client && node.sendreqval.isNone then
        let time :=
            if rt.sys.clock () > node.time then rt.sys.clock () else node.time
        let msg := Message.request (val := val)
        let msgbytes := codec.enc msg
        let sig := rt.sys.sign msgbytes
        ({ node with view := view, sendreqval := some val, sent := time,
                      time := time },
          rt.sys.transmit rt.env leader msgbytes [sig])
      else
        ({ node with view := view }, rt.env)

    | .sendResponse oval =>
      if node.sendrespval.isNone then
        let rmsg := Message.rawResponse (oval := oval)
        let rmsgbytes := codec.enc rmsg
        let sig := rt.sys.sign rmsgbytes
        let msg := Message.response (src := node.params.id) (raw := rmsgbytes)
        let msgbytes := codec.enc msg
        ({ node with view := view, sendrespval := some oval },
          rt.sys.transmit rt.env node.params.client msgbytes [sig])
      else
        ({ node with view := view }, rt.env)

    | .noop => ({ node with view := view }, rt.env)

  | .timeout etime =>
    if node.sendreqval.isSome then
      let time := if etime > node.time then etime else node.time
      if node.sendreqval.isSome && node.sent + node.params.duration < time &&
          node.cert.isNone then
        let msg := Message.request (val := node.sendreqval.get!)
        let msgbytes := codec.enc msg
        let sig := rt.sys.sign msgbytes
        let env :=
          RuntimeLibrary.transmitAll rt.sys.transmit rt.env msgbytes [sig]
          node.params.size
        ({ node with time := time, sent := time }, env)
      else
        ({ node with time := time }, rt.env)
    else
      (node, rt.env)

  | .message emsg esigs =>
    let omsg := codec.dec emsg
    match omsg with
    | none => (node, rt.env)
    | some msg =>
      match msg with
      | .request val =>
        if esigs.length ≠ 1 then
          (node, rt.env)
        else
          let sig := esigs[0]!
          let ok := rt.sys.verify node.params.client emsg sig
          let echo := issueEchoMessage codec node rt

          if !ok () then
            (node, rt.env)
          else
            let recvreq := if node.recvreq.isSome then node.recvreq
              else some (val, RuntimeLibrary.packPair emsg esigs[0]!)
            ({ node with recvreq := recvreq }, echo)

      | .response src raw =>
        if node.params.id = node.params.client then
          if src ∈ node.recvresp then
            (node, rt.env)
          else if src ≥ node.params.size then
            (node, rt.env)
          else if esigs.length ≠ 1 then
            (node, rt.env)

          else
            let oval := codec.dec raw
            match oval with
            | some (.rawResponse ovaloval) =>
              let sig := esigs[0]!

              let recvresp := node.recvresp.insert src (raw, sig)
              let vlist :=
                  if hd : raw ∈ node.voters then node.voters.get raw hd else []
              let vlist' := vlist ++ [(src, sig)]
              let newq := Quorum.superminority node.params.size vlist'.length &&
                  node.cert.isNone

              let cert0 : Certificate := { val := ovaloval, voters := vlist' }
              let cert := if newq then some cert0 else node.cert

              let ok := rt.sys.verify src raw sig
              if ok () then
                let voters := node.voters.insert raw vlist'
                ({ node with recvresp := recvresp, voters := voters, cert :=
                              cert }, rt.env)
              else
                (node, rt.env)
            | _ => (node, rt.env)
        else
          (node, rt.env)

      | .rawResponse _ => (node, rt.env)

def handle {Env LazySig : Type} (codec : Codec.Bytes Message) :
    Runtime.Handler Node Env ClientAPI.Context LazySig :=
  fun (node : Node) (rt : Runtime.Input Env ClientAPI.Context LazySig) =>
    handleHelper codec node (rt.atNodes node.params.dir)

def doCheckSendableMessage (verify : Verifier) (src : NodeID)
    (val : ProtocolDefinitions.Value) (msg : ViewProof) (sig : Signature) :
    Unit → Option (ProtocolDefinitions.Value × ViewProof) :=
  let ok1 := verify src msg sig
  fun () => if ok1 () then some (val, RuntimeLibrary.packPair msg sig) else none

def checkSendableMessageHelper {LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (rt : NodeRuntime.QueryInput LazySig) :
    Unit → Option (ProtocolDefinitions.Value × ViewProof) :=
  match rt.evt with
  | .message emsg esigs =>
    if node.recvreq.isNone && esigs.length = 1 then
      match codec.dec emsg with
      | some (.request val) =>
        doCheckSendableMessage rt.sys.verify node.params.client
            val emsg esigs[0]!
      | _ => RuntimeLibrary.futureNone
    else
      RuntimeLibrary.futureNone
  | _ => RuntimeLibrary.futureNone

def checkSendableMessage {LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (rt : NodeRuntime.QueryInput LazySig) :
    Unit → Option (ProtocolDefinitions.Value × ViewProof) :=
  checkSendableMessageHelper codec node rt

def doCheckReceivedMessage {LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (rt : NodeRuntime.QueryInput LazySig) (vproof : ViewProof) :
    RuntimeLibrary.FutureOption ProtocolDefinitions.Value :=
  let res := RuntimeLibrary.unpackPair vproof
  match res with
  | some resv =>
    let rmsg := codec.dec resv.1
    match rmsg with
    | some (.request val) =>
      let ok2 := rt.sys.verify node.params.client resv.1 resv.2
      fun () => if ok2 () then some val else none
    | _ => RuntimeLibrary.futureNone
  | none => RuntimeLibrary.futureNone

def checkReceivedMessage {LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (rt : NodeRuntime.QueryInput LazySig) (vproof : ViewProof) :
    RuntimeLibrary.FutureOption ProtocolDefinitions.Value :=
  doCheckReceivedMessage codec node rt vproof

def checkTermination {LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (rt : NodeRuntime.QueryInput LazySig) :
    RuntimeLibrary.FutureOption ViewValue :=
  match rt.evt with
  | .message emsg esigs =>
    if node.params.id = node.params.client then
      let omsg := codec.dec emsg
      match omsg with
      | some msg =>
        match msg with
        | .response src raw =>
          if src ∈ node.recvresp then
            RuntimeLibrary.futureNone
          else if src ≥ node.params.size then
            RuntimeLibrary.futureNone
          else if esigs.length ≠ 1 then
            RuntimeLibrary.futureNone

          else
            let oval := codec.dec raw
            match oval with
            | some (.rawResponse ovaloval) =>
              let sig := esigs[0]!

              let _recvresp := node.recvresp.insert src (raw, sig)
              let vlist :=
                  if hd : raw ∈ node.voters then node.voters.get raw hd else []
              let vlist' := vlist ++ [(src, sig)]
              let newq := Quorum.superminority node.params.size vlist'.length &&
                  node.cert.isNone

              let cert0 : Certificate := { val := ovaloval, voters := vlist' }
              let _cert := if newq then some cert0 else node.cert

              let ok := rt.sys.verify src raw sig

              fun () =>

                if ok () && newq then
                  let oval := ovaloval
                  some oval
                else
                  none
            | _ => RuntimeLibrary.futureNone
        | _ => RuntimeLibrary.futureNone
      | none => RuntimeLibrary.futureNone
    else
      RuntimeLibrary.futureNone
  | _ => RuntimeLibrary.futureNone

def currentLeader (node : Node) (_ : Unit) : NodeID :=
  ProtocolDefinitions.leader (leader0 := node.params.priv.leader0)
    (size := node.params.size) (view := node.view)

def outstandingRequest (node : Node) (_ : Unit) :
    Option (ProtocolDefinitions.Value × ViewProof) :=
  node.recvreq

def interfaceHelper {LazySig : Type} (codec : Codec.Bytes Message) (node : Node)
    (input : NodeRuntime.QueryInput LazySig) : ClientAPI.Query :=
  ⟨checkSendableMessage codec node input, checkTermination codec node input,
   checkReceivedMessage codec node input,
   currentLeader node,
   outstandingRequest node⟩

def interface {LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node) (input : ProgramQuery.Input LazySig) : ClientAPI.Query :=
  interfaceHelper codec node (input.atNodes node.params.dir)

abbrev ProgramT (Env LazySig : Type) :=
  ProgramCodec.ProgramT ImplParameters Node Env Message
    ClientAPI.Context LazySig

def program {Env LazySig : Type} : ProgramT Env LazySig :=
  { init := ClientImplementation.init, empty := ClientImplementation.empty,
      handle := ClientImplementation.handle }

abbrev ProgramX (Env LazySig : Type) :=
  ProgramBuilder.Leaf ImplParameters Node Env Message ClientAPI.Context LazySig
    ClientAPI.Query

def pp0 : ImplParameters :=
  { dir := default, client := 0, priv := { leader0 := 0 },
      duration := 0, id := 0 }

def leaf {Env LazySig : Type} : ProgramX Env LazySig :=
  { pp0 := pp0, init := init, empty := empty, handle := handle,
    iface := interface, codec := messageCodec }

instance instIds : ProofBuilder.Params.Ids ImplParameters :=
  ⟨ClientAPI.Parameters.dir, ClientAPI.Parameters.id⟩

theorem implParamsOk_of_ui {dir : Runtime.Directory}
    {params : List (Option ImplParameters)}
    (h : ProofBuilder.Params.UI dir params)
    (hp : ProofBuilder.Params.Agree ClientAPI.Parameters.priv params)
    (hn : NamedNodes params) : implParamsOkAt dir params :=
  ⟨⟨h.1.1, h.1.2, hp⟩, h.2, hn⟩

theorem agree_priv_map {PP A Pr : Type}
    (f : PP → A × ClientImplementation.ImplParameters) (g : PP → Pr)
    (φ : Pr → ClientImplementation.PrivateParameters)
    (hf : ∀ a, (f a).2.priv = φ (g a)) {params : List (Option PP)}
    (h : ProofBuilder.Params.Agree g params) :
    ProofBuilder.Params.Agree ClientAPI.Parameters.priv
      (JoinNetwork2.computeParams1 (ProofBuilder.mapParams f params)) := by
  rw [ProofBuilder.Params.computeParams1_map, ProofBuilder.Params.mapParams_map,
    List.map_map, Option.map_comp_map, ProofBuilder.Params.Agree.map]
  obtain ⟨v, hv⟩ := h
  exact ⟨φ v, fun i p hp => by
    show ((f p).2).priv = φ v
    rw [hf]; exact congrArg φ (hv i p hp)⟩

end ClientImplementation
