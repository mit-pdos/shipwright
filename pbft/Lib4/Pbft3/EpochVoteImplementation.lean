import Lib4.Pbft3.ParamsQuorum
import Framework.Dafny.Core
import Framework.Quorum
import Framework.Std.Program.ProgramBuilder
import Lib4.Pbft3.EpochVoteAPI

open Runtime (NodeID Time Signature Future)
open NodeRuntime (Verifier)
open ProtocolDefinitions (ViewProof)

namespace EpochVoteImplementation

def implParamsOk (params : List (Option EpochVoteAPI.Parameters)) : Prop :=
  ProofBuilder.Params.Identities EpochVoteAPI.Parameters.size
    EpochVoteAPI.Parameters.id params ∧ ProofBuilder.Params.HonestQuorum params

def implParamsOkAt (dir : Runtime.Directory)
    (params : List (Option EpochVoteAPI.Parameters)) : Prop :=
  implParamsOk params ∧
    ProofBuilder.Params.DirectoryAt EpochVoteAPI.Parameters.dir dir params

structure Record where
  raw : Runtime.Message
  sig : Signature
  deriving DecidableEq, Repr, Inhabited

structure Certificate where
  voters : List (NodeID × Record)
  deriving DecidableEq, Repr, Inhabited

def encodeVoterRecords (voters : List (NodeID × Record)) : Codec.BytesT :=
  if h : voters = [] then
    [0].toByteArray
  else
    let v0 := voters[0]'(by
      cases voters with
      | nil => exact absurd rfl h
      | cons _ _ => simp)
    let raw := v0.2.raw
    let sig := v0.2.sig
    [1].toByteArray ++ StreamCodec.encodeNat v0.1
        ++ StreamCodec.encodeNat raw.size ++ raw
        ++ StreamCodec.encodeNat sig.size ++ sig
        ++ encodeVoterRecords (voters.drop 1)
termination_by voters.length
decreasing_by
  cases voters with
  | nil => exact absurd rfl h
  | cons _ _ => simp

def decodeVoterRecords (codec : Codec.Bytes EpochVoteAPI.Message) (data : Codec.BytesT) :
    Option (List (NodeID × Record) × Codec.BytesT) :=
  if h : data.size < 1 then
    none
  else if data[0]'(by omega) = 0 then
    some ([], data.drop 1)
  else if data[0]'(by omega) ≠ 1 then
    none
  else
    let r1 := StreamCodec.decodeNat (data.drop 1)
    let src := r1.1
    let data1 := r1.2
    let r2 := StreamCodec.decodeNat data1
    let rawlen := r2.1
    let data2 := r2.2
    if rawlen > data2.size ∨ data2.size ≥ data.size then
      none
    else
      let raw := data2.take rawlen
      let r3 := StreamCodec.decodeNat (data2.drop rawlen)
      let siglen := r3.1
      let data3 := r3.2
      if hs : siglen > data3.size ∨ data3.size ≥ data.size then
        none
      else
        let sig := data3.take siglen
        let omsg := codec.dec raw
        match omsg with
        | some (.rawVote _) =>
          let rest := decodeVoterRecords codec (data3.drop siglen)
          rest.map fun r =>
            let rec_ : Record := { raw := raw, sig := sig }
            ([(src, rec_)] ++ r.1, r.2)
        | _ => none
termination_by data.size
decreasing_by
  simp +zetaDelta only [ByteArray.size_drop] at *
  omega

def encodeCertificate (cert : Certificate) : ViewProof :=
  encodeVoterRecords cert.voters

def decodeCertificate (codec : Codec.Bytes EpochVoteAPI.Message)
    (data : ViewProof) : Option Certificate :=
  let res := decodeVoterRecords codec data
  match res with
  | none => none
  | some r => some { voters := r.1 }

structure Node where
  params : EpochVoteAPI.Parameters
  voted : Option Runtime.Message
  sent : Time
  time : Time
  votes : Dafny.Map NodeID Record
  voters : List (NodeID × Record)
  cert : Option Certificate
  deriving DecidableEq, Repr, Inhabited

def init (params : EpochVoteAPI.Parameters) : Node :=
  { params := params, voted := none, sent := 0, time := 0, votes :=
      Dafny.Map.empty,
    voters := [], cert := none }

def empty (params : EpochVoteAPI.Parameters) (node : Node) : Bool :=
  node == init params

def encodeMessage (msg : EpochVoteAPI.Message) : Codec.BytesT :=
  match msg with
  | .rawVote pay => [0].toByteArray ++ pay
  | .vote src raw =>
    [1].toByteArray ++ StreamCodec.encodeNat src ++
        StreamCodec.encodeNat raw.size ++ raw

def decodeMessage (data : Codec.BytesT) : Option EpochVoteAPI.Message :=
  if h : data.size < 1 then
    none
  else if data[0]'(by omega) = 0 then
    some (.rawVote (data.drop 1))
  else if data[0]'(by omega) = 1 then
    let (src, data1) := StreamCodec.decodeNat (data.drop 1)
    let (rawlen, data2) := StreamCodec.decodeNat data1
    if rawlen > data2.size then
      none
    else
      some (.vote src (data2.take rawlen))
  else
    none

def messageCodec : Codec.Bytes EpochVoteAPI.Message :=
  { enc := encodeMessage, dec := decodeMessage }

def voterIDs (voters : List (NodeID × Record)) : Finset NodeID :=
  Dafny.Set.ofFn voters.length (fun i => (voters[i]!).1)

def allHold (fs : List Future) : Future :=
  fun () => decide (∀ i (h : i < fs.length), fs[i] () = true)

def verifyCertificate (checkPayload : EpochVoteAPI.CheckPayloadQ)
    (codec : Codec.Bytes EpochVoteAPI.Message) (verify : Verifier)
    (size : NodeID) (cert : Certificate) : Future :=
  if !Quorum.supermajority size (voterIDs cert.voters).card then
    RuntimeLibrary.futureFalse
  else
    let checks :=
        Dafny.Seq.gen cert.voters.length (fun i : Fin cert.voters.length =>
      let (src, rec_) := cert.voters[i]
      let omsg := codec.dec rec_.raw
      if src ≥ size then
        RuntimeLibrary.futureFalse
      else
        match omsg with
        | some (.rawVote pay) =>
          let ok1 := verify src rec_.raw rec_.sig
          let ok2 := checkPayload pay
          fun () => ok1 () && ok2 ()
        | _ => RuntimeLibrary.futureFalse)
    allHold checks

def payloads (codec : Codec.Bytes EpochVoteAPI.Message)
    (voters : List (NodeID × Record)) : List Runtime.Message :=
  Dafny.Seq.gen voters.length (fun i : Fin voters.length =>
    let omsg := codec.dec voters[i].2.raw
    match omsg with
    | some (.rawVote pay) => pay
    | _ => ByteArray.empty)

def castVote {Env LazySig : Type} (codec : Codec.Bytes EpochVoteAPI.Message) (node : Node)
    (rt : NodeRuntime.Input Env EpochVoteAPI.Context LazySig)
    (pay : Runtime.Message) (time : Time) : Node × Env :=
  let raw := codec.enc (.rawVote (pay := pay))
  let sig := rt.sys.sign raw
  let vmsg := codec.enc (.vote (src := node.params.id) (raw := raw))
  let env := RuntimeLibrary.transmitAll rt.sys.transmit rt.env vmsg
    [sig] node.params.size
  ({ node with voted := some pay, time := time, sent := time }, env)

def retransmit {Env LazySig : Type} (codec : Codec.Bytes EpochVoteAPI.Message) (node : Node)
    (rt : NodeRuntime.Input Env EpochVoteAPI.Context LazySig)
    (time : Time) : Node × Env :=
  let raw := codec.enc (.rawVote (pay := node.voted.get!))
  let sig := rt.sys.sign raw
  let vmsg := codec.enc (.vote (src := node.params.id) (raw := raw))
  let env := RuntimeLibrary.transmitAll rt.sys.transmit rt.env vmsg
    [sig] node.params.size
  ({ node with time := time, sent := time }, env)

def handleHelper {Env LazySig : Type} (codec : Codec.Bytes EpochVoteAPI.Message)
    (node : Node) (rt : NodeRuntime.Input Env EpochVoteAPI.Context LazySig) :
    Node × Env :=
  match rt.evt with
  | .interrupt =>
    let ctrl := rt.ctx.interrupt ()
    match ctrl with
    | .wake pay =>
      if node.voted.isNone then
        let time :=
            if rt.sys.clock () > node.time then rt.sys.clock () else node.time
        castVote codec node rt pay time
      else
        (node, rt.env)
    | .noop => (node, rt.env)

  | .timeout etime =>
    if node.voted.isSome then
      let time := if etime > node.time then etime else node.time
      if node.sent + node.params.duration0 < time then
        retransmit codec node rt time
      else
        ({ node with time := time }, rt.env)
    else
      (node, rt.env)

  | .message emsg esigs =>
    let omsg := codec.dec emsg
    match omsg with
    | some (.vote src raw) =>
      if src ∈ node.votes ∨ src ≥ node.params.size ∨ esigs.length ≠ 1 then
        (node, rt.env)
      else
        let oraw := codec.dec raw
        match oraw with
        | some (.rawVote pay) =>
          let ok1 := rt.sys.verify src raw esigs[0]!
          let ok2 := rt.ctx.checkPayload pay
          if ok1 () && ok2 () then
            let rec_ : Record := { raw := raw, sig := esigs[0]! }
            let voters := node.voters ++ [(src, rec_)]
            let votes := node.votes.insert src rec_
            let newq := Quorum.supermajority node.params.size voters.length &&
                node.cert.isNone
            let cert := if newq then some { voters := voters } else node.cert
            let node1 :=
                { node with votes := votes, voters := voters, cert := cert }
            if Quorum.superminority node.params.size voters.length &&
                node.voted.isNone then
              let time :=
                  if rt.sys.clock
                  () > node.time then rt.sys.clock () else node.time
              castVote codec node1 rt (rt.ctx.payload ()) time
            else
              (node1, rt.env)
          else
            (node, rt.env)
        | _ => (node, rt.env)
    | _ => (node, rt.env)

def handle {Env LazySig : Type} (codec : Codec.Bytes EpochVoteAPI.Message) :
    Runtime.Handler Node Env EpochVoteAPI.Context LazySig :=
  fun (node : Node) (rt : Runtime.Input Env EpochVoteAPI.Context LazySig) =>
    handleHelper codec node (rt.atNodes node.params.dir)

def voted (node : Node) (_ : Unit) : Bool :=
  node.voted.isSome

def hasCertificate (node : Node) (_ : Unit) : Bool :=
  node.cert.isSome

def nowCertificateHelper {LazySig : Type} (codec : Codec.Bytes EpochVoteAPI.Message)
    (node : Node) (input : NodeRuntime.QueryInput LazySig)
    (checkPayload : EpochVoteAPI.CheckPayloadQ) :
    RuntimeLibrary.FutureOption ViewProof :=
  match input.evt with
  | .message emsg esigs =>
    let omsg := codec.dec emsg
    match omsg with
    | some (.vote src raw) =>
      let oraw := codec.dec raw
      match oraw with
      | some (.rawVote pay) =>
        if src ∉ node.votes ∧ src < node.params.size ∧ esigs.length = 1 then
          let ok1 := input.sys.verify src raw esigs[0]!
          let ok2 := checkPayload pay
          let rec_ : Record := { raw := raw, sig := esigs[0]! }
          let voters := node.voters ++ [(src, rec_)]
          fun () =>
            if ok1 () && ok2 () && Quorum.supermajority node.params.size
                voters.length && node.cert.isNone then
              some (encodeCertificate { voters := voters })
            else
              none
        else
          RuntimeLibrary.futureNone
      | _ => RuntimeLibrary.futureNone
    | _ => RuntimeLibrary.futureNone
  | _ => RuntimeLibrary.futureNone

def nowCertificate {LazySig : Type} (codec : Codec.Bytes EpochVoteAPI.Message) (node : Node)
    (input : NodeRuntime.QueryInput LazySig)
    (checkPayload : EpochVoteAPI.CheckPayloadQ) :
    RuntimeLibrary.FutureOption ViewProof :=
  nowCertificateHelper codec node input checkPayload

def nowVoteHelper {LazySig : Type} (codec : Codec.Bytes EpochVoteAPI.Message) (node : Node)
    (input : NodeRuntime.QueryInput LazySig)
    (checkPayload : EpochVoteAPI.CheckPayloadQ) : Future :=
  match input.evt with
  | .message emsg esigs =>
    let omsg := codec.dec emsg
    match omsg with
    | some (.vote src raw) =>
      let oraw := codec.dec raw
      match oraw with
      | some (.rawVote pay) =>
        if src ∉ node.votes ∧ src < node.params.size ∧ esigs.length = 1 then
          let ok1 := input.sys.verify src raw esigs[0]!
          let ok2 := checkPayload pay
          let voters := node.voters ++
              [(src, ({ raw := raw, sig := esigs[0]! } : Record))]
          fun () => ok1 () && ok2 () && Quorum.superminority node.params.size
            voters.length && node.voted.isNone
        else
          RuntimeLibrary.futureFalse
      | _ => RuntimeLibrary.futureFalse
    | _ => RuntimeLibrary.futureFalse
  | _ => RuntimeLibrary.futureFalse

def nowVote {LazySig : Type} (codec : Codec.Bytes EpochVoteAPI.Message) (node : Node)
    (input : NodeRuntime.QueryInput LazySig)
    (checkPayload : EpochVoteAPI.CheckPayloadQ) : Future :=
  nowVoteHelper codec node input checkPayload

def checkReceivedMessageHelper {LazySig : Type} (codec : Codec.Bytes EpochVoteAPI.Message)
    (node : Node) (input : NodeRuntime.QueryInput LazySig)
    (checkPayload : EpochVoteAPI.CheckPayloadQ) (proof : ViewProof) : Future :=
  let ocert := decodeCertificate codec proof
  match ocert with
  | none => RuntimeLibrary.futureFalse
  | some cert =>
    verifyCertificate checkPayload codec input.sys.verify node.params.size cert

def checkReceivedMessage {LazySig : Type} (codec : Codec.Bytes EpochVoteAPI.Message)
    (node : Node) (input : NodeRuntime.QueryInput LazySig)
    (checkPayload : EpochVoteAPI.CheckPayloadQ) (proof : ViewProof) : Future :=
  checkReceivedMessageHelper codec node input checkPayload proof

def payloadsImpl (codec : Codec.Bytes EpochVoteAPI.Message)
    (proof : ViewProof) : Option (List Runtime.Message) :=
  let ocert := decodeCertificate codec proof
  match ocert with
  | none => none
  | some cert => some (payloads codec cert.voters)

def interfaceHelper {LazySig : Type} (codec : Codec.Bytes EpochVoteAPI.Message) (node : Node)
    (input : NodeRuntime.QueryInput LazySig) : EpochVoteAPI.Query :=
  { voted := EpochVoteImplementation.voted node,
    hasCertificate := EpochVoteImplementation.hasCertificate node,
    nowCertificate := EpochVoteImplementation.nowCertificate codec node input,
    checkReceivedMessage :=
      EpochVoteImplementation.checkReceivedMessage codec node input,
    nowVote := EpochVoteImplementation.nowVote codec node input,
    payloads := payloadsImpl codec }

def interface {LazySig : Type} (codec : Codec.Bytes EpochVoteAPI.Message)
    (node : Node) (input : ProgramQuery.Input LazySig) : EpochVoteAPI.Query :=
  interfaceHelper codec node (input.atNodes node.params.dir)

abbrev ProgramT (Env LazySig : Type) :=
  ProgramCodec.ProgramT EpochVoteAPI.Parameters Node Env EpochVoteAPI.Message
    EpochVoteAPI.Context LazySig

def program {Env LazySig : Type} : ProgramT Env LazySig :=
  { init := EpochVoteImplementation.init, empty :=
      EpochVoteImplementation.empty, handle := EpochVoteImplementation.handle }

abbrev ProgramX (Env LazySig : Type) :=
  ProgramBuilder.Leaf EpochVoteAPI.Parameters Node Env EpochVoteAPI.Message
    EpochVoteAPI.Context LazySig EpochVoteAPI.Query

def pp0 : EpochVoteAPI.Parameters :=
    { dir := default, duration0 := 0, id := 0, view := 0 }

@[inline]
def leaf {Env LazySig : Type} : ProgramX Env LazySig :=
  { pp0 := EpochVoteImplementation.pp0, init := EpochVoteImplementation.init,
      empty := EpochVoteImplementation.empty, handle :=
      EpochVoteImplementation.handle, iface := interface,
    codec := messageCodec }

instance instIds : ProofBuilder.Params.Ids EpochVoteAPI.Parameters :=
  ⟨EpochVoteAPI.Parameters.dir, EpochVoteAPI.Parameters.id⟩

theorem implParamsOk_of_ui {dir : Runtime.Directory}
    {params : List (Option EpochVoteAPI.Parameters)}
    (h : ProofBuilder.Params.UI dir params) : implParamsOkAt dir params :=
  h

end EpochVoteImplementation
