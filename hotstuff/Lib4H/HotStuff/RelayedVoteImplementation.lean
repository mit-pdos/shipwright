import Lib4.Pbft3.ParamsQuorum
import Framework.Dafny.Core
import Framework.Quorum
import Framework.Std.Program.ProgramBuilder
import Lib4.Pbft3.ProtocolDefinitions
import Lib4H.HotStuff.RelayedVoteAPI

open Runtime (NodeID Time Event Signature Future)
open NodeRuntime (Verifier)
open ProtocolDefinitions (ViewValue ViewProof ValueCertificate)

namespace RelayedVoteImplementation

def implParamsOk (params : List (Option RelayedVoteAPI.Parameters)) : Prop :=
  ProofBuilder.Params.Identities RelayedVoteAPI.Parameters.size
      RelayedVoteAPI.Parameters.id params ∧
    ProofBuilder.Params.HonestQuorum params

def implParamsOkAt (dir : Runtime.Directory)
    (params : List (Option RelayedVoteAPI.Parameters)) : Prop :=
  implParamsOk params ∧
    ProofBuilder.Params.DirectoryAt RelayedVoteAPI.Parameters.dir dir params

structure Certificate where
  votedata : Runtime.Message
  voters : List (NodeID × Signature)
  deriving DecidableEq, Repr, Inhabited

def voterIDs (voters : List (NodeID × Signature)) : Finset NodeID :=
  Dafny.Set.ofFn voters.length (fun i => (voters[i]!).1)

structure Node (LazySig : Type) where
  params : RelayedVoteAPI.Parameters
  send : Option ViewValue
  vproof : Option (ViewProof × ViewValue × Option ValueCertificate)
  start : Time
  votes : Dafny.Map NodeID (Runtime.Message × Signature)
  voters : Dafny.Map Runtime.Message (List (NodeID × Signature))
  cert : Option (Certificate × ViewValue)
  deriving Repr, Inhabited

instance {LazySig : Type} : DecidableEq (Node LazySig) := fun a b =>
  decidable_of_iff
    (a.params = b.params ∧ a.send = b.send ∧ a.vproof = b.vproof ∧
      a.start = b.start ∧
      a.votes = b.votes ∧ a.voters = b.voters ∧ a.cert = b.cert)
    (by cases a; cases b; simp)

def init {LazySig : Type} (params : RelayedVoteAPI.Parameters) : Node LazySig :=
  { params := params,
    send := none,
    vproof := none,
    start := 0,
    votes := Dafny.Map.empty,
    voters := Dafny.Map.empty,
    cert := none }

def empty {LazySig : Type} (params : RelayedVoteAPI.Parameters)
    (node : Node LazySig) : Bool :=
  node == init params

def leader {LazySig : Type} (node : Node LazySig) : NodeID :=
  RelayedVoteAPI.leader node.params

def isLeader {LazySig : Type} (node : Node LazySig) : Bool :=
  node.params.id == leader node

inductive Message where
  | rawVote (val : ViewValue)
  | vote (src : NodeID) (data : Runtime.Message) (proof : Option ViewProof)
  | retry (src : NodeID)
  | certificate (votedata : Runtime.Message)
      (voters : List (NodeID × Signature)) (proof : Option ViewProof)
  deriving DecidableEq, Repr, Inhabited

def encodeMessage (msg : Message) : Codec.BytesT :=
  let p0 : Codec.BytesT := [0].toByteArray
  let p1 : Codec.BytesT := [1].toByteArray
  let p2 : Codec.BytesT := [2].toByteArray
  let p3 : Codec.BytesT := [3].toByteArray

  match msg with
  | .rawVote val =>
    let rest : Codec.BytesT := match val with
      | some v => [1].toByteArray ++ v
      | none => [0].toByteArray
    p0 ++ rest
  | .vote src data proof =>
    let srcbytes := StreamCodec.encodeNat src
    let datalen := StreamCodec.encodeNat data.size
    let rest : Codec.BytesT := match proof with
      | some v => [1].toByteArray ++ v
      | none => [0].toByteArray
    p1 ++ srcbytes ++ datalen ++ data ++ rest
  | .retry src => p2 ++ StreamCodec.encodeNat src
  | .certificate votedata voters proof =>
    let datalen := StreamCodec.encodeNat votedata.size
    let rest : Codec.BytesT := match proof with
      | some v => [1].toByteArray ++ v
      | none => [0].toByteArray
    p3 ++ datalen ++ votedata ++ ProtocolDefinitions.encodeVoters voters ++ rest

def decodeMessage (data : Codec.BytesT) : Option Message :=
  if h : data.size < 1 then
    none
  else
    let p := data[0]'(by omega)
    if p = 0 then
      if h2 : data.size < 2 then
        none
      else
        let bit := data[1]'(by omega)
        if bit = 0 then
          some (.rawVote none)
        else if bit = 1 then
          some (.rawVote (some (data.drop 2)))
        else
          none
    else if p = 1 then
      if data.size < 2 then
        none
      else
        let (src, data1) := StreamCodec.decodeNat (data.drop 1)
        let (datalen, data2) := StreamCodec.decodeNat data1
        if h3 : data2.size < datalen + 1 then
          none
        else
          let data := data2.take datalen
          let bit := data2[datalen]'(by omega)
          if bit = 0 then
            some (.vote src data none)
          else
            some (.vote src data (some (data2.drop (datalen+1))))
    else if p = 3 then
      let (datalen, data1) := StreamCodec.decodeNat (data.drop 1)
      if data1.size < datalen then
        none
      else
        let votedata := data1.take datalen
        let (voters, rest) :=
          ProtocolDefinitions.decodeVoters (data1.drop datalen)
        if h4 : rest.size < 1 then
          none
        else if rest[0]'(by omega) = 0 then
          some (.certificate votedata voters none)
        else if rest[0]'(by omega) = 1 then
          some (.certificate votedata voters (some (rest.drop 1)))
        else
          none
    else if p = 2 then
      let (src, _unused) := StreamCodec.decodeNat (data.drop 1)
      some (.retry src)
    else
      none

def decodeMessageImpl (data : Codec.BytesT) : Option Message :=
  if h : data.size < 1 then
    none
  else
    let p := data[0]'(by omega)
    if p = 0 then
      if h2 : data.size < 2 then
        none
      else if data[1]'(by omega) = 0 then
        some (.rawVote none)
      else if data[1]'(by omega) = 1 then
        some (.rawVote (some (data.drop 2)))
      else
        none
    else if p = 1 then
      if data.size < 2 then
        none
      else
        let r1 := StreamCodec.decodeNatAt data 1
        let r2 := StreamCodec.decodeNatAt data r1.2
        let k := r2.2 + r2.1
        if hk : k < data.size then
          if data[k] = 0 then
            some (.vote r1.1 (data.extract r2.2 k) none)
          else
            some (.vote r1.1 (data.extract r2.2 k) (some (data.drop (k + 1))))
        else
          none
    else if p = 3 then
      let r1 := StreamCodec.decodeNatAt data 1
      if data.size - r1.2 < r1.1 then
        none
      else
        let k := r1.2 + r1.1
        let r := ProtocolDefinitions.decodeVoters (data.drop k)
        if h4 : r.2.size < 1 then
          none
        else if r.2[0]'(by omega) = 0 then
          some (.certificate (data.extract r1.2 k) r.1 none)
        else if r.2[0]'(by omega) = 1 then
          some (.certificate (data.extract r1.2 k) r.1 (some (r.2.drop 1)))
        else
          none
    else if p = 2 then
      some (.retry (StreamCodec.decodeNatAt data 1).1)
    else
      none

@[csimp] theorem decodeMessage_eq_impl :
    @decodeMessage = @decodeMessageImpl := by
  funext data
  unfold decodeMessage decodeMessageImpl
  by_cases h0 : data.size < 1
  · simp [h0]
  · simp only [h0, ↓reduceDIte]
    by_cases hp0 : data[0] = 0
    · simp [hp0]
    · by_cases hp1 : data[0] = 1
      · simp only [hp1, ↓reduceIte]
        by_cases h2 : data.size < 2
        · simp [h2]
        · simp only [h2, ↓reduceIte]
          rw [StreamCodec.decodeNatAt_spec data 1]
          simp only
          rw [StreamCodec.decodeNatAt_spec data
            (StreamCodec.decodeNatAt data 1).2]
          simp only
          generalize StreamCodec.decodeNatAt data 1 = r1
          generalize StreamCodec.decodeNatAt data r1.2 = r2
          obtain ⟨src, i1⟩ := r1
          obtain ⟨clen, j⟩ := r2
          simp only [ByteArray.size_drop, ByteArray.take_drop,
            ByteArray.drop_drop]
          by_cases hk : j + clen < data.size
          · have h3 : ¬ (data.size - j < clen + 1) := by omega
            simp only [h3, ↓reduceDIte, hk, ByteArray.getElem_drop,
              Nat.add_assoc]
          · have h3 : data.size - j < clen + 1 := by omega
            simp [h3, hk]
      · simp only [hp0, hp1, ↓reduceIte]
        by_cases hp3 : data[0] = 3
        · simp only [hp3, ↓reduceIte]
          rw [StreamCodec.decodeNatAt_spec data 1]
          simp only [ByteArray.size_drop, ByteArray.take_drop,
            ByteArray.drop_drop]
        · simp only [hp3, ↓reduceIte]
          by_cases hp2 : data[0] = 2
          · simp only [hp2, ↓reduceIte]
            rw [StreamCodec.decodeNatAt_spec data 1]
          · simp only [hp2, ↓reduceIte]

def messageCodec : Codec.Bytes Message :=
  { enc := encodeMessage, dec := decodeMessage }

def asyncVerifyCertificateSigs (_codec : Codec.Bytes Message)
    (verify : Verifier) (cert : Certificate) : List Future :=
  Dafny.Seq.gen cert.voters.length (fun i : Fin cert.voters.length =>
    verify cert.voters[i].1 cert.votedata cert.voters[i].2)

theorem asyncVerifyCertificateSigs_spec (codec : Codec.Bytes Message)
    (verify : Verifier) (cert : Certificate) : cert.voters.length =
      (asyncVerifyCertificateSigs codec verify cert).length := by
  simp [asyncVerifyCertificateSigs]

def checkCertificateVoterIDs (size : NodeID)
    (voters : List (NodeID × Signature)) : Bool :=
  if h : voters.length = 0 then
    true
  else
    (voters[0]'(by omega)).1 < size && checkCertificateVoterIDs size
        (voters.drop 1)
termination_by voters.length
decreasing_by simp; omega

def verifyCertificate (codec : Codec.Bytes Message) (verify : Verifier)
    (size : NodeID) (cert : Certificate) :
    RuntimeLibrary.FutureOption ViewValue :=
  let voters := voterIDs cert.voters
  if !Quorum.supermajority size voters.card then
    RuntimeLibrary.futureNone
  else if !checkCertificateVoterIDs size cert.voters then
    RuntimeLibrary.futureNone
  else
    let oval := codec.dec cert.votedata
    match oval with
    | some (.rawVote val) =>
      let futures := asyncVerifyCertificateSigs codec verify cert
      if RuntimeLibrary.futureAllTrue futures () then
        RuntimeLibrary.futureSome val
      else
        RuntimeLibrary.futureNone
    | _ => RuntimeLibrary.futureNone

def certificateFromLeader {LazySig : Type} (node : Node LazySig)
    (verify : Verifier) (emsg : Runtime.Message) (esigs : List Signature) :
    Bool :=
  isLeader node ||
    (esigs.length == 1 && verify (leader node) emsg esigs[0]! ())

def handleActive {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node LazySig)
    (rt : NodeRuntime.Input Env RelayedVoteAPI.Context LazySig) :
    Node LazySig × Env :=
  match rt.evt with
  | .interrupt =>
    let ctrl := rt.ctx.interrupt ()

    match ctrl with
    | .wake proof val ocert =>
      if node.vproof.isNone then
        ({ node with vproof := some (proof, val, ocert) }, rt.env)
      else
        (node, rt.env)

    | .send val proof =>
      if node.send.isSome then
        (node, rt.env)
      else
        let ores := rt.ctx.unseal_ proof ()
        let vproof := if node.vproof.isSome then node.vproof
          else if ores.isSome then some (proof, ores.get!.1,
                                                  ores.get!.2) else node.vproof
        let rmsg := Message.rawVote val
        let rmsgdata := codec.enc rmsg
        let sig := rt.sys.sign rmsgdata
        let msg := Message.vote node.params.id rmsgdata none
        let msgdata := codec.enc msg
        let env := rt.sys.transmit rt.env (leader node) msgdata [sig]
        ({ node with vproof := vproof, send := some val }, env)

    | .noop => (node, rt.env)

  | .timeout _ => (node, rt.env)

  | .message emsg esigs =>
    let omsg := codec.dec emsg
    match omsg with
    | none => (node, rt.env)
    | some msg =>
      match msg with
      | .vote src data proof =>
        if !isLeader node then
          (node, rt.env)
        else if src ∈ node.votes then
          (node, rt.env)
        else if src ≥ node.params.size then
          (node, rt.env)
        else if esigs.length ≠ 1 then
          (node, rt.env)
        else if node.vproof.isNone then
          (node, rt.sys.transmit rt.env src (codec.enc (.retry node.params.id)) [])
        else if node.cert.isSome then
          (node, rt.env)
        else
          let oval := codec.dec data
          match oval with
          | some (.rawVote ovalval) =>
            let sig := esigs[0]!
            let ok := rt.sys.verify src data sig

            let ores : RuntimeLibrary.FutureOption (ViewValue × Option
                    ValueCertificate) :=
              if node.vproof.isSome then RuntimeLibrary.futureNone
              else rt.ctx.unseal_ proof.get!
            let ok0 : Future :=
              if node.vproof.isSome then RuntimeLibrary.futureTrue
              else RuntimeLibrary.futureOptionBool ores

            if ok () && ok0 () then
              let votes := node.votes.insert src (data, sig)
              let vproof := if node.vproof.isSome then node.vproof
                else some (proof.get!, (ores ()).get!.1, (ores ()).get!.2)
              let vlist :=
                  if hd :
                  data ∈ node.voters then node.voters.get data hd else []
              let vlist' := vlist ++ [(src, sig)]
              let voters := node.voters.insert data vlist'
              let newq := Quorum.supermajority node.params.size vlist'.length &&
                  node.cert.isNone

              if newq then
                let cert0 : Certificate :=
                    { votedata := data, voters := vlist' }
                let cert := some (cert0, ovalval)
                let cmsgdata := codec.enc (.certificate data vlist' none)
                let env := RuntimeLibrary.transmitAll rt.sys.transmit rt.env
                  cmsgdata [rt.sys.sign cmsgdata] node.params.size
                ({ node with vproof := vproof, votes := votes, voters := voters,
                              cert := cert },
                  env)
              else
                ({ node with vproof := vproof, votes := votes, voters :=
                              voters }, rt.env)
            else
              (node, rt.env)
          | _ => (node, rt.env)

      | .certificate votedata voters proof =>
        if node.cert.isSome then
          (node, rt.env)
        else if isLeader node && node.vproof.isNone then
          (node, rt.env)
        else if node.vproof.isNone && proof.isNone then
          (node, rt.sys.transmit rt.env (leader node)
              (codec.enc (.retry node.params.id)) [])
        else
          let ores : RuntimeLibrary.FutureOption (ViewValue × Option
                  ValueCertificate) :=
            if node.vproof.isSome then RuntimeLibrary.futureNone
            else rt.ctx.unseal_ proof.get!
          let ok0 : Future :=
            if node.vproof.isSome then RuntimeLibrary.futureTrue
            else RuntimeLibrary.futureOptionBool ores
          if ok0 () && certificateFromLeader node rt.sys.verify emsg esigs then
            let cert0 : Certificate :=
              { votedata := votedata, voters := voters }
            match verifyCertificate codec rt.sys.verify node.params.size cert0
                () with
            | some val =>
              let vproof := if node.vproof.isSome then node.vproof
                else some (proof.get!, (ores ()).get!.1, (ores ()).get!.2)
              let env :=
                if isLeader node then
                  RuntimeLibrary.transmitAll rt.sys.transmit rt.env
                    (codec.enc (.certificate votedata voters none))
                    [rt.sys.sign (codec.enc (.certificate votedata voters none))]
                    node.params.size
                else rt.env
              ({ node with vproof := vproof, cert := some (cert0, val) }, env)
            | none => (node, rt.env)
          else
            (node, rt.env)

      | .retry src =>
        match node.cert, node.vproof with
        | some c, some vp =>
          let cmsg := Message.certificate c.1.votedata c.1.voters (some vp.1)
          (node, rt.sys.transmit rt.env src (codec.enc cmsg)
            (if isLeader node then [rt.sys.sign (codec.enc cmsg)] else []))
        | _, _ =>
          if node.vproof.isSome && node.send.isSome then
            let rmsg := Message.rawVote node.send.get!
            let rmsgdata := codec.enc rmsg
            let sig := rt.sys.sign rmsgdata
            let vmsg :=
                Message.vote node.params.id rmsgdata (some node.vproof.get!.1)
            let vmsgdata := codec.enc vmsg
            let env := rt.sys.transmit rt.env src vmsgdata [sig]
            (node, env)
          else
            (node, rt.env)

      | .rawVote _ => (node, rt.env)

def handleHelper {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node LazySig)
    (rt : NodeRuntime.Input Env RelayedVoteAPI.Context LazySig) :
    Node LazySig × Env :=
  if rt.ctx.retire () then
    (init node.params, rt.env)
  else
    handleActive codec node rt

def processNewVoteHelper{LazySig : Type}
    (checkViewProof : RelayedVoteAPI.CheckViewProofQ)
    (codec : Codec.Bytes Message) (node : Node LazySig)
    (verify : Verifier) (evt : Event) : Option (ViewValue × List
      (NodeID × Signature) × Bool × Option ViewProof × ViewProof) :=
  match evt with
  | .message emsg esigs =>
    let omsg := codec.dec emsg
    match omsg with
    | none => none
    | some msg =>
      match msg with
      | .vote src data proof =>
        if !isLeader node then
          none
        else if src ∈ node.votes then
          none
        else if src ≥ node.params.size then
          none
        else if esigs.length ≠ 1 then
          none
        else if node.vproof.isNone then
          none
        else if node.cert.isSome then
          none
        else
          let oval := codec.dec data
          match oval with
          | some (.rawVote ovalval) =>
            let ok0 : Future :=
              if node.vproof.isSome then RuntimeLibrary.futureTrue
              else checkViewProof proof.get!

            let sig := esigs[0]!
            let ok := verify src data sig

            let vlist :=
                if hd : data ∈ node.voters then node.voters.get data hd else []
            let vlist' := vlist ++ [(src, sig)]
            let newq := Quorum.supermajority node.params.size vlist'.length &&
                node.cert.isNone

            let mproof :=
                if node.vproof.isSome then node.vproof.get!.1 else proof.get!

            if ok () && ok0
                () then some (ovalval, vlist', newq, proof, mproof) else none
          | _ => none
      | _ => none
  | _ => none

def processNewVote {LazySig : Type}
    (codec : Codec.Bytes Message) (node : Node LazySig)
    (verify : Verifier) (evt : Event)
    (checkViewProof : RelayedVoteAPI.CheckViewProofQ) : Option
        (ViewValue × List (NodeID × Signature) × Bool ×
        Option ViewProof × ViewProof) :=
  processNewVoteHelper checkViewProof codec node verify evt

def checkSendableVote {LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node LazySig) (input : NodeRuntime.QueryInput LazySig) :
    RelayedVoteAPI.CheckViewProofQ → Option (ViewValue ×
      ViewProof × ValueCertificate) :=
  let process := processNewVote codec node input.sys.verify input.evt
  fun (checkViewProof : RelayedVoteAPI.CheckViewProofQ) =>
    let res := process checkViewProof
    if res.isSome && res.get!.2.2.1 then
      let vlist' := res.get!.2.1
      let votedata : Runtime.Message := match input.evt with
        | .message emsg _ =>
          match codec.dec emsg with
          | some (.vote _ data _) => data
          | _ => ByteArray.empty
        | _ => ByteArray.empty
      let cert0 : ValueCertificate :=
        { view := node.params.view, votedata := votedata, voters := vlist' }
      some (res.get!.1, res.get!.2.2.2.2, cert0)
    else
      none

def voteMakesQuorum {LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node LazySig) (evt : Event) : Bool :=
  match evt with
  | .message emsg _ =>
    match codec.dec emsg with
    | some (.vote _ data _) =>
      Quorum.supermajority node.params.size
        ((node.voters.getD data []).length + 1)
    | _ => false
  | _ => false

theorem voters_dite_eq_getD {LazySig : Type} (node : Node LazySig)
    (data : Runtime.Message) :
    (if hd : data ∈ node.voters then node.voters.get data hd else []) =
      node.voters.getD data [] := by
  by_cases hd : data ∈ node.voters
  · simp [hd, Dafny.Map.getD, Dafny.Map.get_eq_get? _ _ hd]
  · simp [hd, Dafny.Map.getD, (Dafny.Map.get?_eq_none_iff _ _).2 hd]

def checkSendableVoteImpl {LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node LazySig) (input : NodeRuntime.QueryInput LazySig) :
    RelayedVoteAPI.CheckViewProofQ → Option (ViewValue ×
      ViewProof × ValueCertificate) :=
  fun (checkViewProof : RelayedVoteAPI.CheckViewProofQ) =>
    if voteMakesQuorum codec node input.evt then
      checkSendableVote codec node input checkViewProof
    else
      none

@[csimp] theorem checkSendableVote_eq_impl :
    @checkSendableVote = @checkSendableVoteImpl := by
  funext LazySig codec node input checkViewProof
  simp only [checkSendableVoteImpl]
  split
  · rfl
  · rename_i h
    simp only [checkSendableVote, processNewVote, processNewVoteHelper]
    simp only [voteMakesQuorum] at h
    rcases input with ⟨sys, evt⟩
    cases evt with
    | message emsg esigs =>
      simp only at h ⊢
      rcases hd : codec.dec emsg with _ | msg
      · simp
      · rw [hd] at h
        cases msg with
        | vote src data proof =>
          simp only at h
          simp only [List.length_append, List.length_singleton,
            voters_dite_eq_getD, h, Bool.false_and]
          rcases hdd : codec.dec data with _ | m
          · simp
          · cases m <;> simp
            split_ifs <;> simp
        | _ => simp
    | _ => simp

def processNewCertificate {LazySig : Type}
    (checkViewProof : RelayedVoteAPI.CheckViewProofQ)
    (codec : Codec.Bytes Message) (node : Node LazySig) (verify : Verifier)
    (emsg : Runtime.Message) (esigs : List Signature)
    (votedata : Runtime.Message) (voters : List (NodeID × Signature))
    (proof : Option ViewProof) :
    Option (ViewValue × ViewProof × ValueCertificate) :=
  if node.cert.isSome then
    none
  else if isLeader node && node.vproof.isNone then
    none
  else if node.vproof.isNone && proof.isNone then
    none
  else
    let ok0 : Future :=
      if node.vproof.isSome then RuntimeLibrary.futureTrue
      else checkViewProof proof.get!
    if ok0 () && certificateFromLeader node verify emsg esigs then
      let cert0 : Certificate := { votedata := votedata, voters := voters }
      match verifyCertificate codec verify node.params.size cert0 () with
      | some val =>
        let mproof :=
            if node.vproof.isSome then node.vproof.get!.1 else proof.get!
        some (val, mproof,
          { view := node.params.view, votedata := votedata, voters := voters })
      | none => none
    else
      none

def checkSendableMessage {LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node LazySig) (input : NodeRuntime.QueryInput LazySig) :
    RelayedVoteAPI.CheckViewProofQ → Option (ViewValue ×
      ViewProof × ValueCertificate) :=
  fun (checkViewProof : RelayedVoteAPI.CheckViewProofQ) =>
    match input.evt with
    | .message emsg esigs =>
      match codec.dec emsg with
      | some (.vote _ _ _) => checkSendableVote codec node input checkViewProof
      | some (.certificate votedata voters proof) =>
        processNewCertificate checkViewProof codec node input.sys.verify
          emsg esigs votedata voters proof
      | _ => none
    | _ => none

def processNewVoteHelper2 {LazySig : Type} (unseal_ : PreprepareAPI.UnsealQ)
    (codec : Codec.Bytes Message) (node : Node LazySig)
    (verify : Verifier) (evt : Event) : Option (ViewProof × ViewValue ×
      Option ValueCertificate) :=
  match evt with
  | .message emsg esigs =>
    let omsg := codec.dec emsg
    match omsg with
    | none => none
    | some msg =>
      match msg with
      | .vote src data proof =>
        if !isLeader node then
          none
        else if src ∈ node.votes then
          none
        else if src ≥ node.params.size then
          none
        else if esigs.length ≠ 1 then
          none
        else if node.vproof.isNone then
          none
        else if proof.isNone then
          none
        else if node.cert.isSome then
          none
        else
          let oval := codec.dec data
          match oval with
          | some (.rawVote _) =>
            let ok0 := unseal_ proof.get!

            let sig := esigs[0]!
            let ok := verify src data sig

            if ok () then
              let res := ok0 ()
              match res with
              | some v => some (proof.get!, v.1, v.2)
              | none => none
            else
              none

          | _ => none
      | .certificate votedata voters proof =>
        if node.cert.isSome then
          none
        else if isLeader node && node.vproof.isNone then
          none
        else if !certificateFromLeader node verify emsg esigs then
          none
        else
          match proof with
          | none => none
          | some p =>
            match unseal_ p () with
            | none => none
            | some v =>
              let cert0 : Certificate :=
                { votedata := votedata, voters := voters }
              match verifyCertificate codec verify node.params.size cert0 ()
                  with
              | some _ => some (p, v.1, v.2)
              | none => none
      | _ => none
  | _ => none

def checkEnterView {LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node LazySig) (input : NodeRuntime.QueryInput LazySig) :
    PreprepareAPI.UnsealQ → Option (ViewProof × ViewValue ×
        Option ValueCertificate) :=
  if node.vproof.isNone then
    fun (unseal_ : PreprepareAPI.UnsealQ) =>
      processNewVoteHelper2 unseal_ codec node input.sys.verify input.evt
  else
    fun (_unseal : PreprepareAPI.UnsealQ) => none

def getCertificate {LazySig : Type} (_codec : Codec.Bytes Message)
    (node : Node LazySig) : RelayedVoteAPI.GetCertificateQ :=
  fun () =>
    match node.cert with
    | some c =>
      some
          ({ view := node.params.view, votedata := c.1.votedata, voters :=
              c.1.voters }, c.2)
    | none => none

def checkCertificateHelper {LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node LazySig) (input : NodeRuntime.QueryInput LazySig)
    (cert : ValueCertificate) : RuntimeLibrary.FutureOption ViewValue :=
  if cert.view ≠ node.params.view then
    RuntimeLibrary.futureNone
  else
    let scert : Certificate :=
        { votedata := cert.votedata, voters := cert.voters }
    verifyCertificate codec input.sys.verify node.params.size scert

def checkCertificate {LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node LazySig) (input : NodeRuntime.QueryInput LazySig) :
    RelayedVoteAPI.CheckCertificateQ :=
  fun (cert : ValueCertificate) => checkCertificateHelper codec node input cert

def getViewProof {LazySig : Type} (node : Node LazySig) :
    RuntimeLibrary.FutureOption ViewProof :=
  fun () =>
    match node.vproof with
    | some v => some v.1
    | none => none

def hasCertificate {LazySig : Type} (node : Node LazySig) : Future :=
  fun () => node.cert.isSome

def interfaceHelper {LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node LazySig) (input : NodeRuntime.QueryInput LazySig) :
    RelayedVoteAPI.Query :=
  { getCertificate := RelayedVoteImplementation.getCertificate codec node,
    checkCertificate :=
      RelayedVoteImplementation.checkCertificate codec node input,
    getViewProof := RelayedVoteImplementation.getViewProof node,
    nowEnterView := checkEnterView codec node input,
    nowSendableMessage := checkSendableMessage codec node input,
    hasCertificate := RelayedVoteImplementation.hasCertificate node }

def interface {LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node LazySig) (input : ProgramQuery.Input LazySig) :
    RelayedVoteAPI.Query :=
  interfaceHelper codec node (input.atNodes node.params.dir)

def handle {Env LazySig : Type} (codec : Codec.Bytes Message) :
    Runtime.Handler (Node LazySig) Env RelayedVoteAPI.Context LazySig :=
  fun (node : Node LazySig)
      (rt : Runtime.Input Env RelayedVoteAPI.Context LazySig) =>
    handleHelper codec node (rt.atNodes node.params.dir)

abbrev ProgramT (Env LazySig : Type) :=
  ProgramCodec.ProgramT RelayedVoteAPI.Parameters (Node LazySig) Env Message
    RelayedVoteAPI.Context LazySig

def program {Env LazySig : Type} : ProgramT Env LazySig :=
  { init := RelayedVoteImplementation.init, empty :=
      RelayedVoteImplementation.empty, handle :=
      RelayedVoteImplementation.handle }

abbrev ProgramX (Env LazySig : Type) :=
  ProgramBuilder.Leaf RelayedVoteAPI.Parameters (Node LazySig) Env Message
    RelayedVoteAPI.Context LazySig RelayedVoteAPI.Query

def pp0 : RelayedVoteAPI.Parameters :=
  { leader0 := 0, dir := default, id := 0, view := 0 }

def leaf {Env LazySig : Type} : ProgramX Env LazySig :=
  { pp0 := RelayedVoteImplementation.pp0, init :=
      RelayedVoteImplementation.init, empty :=
      RelayedVoteImplementation.empty, handle :=
      RelayedVoteImplementation.handle, iface := interface,
    codec := messageCodec }

instance instIds : ProofBuilder.Params.Ids RelayedVoteAPI.Parameters :=
  ⟨RelayedVoteAPI.Parameters.dir, RelayedVoteAPI.Parameters.id⟩

theorem implParamsOk_of_ui {dir : Runtime.Directory}
    {params : List (Option RelayedVoteAPI.Parameters)}
    (h : ProofBuilder.Params.UI dir params) : implParamsOkAt dir params :=
  h

end RelayedVoteImplementation
