import Lib4.Pbft3.ParamsQuorum
import Framework.Dafny.Core
import Framework.Quorum
import Framework.Std.Program.ProgramBuilder
import Lib4H.HotStuff.HSViewChangeVoteAPI

open Runtime (NodeID Time Signature Future)
open NodeRuntime (Verifier)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)

namespace HSViewChangeVoteImplementation

def implParamsOk (params : List (Option HSViewChangeVoteAPI.Parameters)) :
    Prop :=
  ProofBuilder.Params.Identities HSViewChangeVoteAPI.Parameters.size
      HSViewChangeVoteAPI.Parameters.id params ∧
    ProofBuilder.Params.HonestQuorum params

def implParamsOkAt (dir : Runtime.Directory)
    (params : List (Option HSViewChangeVoteAPI.Parameters)) : Prop :=
  implParamsOk params ∧
    ProofBuilder.Params.DirectoryAt HSViewChangeVoteAPI.Parameters.dir dir
      params

abbrev Input (Env LazySig : Type) :=
    NodeRuntime.Input Env HSViewChangeVoteAPI.Context LazySig

structure Record where
  raw : Runtime.Message
  pcert : Option ValueCertificate
  sig : Signature
  deriving DecidableEq, Repr, Inhabited

structure Certificate where
  voters : List (NodeID × Record)
  deriving DecidableEq, Repr, Inhabited

inductive Message where
  | rawVote (pcert : Option ValueCertificate)
  | vote (src : NodeID) (raw : Runtime.Message) (proof : ViewProof)
  | entry (proof : ViewProof)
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

def decodeVoterRecords (codec : Codec.Bytes Message) (data : Codec.BytesT) :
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
    if rawlen > data2.size then
      none
    else
      let raw := data2.take rawlen
      let r3 := StreamCodec.decodeNat (data2.drop rawlen)
      let siglen := r3.1
      let data3 := r3.2
      if siglen > data3.size then
        none
      else
        let sig := data3.take siglen
        let omsg := codec.dec raw
        match omsg with
        | some (.rawVote pcert) =>
          let rest := decodeVoterRecords codec (data3.drop siglen)
          rest.map fun r =>
            let rec_ : Record := { raw := raw, pcert := pcert, sig := sig }
            ([(src, rec_)] ++ r.1, r.2)
        | _ => none
termination_by data.size
decreasing_by
  have h1 := ProtocolDefinitions.decodeNat_length_le (data.drop 1)
  have h2 := ProtocolDefinitions.decodeNat_length_le
      (StreamCodec.decodeNat (data.drop 1)).2
  have h3 := ProtocolDefinitions.decodeNat_length_le
    ((StreamCodec.decodeNat (StreamCodec.decodeNat (data.drop 1)).2).2.drop
      (StreamCodec.decodeNat (StreamCodec.decodeNat (data.drop 1)).2).1)
  simp only [ByteArray.size_drop] at *
  omega

def encodeCertificate (cert : Certificate) : ViewProof :=
  encodeVoterRecords cert.voters

theorem encodeCertificate_shape (cert : Certificate) :
    ProtocolDefinitions.NewViewProofShape (encodeCertificate cert) := by
  unfold ProtocolDefinitions.NewViewProofShape encodeCertificate
  rw [encodeVoterRecords]
  split
  · exact Or.inl rfl
  · exact Or.inr (by simp)

def decodeCertificate (codec : Codec.Bytes Message)
    (vproof : ViewProof) : Option Certificate :=
  let res := decodeVoterRecords codec vproof
  match res with
  | none => none
  | some r => some { voters := r.1 }

structure Node (LazySig : Type) where
  params : HSViewChangeVoteAPI.Parameters
  send : Option (Option (ValueCertificate × ViewValue))
  vproof : Option (ViewProof × ViewValue × Option ValueCertificate)
  start : Time
  sent : Time
  time : Time
  votes : Dafny.Map NodeID (Record × ViewValue)
  voters : List (NodeID × Record)
  cert : Option Certificate
  deriving Repr, Inhabited

instance {LazySig : Type} : DecidableEq (Node LazySig) := fun a b =>
  decidable_of_iff
    (a.params = b.params ∧ a.send = b.send ∧ a.vproof = b.vproof ∧
      a.start = b.start ∧
      a.sent = b.sent ∧ a.time = b.time ∧ a.votes = b.votes ∧
        a.voters = b.voters ∧
      a.cert = b.cert)
    (by cases a; cases b; simp)

def init {LazySig : Type} (params : HSViewChangeVoteAPI.Parameters) :
    Node LazySig :=
  { params := params,
    send := none,
    vproof := none,
    start := 0,
    sent := 0,
    time := 0,
    votes := Dafny.Map.empty,
    voters := [],
    cert := none }

def empty {LazySig : Type} (params : HSViewChangeVoteAPI.Parameters)
    (node : Node LazySig) : Bool :=
  node == init params

def encodeMessage (msg : Message) : Codec.BytesT :=
  let p0 : Codec.BytesT := [0].toByteArray
  let p1 : Codec.BytesT := [1].toByteArray

  match msg with
  | .rawVote pcert =>
    let rest : Codec.BytesT := match pcert with
      | some v => [1].toByteArray ++
          ProtocolDefinitions.encodeValueCertificate v
      | none => [0].toByteArray
    p0 ++ rest
  | .vote src raw proof =>
    let srcbytes := StreamCodec.encodeNat src
    let datalen := StreamCodec.encodeNat raw.size
    p1 ++ srcbytes ++ datalen ++ raw ++ proof
  | .entry proof =>
    let p2 : Codec.BytesT := [2].toByteArray
    p2 ++ proof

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
        else
          let pcert := ProtocolDefinitions.decodeValueCertificate (data.drop 2)
          some (.rawVote pcert)
    else if p = 2 then
      some (.entry (data.drop 1))
    else
      if data.size < 2 then
        none
      else
        let (src, data1) := StreamCodec.decodeNat (data.drop 1)
        let (datalen, data2) := StreamCodec.decodeNat data1
        if data2.size < datalen then
          none
        else
          let data := data2.take datalen
          some (.vote src data (data2.drop datalen))

def messageCodec : Codec.Bytes Message :=
  { enc := encodeMessage, dec := decodeMessage }

def asyncVerifyCertificateSigs
    (checkPrepareCertificate : HSViewChangeVoteAPI.CheckPrepareCertificateQ)
    (_codec : Codec.Bytes Message) (verify : Verifier)
    (size : NodeID) (cert : Certificate) :
    List (RuntimeLibrary.FutureOption (Option (ViewValue ×
          ValueCertificate))) :=
  Dafny.Seq.gen cert.voters.length (fun i : Fin cert.voters.length =>
    let pcert := cert.voters[i].2.pcert
    let ok1 := verify cert.voters[i].1 cert.voters[i].2.raw cert.voters[i].2.sig
    let fok2 : RuntimeLibrary.FutureOption ViewValue :=
      if pcert.isSome then checkPrepareCertificate
                            pcert.get! else RuntimeLibrary.futureNone

    fun () =>
      if cert.voters[i].1 ≥ size then
        none
      else if ok1 () then
        let ok2 := fok2 ()
        if pcert.isNone then
          some none
        else if ok2.isSome then
          some (some (ok2.get!, pcert.get!))
        else
          none
      else
        none)

theorem asyncVerifyCertificateSigs_spec
    (checkPrepareCertificate : HSViewChangeVoteAPI.CheckPrepareCertificateQ)
    (codec : Codec.Bytes Message) (verify : Verifier)
    (size : NodeID) (cert : Certificate) :
    (asyncVerifyCertificateSigs checkPrepareCertificate codec verify
      size cert).length = cert.voters.length := by
  simp [asyncVerifyCertificateSigs]

def greatestCertificateIndex (size : NodeID)
    (voters : List (NodeID × Record)) : Nat :=
  if h : voters.length = 0 then
    0
  else
    let max := greatestCertificateIndex size (voters.drop 1)
    let ok0 := decide ((voters[0]'(by omega)).1 < size)
    if h2 : max ≥ (voters.drop 1).length then
      if ok0 then
        0
      else
        max+1
    else
      if ok0 then
        let pcert0 := (voters[0]'(by omega)).2.pcert
        let pcert := ((voters.drop 1)[max]'(by omega)).2.pcert

        let view0 := if pcert0.isNone then 0 else pcert0.get!.view + 1
        let view := if pcert.isNone then 0 else pcert.get!.view + 1

        if view0 > view then
          0
        else
          max + 1
      else
        max+1
termination_by voters.length
decreasing_by simp; omega

def resolveAllFutures {T : Type}
    (futures : List (RuntimeLibrary.FutureOption T)) : Option (List T) :=
  if h : futures.length = 0 then
    some []
  else
    let rest := resolveAllFutures (futures.drop 1)
    match rest with
    | none => none
    | some restv =>
      let res := (futures[0]'(by omega)) ()
      match res with
      | none => none
      | some v => some ([v] ++ restv)
termination_by futures.length
decreasing_by simp; omega

theorem resolveAllFutures_length {T : Type}
    (futures : List (RuntimeLibrary.FutureOption T))
    (r : List T) (hr : resolveAllFutures futures = some r) :
      futures.length = r.length := by
  induction futures generalizing r with
  | nil =>
    rw [resolveAllFutures] at hr
    simp at hr
    subst hr
    rfl
  | cons f fs ih =>
    rw [resolveAllFutures] at hr
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.drop_succ_cons, List.drop_zero] at hr
    split at hr
    · exact absurd hr (by simp)
    next restv hrest =>
      split at hr
      · exact absurd hr (by simp)
      · simp only [Option.some.injEq] at hr
        subst hr
        simp [ih restv hrest]

def voterIDs (voters : List (NodeID × Record)) : Finset NodeID :=
  Dafny.Set.ofFn voters.length (fun i => (voters[i]!).1)

def verifyCertificate
    (checkPrepareCertificate : HSViewChangeVoteAPI.CheckPrepareCertificateQ)
    (codec : Codec.Bytes Message) (verify : Verifier)
    (size : NodeID) (cert : Certificate) : RuntimeLibrary.FutureOption
      (Option (ViewValue × ValueCertificate)) :=
  let idx := greatestCertificateIndex size cert.voters

  if !Quorum.supermajority size (voterIDs cert.voters).card then
    RuntimeLibrary.futureNone
  else if h : idx ≥ cert.voters.length then
    RuntimeLibrary.futureNone
  else
    let voter := cert.voters[idx]'(by omega)
    let oval := codec.dec voter.2.raw
    match oval with
    | some (.rawVote _) =>
      let futures := resolveAllFutures
        (asyncVerifyCertificateSigs checkPrepareCertificate codec
            verify size cert)
      match futures with
      | some fs =>
        let val := fs[idx]!
        RuntimeLibrary.futureSome val
      | none => RuntimeLibrary.futureNone
    | _ => RuntimeLibrary.futureNone

def enterBy {LazySig : Type} (node : Node LazySig) (clock : Nat)
    (ctrl : HSViewChangeVoteAPI.InterruptR) (proof : ViewProof) :
    Node LazySig :=
  let vseal : ViewValue × Option ValueCertificate :=
    match ctrl with
    | .wake _ val ocert => (val, ocert)
    | .noop => (none, none)
  let time :=
    if node.vproof.isNone && clock > node.time then clock else node.time
  let start := if node.vproof.isNone then time else node.start
  let sent := if node.vproof.isNone then time else node.sent
  let vproof := if node.vproof.isSome then node.vproof
    else some (proof, vseal.1, vseal.2)
  { node with vproof := vproof, time := time, start := start, sent := sent }

def relayEntry {Env LazySig : Type} (codec : Codec.Bytes Message)
    (old new : Node LazySig) (transmit : NodeRuntime.Transmitter Env LazySig)
    (env : Env) : Env :=
  if old.vproof.isNone then
    match new.vproof with
    | some vp =>
      RuntimeLibrary.transmitAll transmit env (codec.enc (.entry vp.1)) []
        new.params.size
    | none => env
  else
    env

def handleHelper {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node LazySig)
    (rt : NodeRuntime.Input Env HSViewChangeVoteAPI.Context LazySig) :
    Node LazySig × Env :=

  match rt.evt with
  | .interrupt =>
    let ctrl := rt.ctx.interrupt ()

    match ctrl with
    | .wake proof val ocert =>
      if node.vproof.isNone then
        let time :=
            if rt.sys.clock () > node.time then rt.sys.clock () else node.time
        let node' : Node LazySig :=
          { node with vproof := some (proof, val, ocert), time := time,
                      start := time, sent := time }
        (node', relayEntry codec node node' rt.sys.transmit rt.env)
      else
        (node, rt.env)

    | .noop => (node, rt.env)

  | .timeout etime =>
    if node.vproof.isSome then
      let time := if etime > node.time then etime else node.time
      let start := if node.vproof.isNone then time else node.start
      let sent := if node.vproof.isNone then time else node.sent
      let left := rt.ctx.left ()
      let failures := rt.ctx.failures ()

      if !left && node.send.isNone &&
          ProtocolDefinitions.expired node.params.duration0
          node.params.size
          failures start time && node.vproof.isSome then
        let pcert0' := rt.ctx.getPrepareCertificate ()
        let vpcert := if node.vproof.get!.2.2.isSome then
          some (node.vproof.get!.2.2.get!, node.vproof.get!.2.1) else none
        let pcert0 := if pcert0'.isSome then some pcert0'.get! else vpcert
        let pcert := if pcert0.isSome then some pcert0.get!.1 else none
        let rmsg := Message.rawVote pcert
        let rmsgdata := codec.enc rmsg
        let sig := rt.sys.sign rmsgdata
        let vmsg := Message.vote node.params.id rmsgdata node.vproof.get!.1
        let vmsgdata := codec.enc vmsg
        let env :=
          RuntimeLibrary.transmitAll rt.sys.transmit rt.env vmsgdata [sig]
          node.params.size
        ({ node with time := time, start := start, sent := time, send :=
                      some pcert0 }, env)

      else if !left && node.send.isSome && ProtocolDefinitions.expired
            node.params.duration0
          node.params.size failures node.sent time && node.vproof.isSome then
        let pcert0 := node.send.get!
        let pcert := if pcert0.isSome then some pcert0.get!.1 else none
        let rmsg := Message.rawVote pcert
        let rmsgdata := codec.enc rmsg
        let sig := rt.sys.sign rmsgdata
        let vmsg := Message.vote node.params.id rmsgdata node.vproof.get!.1
        let vmsgdata := codec.enc vmsg
        let env :=
          RuntimeLibrary.transmitAll rt.sys.transmit rt.env vmsgdata [sig]
          node.params.size
        ({ node with time := time, start := start, sent := time }, env)

      else
        ({ node with time := time, start := start, sent := sent }, rt.env)
    else
      (node, rt.env)

  | .message emsg esigs =>
    let omsg := codec.dec emsg
    match omsg with
    | none => (node, rt.env)
    | some msg =>
      match msg with
      | .rawVote _ => (node, rt.env)
      | .vote src raw proof =>
        if src ∈ node.votes then
          (node, rt.env)
        else if src ≥ node.params.size then
          (node, rt.env)
        else if esigs.length ≠ 1 then
          (node, rt.env)
        else
          let oval := codec.dec raw
          match oval with
          | some (.rawVote pcert) =>
            let ok1 := rt.sys.verify src raw esigs[0]!
            let fok2 : RuntimeLibrary.FutureOption ViewValue :=
              if pcert.isSome then rt.ctx.checkPrepareCertificate pcert.get!
              else RuntimeLibrary.futureNone
            let ok3 : Future :=
              if node.vproof.isSome then RuntimeLibrary.futureTrue
              else rt.ctx.checkViewProof proof

            let rec_ : Record :=
                { raw := raw, pcert := pcert, sig := esigs[0]! }
            let voters := node.voters ++ [(src, rec_)]

            let ok2 := fok2 ()
            if ok1 () && ok3 () then
              let entered :=
                enterBy node (rt.sys.clock ()) (rt.ctx.interrupt ()) proof
              let vproof := entered.vproof
              let time := entered.time
              let start := entered.start
              let sent := entered.sent
              let env0 := relayEntry codec node entered rt.sys.transmit rt.env

              if !(!pcert.isSome || ok2.isSome) then
                ({ node with vproof := vproof, time := time, start := start,
                              sent := sent },
                  env0)

              else
                let vval := if pcert.isSome then ok2.get! else none

                let votes := node.votes.insert src (rec_, vval)
                let newq :=
                  Quorum.supermajority node.params.size voters.length &&
                  node.cert.isNone
                let cert :=
                    if newq then some { voters := voters } else node.cert

                let newv :=
                  Quorum.superminority node.params.size voters.length &&
                  node.send.isNone
                if newv then
                  let pcert0' := rt.ctx.getPrepareCertificate ()
                  let vpcert := if vproof.get!.2.2.isSome then
                    some (vproof.get!.2.2.get!, vproof.get!.2.1) else none
                  let pcert0 :=
                      if pcert0'.isSome then some pcert0'.get! else vpcert
                  let pcert :=
                      if pcert0.isSome then some pcert0.get!.1 else none

                  let rmsg := Message.rawVote pcert
                  let rmsgdata := codec.enc rmsg
                  let sig := rt.sys.sign rmsgdata
                  let vmsg := Message.vote node.params.id rmsgdata vproof.get!.1
                  let vmsgdata := codec.enc vmsg
                  let env := RuntimeLibrary.transmitAll rt.sys.transmit
                    env0 vmsgdata [sig] node.params.size
                  ({ node with vproof := vproof, time := time, start :=
                                start, sent := sent,
                               votes := votes, voters := voters, cert := cert,
                               send := some pcert0 }, env)
                else
                  ({ node with vproof := vproof, time := time, start :=
                                start, sent := sent,
                               votes := votes, voters := voters, cert :=
                                 cert }, env0)

            else
              (node, rt.env)
          | _ => (node, rt.env)
      | .entry proof =>
        if node.vproof.isNone then
          let ok3 : Future := rt.ctx.checkViewProof proof
          if ok3 () then
            let entered :=
              enterBy node (rt.sys.clock ()) (rt.ctx.interrupt ()) proof
            (entered, relayEntry codec node entered rt.sys.transmit rt.env)
          else
            (node, rt.env)
        else
          (node, rt.env)

def handle {Env LazySig : Type} (codec : Codec.Bytes Message) :
    Runtime.Handler (Node LazySig) Env HSViewChangeVoteAPI.Context LazySig :=
  fun (node : Node LazySig)
      (rt : Runtime.Input Env HSViewChangeVoteAPI.Context LazySig) =>
    handleHelper codec node (rt.atNodes node.params.dir)

def checkTimedOut {LazySig : Type} (_codec : Codec.Bytes Message)
    (node : Node LazySig) (_input : NodeRuntime.QueryInput LazySig) : Future :=
  fun () => node.send.isSome

def checkEnterViewHelper {LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node LazySig) (input : NodeRuntime.QueryInput LazySig)
    (checkPrepareCertificate : HSViewChangeVoteAPI.CheckPrepareCertificateQ)
    (checkViewProof : HSViewChangeVoteAPI.CheckViewProofQ) :
    RuntimeLibrary.FutureOption ViewProof :=
  match input.evt with
  | .message emsg esigs =>
    if node.vproof.isNone then
      let omsg := codec.dec emsg
      match omsg with
      | some (.vote src raw proof) =>
        let oval := codec.dec raw
        match oval with
        | some (.rawVote pcert) =>
          if !(src ∈ node.votes) && src < node.params.size &&
              esigs.length == 1 then
            let ok1 := input.sys.verify src raw esigs[0]!
            let _fok2 : RuntimeLibrary.FutureOption ViewValue :=
              if pcert.isSome then checkPrepareCertificate pcert.get!
              else RuntimeLibrary.futureNone
            let ok3 : Future :=
              if node.vproof.isSome then RuntimeLibrary.futureTrue
              else checkViewProof proof

            let rec_ : Record :=
                { raw := raw, pcert := pcert, sig := esigs[0]! }
            let _voters := node.voters ++ [(src, rec_)]

            fun () =>

              if ok1 () && ok3 () then
                let vproof :=
                    if node.vproof.isSome then node.vproof.get!.1 else proof

                some vproof

              else
                none
          else
            RuntimeLibrary.futureNone
        | _ => RuntimeLibrary.futureNone
      | some (.entry proof) =>
        let ok3 : Future := checkViewProof proof
        fun () => if ok3 () then some proof else none
      | _ => RuntimeLibrary.futureNone
    else
      RuntimeLibrary.futureNone
  | _ => RuntimeLibrary.futureNone

def checkEnterView {LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node LazySig) (input : NodeRuntime.QueryInput LazySig)
    (checkPrepareCertificate : HSViewChangeVoteAPI.CheckPrepareCertificateQ)
    (checkViewProof : HSViewChangeVoteAPI.CheckViewProofQ) :
    RuntimeLibrary.FutureOption ViewProof :=
  checkEnterViewHelper codec node input checkPrepareCertificate checkViewProof

def checkSendableMessageHelper {LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node LazySig) (input : NodeRuntime.QueryInput LazySig)
    (checkPrepareCertificate : HSViewChangeVoteAPI.CheckPrepareCertificateQ)
    (checkViewProof : HSViewChangeVoteAPI.CheckViewProofQ) :
    RuntimeLibrary.FutureOption (ViewValue × Option ValueCertificate ×
        ViewProof) :=
  match input.evt with
  | .message emsg esigs =>
    let omsg := codec.dec emsg
    match omsg with
    | some (.vote src raw proof) =>
      let oval := codec.dec raw
      match oval with
      | some (.rawVote pcert) =>
        if !(src ∈ node.votes) && src < node.params.size &&
            esigs.length == 1 then
          let ok1 := input.sys.verify src raw esigs[0]!
          let fok2 : RuntimeLibrary.FutureOption ViewValue :=
            if pcert.isSome then checkPrepareCertificate pcert.get!
            else RuntimeLibrary.futureNone
          let ok3 : Future :=
            if node.vproof.isSome then RuntimeLibrary.futureTrue
            else checkViewProof proof

          let rec_ : Record := { raw := raw, pcert := pcert, sig := esigs[0]! }
          let voters := node.voters ++ [(src, rec_)]

          fun () =>
            let ok2 := fok2 ()
            if (!pcert.isSome || ok2.isSome) && ok1 () && ok3 () &&
                Quorum.supermajority node.params.size voters.length &&
                  node.cert.isNone then
              let vval := if pcert.isSome then ok2.get! else none
              let votes := node.votes.insert src (rec_, vval)
              let idx := greatestCertificateIndex node.params.size voters
              if hi : idx < voters.length then
                if hm : (voters[idx]'hi).1 ∈ votes then
                  let vrec := votes.get (voters[idx]'hi).1 hm
                  some (vrec.2, vrec.1.pcert, encodeCertificate
                      { voters := voters })
                else
                  none
              else
                none
            else
              none
        else
          RuntimeLibrary.futureNone
      | _ => RuntimeLibrary.futureNone
    | _ => RuntimeLibrary.futureNone
  | _ => RuntimeLibrary.futureNone

def checkSendableMessage {LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node LazySig) (input : NodeRuntime.QueryInput LazySig)
    (checkPrepareCertificate : HSViewChangeVoteAPI.CheckPrepareCertificateQ)
    (checkViewProof : HSViewChangeVoteAPI.CheckViewProofQ) :
    RuntimeLibrary.FutureOption (ViewValue × Option
        ValueCertificate × ViewProof) :=
  checkSendableMessageHelper codec node input
      checkPrepareCertificate checkViewProof

def checkReceivedMessageHelper {LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node LazySig) (input : NodeRuntime.QueryInput LazySig)
    (checkPrepareCertificate : HSViewChangeVoteAPI.CheckPrepareCertificateQ)
    (proof : ViewProof) : RuntimeLibrary.FutureOption (Option (ViewValue ×
          ValueCertificate)) :=
  let ocert := decodeCertificate codec proof
  match ocert with
  | none => RuntimeLibrary.futureNone
  | some c =>
    verifyCertificate checkPrepareCertificate codec input.sys.verify
        node.params.size c

def checkReceivedMessage {LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node LazySig) (input : NodeRuntime.QueryInput LazySig)
    (checkPrepareCertificate : HSViewChangeVoteAPI.CheckPrepareCertificateQ)
    (proof : ViewProof) : RuntimeLibrary.FutureOption (Option
        (ViewValue × ValueCertificate)) :=
  checkReceivedMessageHelper codec node input checkPrepareCertificate proof

def checkCurrent {LazySig : Type} (node : Node LazySig) (_ : Unit) : Bool :=
  node.vproof.isSome

def getCertificateImpl {LazySig : Type} (node : Node LazySig) (_ : Unit) :
    Option (Option (ValueCertificate × ViewValue)) :=
  node.send

def getView {LazySig : Type} (node : Node LazySig) (_ : Unit) : View :=
  node.params.view

def interfaceHelper {LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node LazySig) (input : NodeRuntime.QueryInput LazySig) :
    HSViewChangeVoteAPI.Query :=
  { getView := HSViewChangeVoteImplementation.getView node,
    checkCurrent := HSViewChangeVoteImplementation.checkCurrent node,
    checkTimedOut :=
      HSViewChangeVoteImplementation.checkTimedOut codec node input,
    getCertificate := getCertificateImpl node,
    nowSendableMessage := checkSendableMessage codec node input,
    checkReceivedMessage := HSViewChangeVoteImplementation.checkReceivedMessage
      codec node input,
    nowEnterView := checkEnterView codec node input }

def interface {LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node LazySig) (input : ProgramQuery.Input LazySig) :
    HSViewChangeVoteAPI.Query :=
  interfaceHelper codec node (input.atNodes node.params.dir)

abbrev ProgramT (Env LazySig : Type) :=
  ProgramCodec.ProgramT HSViewChangeVoteAPI.Parameters (Node LazySig) Env
    Message HSViewChangeVoteAPI.Context LazySig

def program {Env LazySig : Type} : ProgramT Env LazySig :=
  { init := HSViewChangeVoteImplementation.init, empty :=
      HSViewChangeVoteImplementation.empty, handle :=
      HSViewChangeVoteImplementation.handle }

abbrev ProgramX (Env LazySig : Type) :=
  ProgramBuilder.Leaf HSViewChangeVoteAPI.Parameters (Node LazySig) Env Message
    HSViewChangeVoteAPI.Context LazySig HSViewChangeVoteAPI.Query

def pp0 : HSViewChangeVoteAPI.Parameters :=
    { dir := default, duration0 := 0, id := 0, view := 0 }

def leaf {Env LazySig : Type} : ProgramX Env LazySig :=
  { pp0 := HSViewChangeVoteImplementation.pp0, init :=
      HSViewChangeVoteImplementation.init, empty :=
      HSViewChangeVoteImplementation.empty, handle :=
      HSViewChangeVoteImplementation.handle, iface := interface,
    codec := messageCodec }

instance instIds : ProofBuilder.Params.Ids HSViewChangeVoteAPI.Parameters :=
  ⟨HSViewChangeVoteAPI.Parameters.dir, HSViewChangeVoteAPI.Parameters.id⟩

theorem implParamsOk_of_ui {dir : Runtime.Directory}
    {params : List (Option HSViewChangeVoteAPI.Parameters)}
    (h : ProofBuilder.Params.UI dir params) : implParamsOkAt dir params :=
  h

end HSViewChangeVoteImplementation
