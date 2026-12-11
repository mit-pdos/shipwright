import Lib4.Pbft3.ParamsQuorum
import Framework.Dafny.Core
import Framework.Quorum
import Framework.Std.Program.ProgramBuilder
import Lib4.Pbft3.EphemeralVoteAPI

open Runtime (NodeID Time Event Signature Future)
open NodeRuntime (Verifier)
open ProtocolDefinitions (ViewValue ViewProof ValueCertificate)

namespace EphemeralVoteImplementation
open EphemeralVoteAPI (valDigest)

def implParamsOk (params : List (Option EphemeralVoteAPI.Parameters)) : Prop :=
  ProofBuilder.Params.Identities EphemeralVoteAPI.Parameters.size
      EphemeralVoteAPI.Parameters.id params ∧
    ProofBuilder.Params.HonestQuorum params

def implParamsOkAt (dir : Runtime.Directory)
    (params : List (Option EphemeralVoteAPI.Parameters)) : Prop :=
  implParamsOk params ∧
    ProofBuilder.Params.DirectoryAt EphemeralVoteAPI.Parameters.dir dir params

structure Certificate where
  votedata : Runtime.Message
  voters : List (NodeID × Signature)
  deriving DecidableEq, Repr, Inhabited

def voterIDs (voters : List (NodeID × Signature)) : Finset NodeID :=
  Dafny.Set.ofFn voters.length (fun i => (voters[i]!).1)

structure Node (LazySig : Type) where
  params : EphemeralVoteAPI.Parameters
  send : Option ViewValue
  vproof : Option (ViewProof × ViewValue × Option ValueCertificate)
  start : Time
  votes : Dafny.Map NodeID (Runtime.Message × Signature)
  voters : Dafny.Map Runtime.Message (List (NodeID × Signature))
  cert : Option (Certificate × ViewValue)
  sdig : Option Runtime.Message := none
  deriving Repr, Inhabited

instance {LazySig : Type} : DecidableEq (Node LazySig) := fun a b =>
  decidable_of_iff
    (a.params = b.params ∧ a.send = b.send ∧ a.vproof = b.vproof ∧
      a.start = b.start ∧
      a.votes = b.votes ∧ a.voters = b.voters ∧ a.cert = b.cert ∧
      a.sdig = b.sdig)
    (by cases a; cases b; simp)

def init {LazySig : Type} (params : EphemeralVoteAPI.Parameters) :
    Node LazySig :=
  { params := params,
    send := none,
    vproof := none,
    start := 0,
    votes := Dafny.Map.empty,
    voters := Dafny.Map.empty,
    cert := none,
    sdig := none }

def empty {LazySig : Type} (params : EphemeralVoteAPI.Parameters)
    (node : Node LazySig) : Bool :=
  node == init params

inductive Message where
  | rawVote (val : ViewValue)
  | vote (src : NodeID) (data : Runtime.Message) (proof : Option ViewProof)
  | retry (src : NodeID)
  | rawDigest (d : Runtime.Message)
  deriving DecidableEq, Repr, Inhabited

def encodeMessage (msg : Message) : Codec.BytesT :=
  let p0 : Codec.BytesT := [0].toByteArray
  let p1 : Codec.BytesT := [1].toByteArray
  let p2 : Codec.BytesT := [2].toByteArray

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
  | .rawDigest d => [3].toByteArray ++ d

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
          some (.rawVote (some (data.drop 2)))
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
      some (.rawDigest (data.drop 1))
    else
      let (src, _unused) := StreamCodec.decodeNat (data.drop 1)
      some (.retry src)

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
      else
        some (.rawVote (some (data.drop 2)))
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
      some (.rawDigest (data.drop 1))
    else
      some (.retry (StreamCodec.decodeNatAt data 1).1)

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
        · simp only [hp3, ↓reduceIte]
          rw [StreamCodec.decodeNatAt_spec data 1]

def decodeMessageAt (data : Codec.BytesT) (i : Nat) : Option Message :=
  if h : i < data.size then
    let p := data[i]
    if p = 0 then
      if h2 : i + 1 < data.size then
        if data[i + 1] = 0 then
          some (.rawVote none)
        else
          some (.rawVote (some (data.drop (i + 2))))
      else
        none
    else if p = 1 then
      if i + 1 < data.size then
        let r1 := StreamCodec.decodeNatAt data (i + 1)
        let r2 := StreamCodec.decodeNatAt data r1.2
        let k := r2.2 + r2.1
        if hk : k < data.size then
          if data[k] = 0 then
            some (.vote r1.1 (data.extract r2.2 k) none)
          else
            some (.vote r1.1 (data.extract r2.2 k) (some (data.drop (k + 1))))
        else
          none
      else
        none
    else if p = 3 then
      some (.rawDigest (data.drop (i + 1)))
    else
      some (.retry (StreamCodec.decodeNatAt data (i + 1)).1)
  else
    none

theorem decodeMessageAt_spec (data : Codec.BytesT) (i : Nat) :
    decodeMessageAt data i = decodeMessage (data.drop i) := by
  unfold decodeMessage decodeMessageAt
  have h10 : ((1 : UInt8) = 0) = False := by decide
  by_cases h0 : i < data.size
  · have h0' : ¬ data.size - i < 1 := by omega
    simp only [h0, h0', ↓reduceDIte, ByteArray.size_drop,
      ByteArray.getElem_drop, Nat.add_zero, ByteArray.drop_drop]
    by_cases hp0 : data[i] = 0
    · simp only [hp0, ↓reduceIte]
      by_cases h2 : i + 1 < data.size
      · have h2' : ¬ data.size - i < 2 := by omega
        simp only [h2, h2', ↓reduceDIte]
      · have h2' : data.size - i < 2 := by omega
        simp only [h2, h2', ↓reduceDIte]
    · by_cases hp1 : data[i] = 1
      · simp only [hp1, h10, ↓reduceIte]
        by_cases h2 : i + 1 < data.size
        · have h2' : ¬ data.size - i < 2 := by omega
          simp only [h2, h2', ↓reduceIte,
            StreamCodec.decodeNatAt_spec data (i + 1)]
          simp only [StreamCodec.decodeNatAt_spec data
            (StreamCodec.decodeNatAt data (i + 1)).2]
          simp only [ByteArray.size_drop, ByteArray.take_drop,
            ByteArray.drop_drop]
          by_cases hk : (StreamCodec.decodeNatAt data
              (StreamCodec.decodeNatAt data (i + 1)).2).2 +
            (StreamCodec.decodeNatAt data
              (StreamCodec.decodeNatAt data (i + 1)).2).1 < data.size
          · have h3 : ¬ (data.size - (StreamCodec.decodeNatAt data
                (StreamCodec.decodeNatAt data (i + 1)).2).2 <
              (StreamCodec.decodeNatAt data
                (StreamCodec.decodeNatAt data (i + 1)).2).1 + 1) := by omega
            simp only [h3, ↓reduceDIte, hk, ByteArray.getElem_drop,
              Nat.add_assoc]
          · have h3 : data.size - (StreamCodec.decodeNatAt data
                (StreamCodec.decodeNatAt data (i + 1)).2).2 <
              (StreamCodec.decodeNatAt data
                (StreamCodec.decodeNatAt data (i + 1)).2).1 + 1 := by omega
            simp [h3, hk]
        · have h2' : data.size - i < 2 := by omega
          simp only [h2, h2', ↓reduceIte]
      · by_cases hp3 : data[i] = 3
        · simp [hp3]
        · simp only [hp0, hp1, hp3, ↓reduceIte,
            StreamCodec.decodeNatAt_spec data (i + 1)]
  · have h0' : data.size - i < 1 := by omega
    simp [h0, h0']

def encodeMessageTo (buf : Codec.BytesT) (msg : Message) : Codec.BytesT :=
  match msg with
  | .rawVote val =>
    match val with
    | some v => (buf.push 0).push 1 ++ v
    | none => (buf.push 0).push 0
  | .vote src data proof =>
    let b := StreamCodec.pushNat (StreamCodec.pushNat (buf.push 1) src)
      data.size ++ data
    match proof with
    | some v => b.push 1 ++ v
    | none => b.push 0
  | .retry src => StreamCodec.pushNat (buf.push 2) src
  | .rawDigest d => buf.push 3 ++ d

theorem encodeMessageTo_spec (buf : Codec.BytesT) (msg : Message) :
    encodeMessageTo buf msg = buf ++ encodeMessage msg := by
  cases msg with
  | rawVote val =>
    cases val <;> exact ByteArray.ext_toList (by simp [encodeMessageTo,
      encodeMessage])
  | vote src data proof =>
    cases proof <;> exact ByteArray.ext_toList (by simp [encodeMessageTo,
      encodeMessage, StreamCodec.pushNat_eq])
  | retry src =>
    exact ByteArray.ext_toList (by simp [encodeMessageTo, encodeMessage,
      StreamCodec.pushNat_eq])
  | rawDigest d =>
    exact ByteArray.ext_toList (by simp [encodeMessageTo, encodeMessage])

def messageCodec : Codec.Bytes Message :=
  { enc := encodeMessage, dec := decodeMessage }

def voteDataOf (codec : Codec.Bytes Message) (dig : Runtime.Message) :
    Runtime.Message :=
  codec.enc (.rawDigest dig)

def voteData (hash : Runtime.Hasher) (codec : Codec.Bytes Message)
    (val : ViewValue) : Runtime.Message :=
  voteDataOf codec (valDigest hash val)

def hintDigest (hash : Runtime.Hasher) (hint : EphemeralVoteAPI.DigestHintQ)
    (val : ViewValue) : Runtime.Message :=
  match hint () with
  | some (v, d) =>
    if withPtrEq v val (fun () => decide (v = val)) (fun h => by simp [h]) then d
    else valDigest hash val
  | none => valDigest hash val

theorem hintDigest_eq {hash : Runtime.Hasher}
    {hint : EphemeralVoteAPI.DigestHintQ}
    (h : EphemeralVoteAPI.DigestHintOk hash hint) (val : ViewValue) :
    hintDigest hash hint val = valDigest hash val := by
  unfold hintDigest
  split
  · rename_i v d hv
    simp only [withPtrEq, decide_eq_true_eq]
    split
    · rename_i he; subst he; exact h _ _ hv
    · rfl
  · rfl

theorem hintDigest_eq' {hash : Runtime.Hasher}
    {hint : EphemeralVoteAPI.DigestHintQ}
    (h : EphemeralVoteAPI.DigestHintOk hash hint) :
    hintDigest hash hint = valDigest hash :=
  funext (hintDigest_eq h)

def digestKey (hash : Runtime.Hasher) (codec : Codec.Bytes Message)
    (raw : Runtime.Message) : Runtime.Message :=
  match codec.dec raw with
  | some (.rawVote val) =>
    if codec.enc (.rawVote val) == raw then valDigest hash val
    else ByteArray.empty.push 2 ++ hash raw
  | _ => ByteArray.empty.push 2 ++ hash raw

def digestOf (hash : Runtime.Hasher) (codec : Codec.Bytes Message)
    (raw : Runtime.Message) : Runtime.Message :=
  codec.enc (.rawDigest (digestKey hash codec raw))

theorem pushApp_inj {b b' : UInt8} {x y : ByteArray}
    (h : ByteArray.empty.push b ++ x = ByteArray.empty.push b' ++ y) :
    b = b' ∧ x = y := by
  have := congrArg (fun a => a.data.toList) h
  simp [ByteArray.data_append, ByteArray.data_push, ByteArray.data_empty] at this
  exact ⟨this.1, ByteArray.ext this.2⟩

theorem push_eq_pushApp {b b' : UInt8} {y : ByteArray}
    (h : ByteArray.empty.push b = ByteArray.empty.push b' ++ y) : b = b' := by
  have := congrArg (fun a => a.data.toList) h
  simp [ByteArray.data_append, ByteArray.data_push, ByteArray.data_empty] at this
  exact this.1

theorem valDigest_inj {hash : Runtime.Hasher} (h : Function.Injective hash)
    {a b : ViewValue} (he : valDigest hash a = valDigest hash b) : a = b := by
  cases a <;> cases b <;> simp only [valDigest] at he
  · rfl
  · exact absurd (push_eq_pushApp he) (by decide)
  · exact absurd (push_eq_pushApp he.symm) (by decide)
  · rw [h (pushApp_inj he).2]

theorem digestKey_inj {hash : Runtime.Hasher} (h : Function.Injective hash)
    {codec : Codec.Bytes Message} {a b : Runtime.Message}
    (he : digestKey hash codec a = digestKey hash codec b) : a = b := by
  have hv : ∀ (v : ViewValue) (r : Runtime.Message),
      valDigest hash v ≠ ByteArray.empty.push 2 ++ hash r := by
    intro v r e
    cases v <;> simp only [valDigest] at e
    · exact absurd (push_eq_pushApp e) (by decide)
    · exact absurd (pushApp_inj e).1 (by decide)
  have hr : ∀ r r' : Runtime.Message, ByteArray.empty.push 2 ++ hash r =
      ByteArray.empty.push 2 ++ hash r' → r = r' :=
    fun r r' e => h (pushApp_inj e).2
  unfold digestKey at he
  split at he <;> split at he <;> (try split at he) <;> (try split at he)
  all_goals first
    | exact hr _ _ he
    | exact absurd he (hv _ _)
    | exact absurd he.symm (hv _ _)
    | (obtain rfl := valDigest_inj h he
       simp only [beq_iff_eq] at *
       subst_vars; rfl)

theorem voteData_eq_digestOf {hash : Runtime.Hasher}
    {codec : Codec.Bytes Message}
    (h : ∀ m, codec.dec (codec.enc m) = some m) (val : ViewValue) :
    voteData hash codec val = digestOf hash codec (codec.enc (.rawVote val)) := by
  simp [voteData, voteDataOf, digestOf, digestKey, h]

def asyncVerifyCertificateSigs (codec : Codec.Bytes Message)
    (verify : Verifier) (hash : Runtime.Hasher) (cert : Certificate) :
    List Future :=
  let data := digestOf hash codec cert.votedata
  Dafny.Seq.gen cert.voters.length (fun i : Fin cert.voters.length =>
    verify cert.voters[i].1 data cert.voters[i].2)

theorem asyncVerifyCertificateSigs_spec (codec : Codec.Bytes Message)
    (verify : Verifier) (hash : Runtime.Hasher) (cert : Certificate) :
    cert.voters.length =
      (asyncVerifyCertificateSigs codec verify hash cert).length := by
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
    (hash : Runtime.Hasher) (size : NodeID) (cert : Certificate) :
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
      let futures := asyncVerifyCertificateSigs codec verify hash cert
      if RuntimeLibrary.futureAllTrue futures () then
        RuntimeLibrary.futureSome val
      else
        RuntimeLibrary.futureNone
    | _ => RuntimeLibrary.futureNone

def preimageSpec {LazySig : Type} (hash : Runtime.Hasher)
    (codec : Codec.Bytes Message) (node : Node LazySig)
    (data : Runtime.Message) : Option ViewValue :=
  match node.send with
  | some v => if voteData hash codec v == data then some v else viaProof
  | none => viaProof
where
  viaProof : Option ViewValue :=
    match node.vproof with
    | some (_, v, _) => if voteData hash codec v == data then some v else none
    | none => none

def DigOk {LazySig : Type} (hash : Runtime.Hasher)
    (codec : Codec.Bytes Message) (node : Node LazySig) : Prop :=
  node.sdig = node.send.map (voteData hash codec)

def preimage {LazySig : Type} (hash : Runtime.Hasher)
    (codec : Codec.Bytes Message) (node : Node LazySig)
    (data : Runtime.Message) : Option ViewValue :=
  match node.send, node.sdig with
  | some v, some d => if d == data then some v else preimageSpec.viaProof hash codec node data
  | _, _ => preimageSpec.viaProof hash codec node data

theorem preimage_eq_spec {LazySig : Type} {hash : Runtime.Hasher}
    {codec : Codec.Bytes Message} {node : Node LazySig}
    (h : DigOk hash codec node) (data : Runtime.Message) :
    preimage hash codec node data = preimageSpec hash codec node data := by
  unfold DigOk at h
  unfold preimage preimageSpec
  cases hs : node.send <;> rw [hs] at h <;> simp [h]

theorem preimage_congr {LazySig : Type} {hash : Runtime.Hasher}
    {codec : Codec.Bytes Message} {n1 n2 : Node LazySig}
    (h1 : DigOk hash codec n1) (h2 : DigOk hash codec n2)
    (hs : n1.send = n2.send) (hv : n1.vproof = n2.vproof)
    (data : Runtime.Message) :
    preimage hash codec n1 data = preimage hash codec n2 data := by
  rw [preimage_eq_spec h1, preimage_eq_spec h2]
  simp only [preimageSpec, preimageSpec.viaProof, hs, hv]

@[inline]
def earlyKeep {LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node LazySig) (src : NodeID) (data : Runtime.Message)
    (sig : Signature) (verify : Verifier) : Bool :=
  (match codec.dec data with | some (.rawDigest _) => true | _ => false) &&
    !Quorum.supermajority node.params.size
      ((if hd : data ∈ node.voters then node.voters.get data hd else []) ++
        [(src, sig)]).length &&
    verify src data sig ()

@[macro_inline]
def handleActive {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node LazySig)
    (rt : NodeRuntime.Input Env EphemeralVoteAPI.Context LazySig) :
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
        let rmsgdata := voteDataOf codec (hintDigest rt.sys.hash rt.ctx.dhint val)
        let sig := rt.sys.sign rmsgdata
        let msg := Message.vote node.params.id rmsgdata none
        let msgdata := codec.enc msg
        let env :=
          RuntimeLibrary.transmitAll rt.sys.transmit rt.env msgdata [sig]
          node.params.size
        ({ node with vproof := vproof, send := some val, sdig := some rmsgdata },
          env)

    | .noop => (node, rt.env)

  | .timeout _ => (node, rt.env)

  | .message emsg esigs =>
    let omsg := codec.dec emsg
    match omsg with
    | none => (node, rt.env)
    | some msg =>
      match msg with
      | .vote src data proof =>
        if src ∈ node.votes then
          (node, rt.env)
        else if src ≥ node.params.size
              then
          (node, rt.env)
        else if esigs.length ≠ 1 then
          (node, rt.env)

        else if node.vproof.isNone && proof.isNone then
          if rt.ctx.hold () && earlyKeep codec node src data esigs[0]!
              rt.sys.verify then
            ({ node with
                votes := node.votes.insert src (data, esigs[0]!),
                voters := node.voters.insert data
                  ((if hd : data ∈ node.voters then node.voters.get data hd
                    else []) ++ [(src, esigs[0]!)]) }, rt.env)
          else
            (node, rt.sys.transmit rt.env src
              (codec.enc (.retry node.params.id)) [])
        else if node.cert.isSome then
          (node, rt.env)
        else
          let oval := codec.dec data
          match oval with
          | some (.rawDigest _) =>
            let sig := esigs[0]!
            let ok := rt.sys.verify src data sig

            let ores : RuntimeLibrary.FutureOption (ViewValue × Option
                    ValueCertificate) :=
              if node.vproof.isSome then RuntimeLibrary.futureNone
              else rt.ctx.unseal_ proof.get!
            let ok0 : Future := if node.vproof.isSome then RuntimeLibrary.futureTrue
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

              if newq && node.vproof.isNone then
                ({ node with vproof := vproof }, rt.sys.transmit rt.env src
                    (codec.enc (.retry node.params.id)) [])
              else if newq && (preimage rt.sys.hash codec node data).isSome then
                let val := (preimage rt.sys.hash codec node data).get!
                let cert0 : Certificate :=
                    { votedata := codec.enc (.rawVote val), voters := vlist' }
                ({ node with vproof := vproof, votes := votes, voters := voters,
                              cert := some (cert0, val) },
                  rt.env)
              else
                ({ node with vproof := vproof, votes := votes, voters :=
                              voters }, rt.env)
            else
              (node, rt.env)
          | _ => (node, rt.env)

      | .retry src =>
        if node.vproof.isSome && node.send.isSome then
          let rmsgdata := voteData rt.sys.hash codec node.send.get!
          let sig := rt.sys.sign rmsgdata
          let vmsg :=
              Message.vote node.params.id rmsgdata (some node.vproof.get!.1)
          let vmsgdata := codec.enc vmsg
          let env := rt.sys.transmit rt.env src vmsgdata [sig]
          (node, env)
        else
          (node, rt.env)

      | .rawVote _ => (node, rt.env)
      | .rawDigest _ => (node, rt.env)

@[inline]
def handleActiveImpl {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node LazySig)
    (rt : NodeRuntime.Input Env EphemeralVoteAPI.Context LazySig) :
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
        let vproof := if node.vproof.isSome then node.vproof
          else
            let ores := rt.ctx.unseal_ proof ()
            if ores.isSome then some (proof, ores.get!.1, ores.get!.2)
            else node.vproof
        let rmsgdata := voteDataOf codec (hintDigest rt.sys.hash rt.ctx.dhint val)
        let sig := rt.sys.sign rmsgdata
        let msg := Message.vote node.params.id rmsgdata none
        let msgdata := codec.enc msg
        let env :=
          RuntimeLibrary.transmitAll rt.sys.transmit rt.env msgdata [sig]
          node.params.size
        ({ node with vproof := vproof, send := some val, sdig := some rmsgdata },
          env)
    | .noop => (node, rt.env)
  | _ => handleActive codec node rt

@[csimp] theorem handleActive_eq_impl :
    @handleActive = @handleActiveImpl := by
  funext Env LazySig codec node rt
  rcases rt with ⟨sys, env, ctx, evt⟩
  cases evt with
  | interrupt =>
    simp only [handleActive, handleActiveImpl]
  | _ => rfl

@[macro_inline]
def handleHelper {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node LazySig)
    (rt : NodeRuntime.Input Env EphemeralVoteAPI.Context LazySig) :
    Node LazySig × Env :=
  if rt.ctx.retire () then
    (init node.params, rt.env)
  else
    handleActive codec node rt

def HintStep {Env LazySig : Type}
    (rt : NodeRuntime.Input Env EphemeralVoteAPI.Context LazySig) : Prop :=
  ∀ v pf, rt.evt = .interrupt → rt.ctx.interrupt () = .send v pf →
    EphemeralVoteAPI.DigestHintOk rt.sys.hash rt.ctx.dhint

theorem init_digOk {LazySig : Type} (hash : Runtime.Hasher)
    (codec : Codec.Bytes Message) (params : EphemeralVoteAPI.Parameters) :
    DigOk hash codec (init (LazySig := LazySig) params) := rfl

theorem handleActive_send_sdig {Env LazySig : Type}
    (codec : Codec.Bytes Message) (node : Node LazySig)
    (rt : NodeRuntime.Input Env EphemeralVoteAPI.Context LazySig)
    (hh : HintStep rt) :
    ((handleActive codec node rt).1.send = node.send ∧
      (handleActive codec node rt).1.sdig = node.sdig) ∨
    ∃ val, (handleActive codec node rt).1.send = some val ∧
      (handleActive codec node rt).1.sdig =
        some (voteData rt.sys.hash codec val) := by
  rcases rt with ⟨sys, env, ctx, evt⟩
  rcases evt with _ | _ | ⟨emsg, esigs⟩
  · rcases hc : ctx.interrupt () with ⟨proof, val, ocert⟩ | ⟨val, proof⟩ | _
    · left
      simp only [handleActive, hc]
      split <;> exact ⟨rfl, rfl⟩
    · simp only [handleActive, hc]
      split
      · exact Or.inl ⟨rfl, rfl⟩
      · refine Or.inr ⟨val, rfl, ?_⟩
        simp only [hintDigest_eq (hh val proof rfl hc), voteData]
    · left; simp only [handleActive, hc, and_self]
  · exact Or.inl ⟨rfl, rfl⟩
  · left
    rcases hm : codec.dec emsg with _ | (_ | ⟨src, data, proof⟩ | src | _)
    · simp only [handleActive, hm, and_self]
    · simp only [handleActive, hm, and_self]
    · rcases hd : codec.dec data with _ | (val | _ | _ | _) <;>
        simp only [handleActive, hm, hd, apply_ite Prod.fst,
          apply_ite Node.send, apply_ite Node.sdig, ite_self, and_self]
    · simp only [handleActive, hm, apply_ite Prod.fst, ite_self, and_self]
    · simp only [handleActive, hm, and_self]

theorem handleActive_digOk {Env LazySig : Type}
    (codec : Codec.Bytes Message) (node : Node LazySig)
    (rt : NodeRuntime.Input Env EphemeralVoteAPI.Context LazySig)
    (hh : HintStep rt) (h : DigOk rt.sys.hash codec node) :
    DigOk rt.sys.hash codec (handleActive codec node rt).1 := by
  unfold DigOk at h ⊢
  rcases handleActive_send_sdig codec node rt hh with ⟨h1, h2⟩ | ⟨val, h1, h2⟩
  · rw [h1, h2, h]
  · rw [h1, h2]; rfl

theorem handleHelper_digOk {Env LazySig : Type}
    (codec : Codec.Bytes Message) (node : Node LazySig)
    (rt : NodeRuntime.Input Env EphemeralVoteAPI.Context LazySig)
    (hh : ¬ rt.ctx.retire () = true → HintStep rt)
    (h : DigOk rt.sys.hash codec node) :
    DigOk rt.sys.hash codec (handleHelper codec node rt).1 := by
  unfold handleHelper
  split
  · exact init_digOk _ _ _
  · rename_i hr
    exact handleActive_digOk codec node rt (hh (by simpa using hr)) h

def processNewVoteHelper {LazySig : Type}
    (checkViewProof : EphemeralVoteAPI.CheckViewProofQ)
    (codec : Codec.Bytes Message) (node : Node LazySig)
    (verify : Verifier) (hash : Runtime.Hasher) (evt : Event) : Option (ViewValue × List
      (NodeID × Signature) × Bool × Option ViewProof × ViewProof) :=
  match evt with
  | .message emsg esigs =>
    let omsg := codec.dec emsg
    match omsg with
    | none => none
    | some msg =>
      match msg with
      | .vote src data proof =>
        if src ∈ node.votes then
          none
        else if src ≥ node.params.size
              then
          none
        else if esigs.length ≠ 1 then
          none
        else if node.vproof.isNone && proof.isNone then
          none
        else if node.cert.isSome then
          none
        else
          let oval := codec.dec data
          match oval with
          | some (.rawDigest _) =>
            let ok0 : Future := if node.vproof.isSome then RuntimeLibrary.futureTrue
              else checkViewProof proof.get!
            let pre := preimage hash codec node data
            let ovalval := pre.getD none

            let sig := esigs[0]!
            let ok := verify src data sig

            let vlist :=
                if hd : data ∈ node.voters then node.voters.get data hd else []
            let vlist' := vlist ++ [(src, sig)]
            let newq := Quorum.supermajority node.params.size vlist'.length &&
                node.cert.isNone && node.vproof.isSome && pre.isSome

            let mproof :=
                if node.vproof.isSome then node.vproof.get!.1 else proof.get!

            if ok () && ok0
                () then some (ovalval, vlist', newq, proof, mproof) else none
          | _ => none
      | _ => none
  | _ => none

def processNewVote {LazySig : Type}
    (codec : Codec.Bytes Message) (node : Node LazySig)
    (verify : Verifier) (hash : Runtime.Hasher) (evt : Event)
    (checkViewProof : EphemeralVoteAPI.CheckViewProofQ) : Option
        (ViewValue × List (NodeID × Signature) × Bool ×
        Option ViewProof × ViewProof) :=
  processNewVoteHelper checkViewProof codec node verify hash evt

def checkSendableMessage {LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node LazySig) (input : NodeRuntime.QueryInput LazySig) :
    EphemeralVoteAPI.CheckViewProofQ → Option (ViewValue ×
      ViewProof × ValueCertificate) :=
  let process := processNewVote codec node input.sys.verify input.sys.hash
    input.evt
  fun (checkViewProof : EphemeralVoteAPI.CheckViewProofQ) =>
    let res := process checkViewProof
    if res.isSome && res.get!.2.2.1 then
      let vlist' := res.get!.2.1
      let cert0 : ValueCertificate :=
        { view := node.params.view, votedata := codec.enc (.rawVote res.get!.1),
          voters := vlist' }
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

def checkSendableMessageImpl {LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node LazySig) (input : NodeRuntime.QueryInput LazySig) :
    EphemeralVoteAPI.CheckViewProofQ → Option (ViewValue ×
      ViewProof × ValueCertificate) :=
  fun (checkViewProof : EphemeralVoteAPI.CheckViewProofQ) =>
    if voteMakesQuorum codec node input.evt then
      checkSendableMessage codec node input checkViewProof
    else
      none

@[csimp] theorem checkSendableMessage_eq_impl :
    @checkSendableMessage = @checkSendableMessageImpl := by
  funext LazySig codec node input checkViewProof
  simp only [checkSendableMessageImpl]
  split
  · rfl
  · rename_i h
    simp only [checkSendableMessage, processNewVote, processNewVoteHelper]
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
        if src ∈ node.votes then
          none
        else if src ≥ node.params.size
              then
          none
        else if esigs.length ≠ 1 then
          none
        else if proof.isNone then
          none
        else if node.cert.isSome then
          none
        else
          let oval := codec.dec data
          match oval with
          | some (.rawDigest _) =>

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
    (node : Node LazySig) : EphemeralVoteAPI.GetCertificateQ :=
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
    verifyCertificate codec input.sys.verify input.sys.hash node.params.size
      scert

def checkCertificate {LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node LazySig) (input : NodeRuntime.QueryInput LazySig) :
      EphemeralVoteAPI.CheckCertificateQ :=
  fun (cert : ValueCertificate) => checkCertificateHelper codec node input cert

def getViewProof {LazySig : Type} (node : Node LazySig) :
    RuntimeLibrary.FutureOption ViewProof :=
  fun () =>
    match node.vproof with
    | some v => some v.1
    | none => none

def hasCertificate {LazySig : Type} (node : Node LazySig) : Future :=
  fun () => node.cert.isSome

def sendDigestOf {LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node LazySig) : EphemeralVoteAPI.DigestHintQ := fun () =>
  match node.send, node.sdig with
  | some v, some s =>
    match codec.dec s with
    | some (.rawDigest d) => some (v, d)
    | _ => none
  | _, _ => none

theorem sendDigestOf_ok {LazySig : Type} {hash : Runtime.Hasher}
    {codec : Codec.Bytes Message} {node : Node LazySig}
    (hc : ∀ m, codec.dec (codec.enc m) = some m)
    (h : DigOk hash codec node) :
    EphemeralVoteAPI.DigestHintOk hash (sendDigestOf codec node) := by
  intro v d hs
  unfold DigOk at h
  unfold sendDigestOf at hs
  cases h1 : node.send with
  | none => simp [h1] at hs
  | some w =>
    rw [h1] at h hs
    simp only [Option.map_some] at h
    simp only [h, voteData, voteDataOf, hc, Option.some.injEq,
      Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    rfl

@[inline]
def interfaceHelper {LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node LazySig) (input : NodeRuntime.QueryInput LazySig) :
    EphemeralVoteAPI.Query :=
  { getCertificate := EphemeralVoteImplementation.getCertificate codec node,
    checkCertificate :=
      EphemeralVoteImplementation.checkCertificate codec node input,
    getViewProof := EphemeralVoteImplementation.getViewProof node,
    nowEnterView := checkEnterView codec node input,
    nowSendableMessage := checkSendableMessage codec node input,
    hasCertificate := EphemeralVoteImplementation.hasCertificate node,
    sendDigest := sendDigestOf codec node }

@[inline]
def interface {LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node LazySig) (input : ProgramQuery.Input LazySig) :
    EphemeralVoteAPI.Query :=
  interfaceHelper codec node (input.atNodes node.params.dir)

def handle {Env LazySig : Type} (codec : Codec.Bytes Message) :
    Runtime.Handler (Node LazySig) Env EphemeralVoteAPI.Context LazySig :=
  fun (node : Node LazySig)
    (rt : Runtime.Input Env EphemeralVoteAPI.Context LazySig) =>
    handleHelper codec node (rt.atNodes node.params.dir)

abbrev ProgramT (Env LazySig : Type) :=
  ProgramCodec.ProgramT EphemeralVoteAPI.Parameters (Node LazySig) Env Message
    EphemeralVoteAPI.Context LazySig

def program {Env LazySig : Type} : ProgramT Env LazySig :=
  { init := EphemeralVoteImplementation.init, empty :=
      EphemeralVoteImplementation.empty, handle :=
      EphemeralVoteImplementation.handle }

abbrev ProgramX (Env LazySig : Type) :=
  ProgramBuilder.Leaf EphemeralVoteAPI.Parameters (Node LazySig) Env Message
    EphemeralVoteAPI.Context LazySig EphemeralVoteAPI.Query

def pp0 : EphemeralVoteAPI.Parameters := { dir := default, id := 0, view := 0 }

@[inline]
def leaf {Env LazySig : Type} : ProgramX Env LazySig :=
  { pp0 := EphemeralVoteImplementation.pp0, init :=
      EphemeralVoteImplementation.init, empty :=
      EphemeralVoteImplementation.empty, handle :=
      EphemeralVoteImplementation.handle, iface := interface,
    codec := messageCodec }

instance instIds : ProofBuilder.Params.Ids EphemeralVoteAPI.Parameters :=
  ⟨EphemeralVoteAPI.Parameters.dir, EphemeralVoteAPI.Parameters.id⟩

theorem implParamsOk_of_ui {dir : Runtime.Directory}
    {params : List (Option EphemeralVoteAPI.Parameters)}
    (h : ProofBuilder.Params.UI dir params) : implParamsOkAt dir params :=
  h

end EphemeralVoteImplementation
