import Lib4.EpochVote.Guards
import Lib4.EpochVote.Spec
import Framework.Link.Spec
import Lib4.Pbft3.EpochVoteImplementation
import Framework.Std.Lemmas
import Framework.Link.ParamsProof
import Framework.Link.AbstractProof
import Framework.Linkaux.OkFrom
import Framework.Pbftaux.Spec.LibraryFacts

open Runtime (NodeID Time Event Signature Signer Future)
open NodeRuntime (Verifier)
open ProtocolDefinitions (ViewProof)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace EpochVoteRemoveNetwork

macro "tomega" : tactic =>
    `(tactic| ((try unfold Time NodeID at *) <;> omega))

abbrev CState := EnumeratedNetwork.State EpochVoteImplementation.Node

abbrev CTransition (Nonce : Type) :=
    EnumeratedNetwork.Transition EpochVoteAPI.Context Nonce

structure Private where
  nodes : List (Option EpochVoteImplementation.Node)
  signed : Finset EnumeratedNetwork.Envelope

noncomputable def verifier {Nonce : Type} (crypto : Cryptosystem Nonce)
    (priv : Private) : Verifier :=
  EnumeratedNetwork.nodeVerify crypto (EnumeratedNetwork.honestNodes priv.nodes) priv.signed

def payloadOf (codec : Codec.Bytes EpochVoteAPI.Message)
    (raw : Runtime.Message) : Runtime.Message :=
  match codec.dec raw with
  | some (.rawVote pay) => pay
  | _ => ByteArray.empty

noncomputable def voteAt {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EpochVoteAPI.Message) (priv : Private)
    (msg : Runtime.Message) (sigs : List Signature) :
    Option (NodeID × Runtime.Message) :=
  match codec.dec msg with
  | some (.vote src raw) =>
    match codec.dec raw with
    | some (.rawVote pay) =>
      if src ≥ priv.nodes.length ∨ sigs.length ≠ 1 then
        none
      else if verifier crypto priv src raw sigs[0]! () = true then
        some (src, pay)
      else
        none
    | _ => none
  | _ => none

def recordsOf (codec : Codec.Bytes EpochVoteAPI.Message)
    (voters : List (NodeID × EpochVoteImplementation.Record)) :
    List (NodeID × Runtime.Message) :=
  Dafny.Seq.gen voters.length (fun i : Fin voters.length =>
    (voters[i].1, payloadOf codec voters[i].2.raw))

def recordsAt (codec : Codec.Bytes EpochVoteAPI.Message)
    (pf : ViewProof) : Option (List (NodeID × Runtime.Message)) :=
  match EpochVoteImplementation.decodeCertificate codec pf with
  | none => none
  | some c => some (recordsOf codec c.voters)

noncomputable def vote {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EpochVoteAPI.Message) (priv : Private)
    (msg : Runtime.Message) (sigs : List Signature) :
    Option (NodeID × Runtime.Message) :=
  voteAt crypto codec priv msg sigs

def records {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EpochVoteAPI.Message) (priv : Private)
    (pf : ViewProof) : Option (List (NodeID × Runtime.Message)) :=
  recordsAt codec pf

def CheckAt {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EpochVoteAPI.Message) (priv : Private)
    (cp : EpochVoteAPI.CheckPayloadQ) (pf : ViewProof) : Prop :=
  let oc := EpochVoteImplementation.decodeCertificate codec pf
  oc.isSome = true ∧
    EpochVoteImplementation.verifyCertificate cp codec (verifier crypto priv)
      priv.nodes.length oc.get! () = true

noncomputable def certificateAt {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EpochVoteAPI.Message) (priv : Private)
    (cp : EpochVoteAPI.CheckPayloadQ) (id : NodeID)
    (msg : Runtime.Message) (sigs : List Signature) : Option ViewProof :=
  if ¬ (id < priv.nodes.length ∧ priv.nodes[id]!.isSome = true) then
    none
  else
    let node := priv.nodes[id]!.get!
    match codec.dec msg with
    | some (.vote src raw) =>
      match codec.dec raw with
      | some (.rawVote pay) =>
        if src ∉ node.votes ∧ src < priv.nodes.length ∧ sigs.length = 1 ∧
            verifier crypto priv src raw sigs[0]! () = true ∧ cp pay () = true ∧
            Quorum.supermajority priv.nodes.length (node.voters.length + 1) =
              true ∧
            node.cert.isNone = true then
          some (EpochVoteImplementation.encodeCertificate
            { voters := node.voters ++
                [(src, { raw := raw, sig := sigs[0]! })] })
        else
          none
      | _ => none
    | _ => none

noncomputable def privateCall {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EpochVoteAPI.Message) :
    AbstractEpochVote.PrivateCall Private :=
  { vote := EpochVoteRemoveNetwork.vote crypto codec,
    records := EpochVoteRemoveNetwork.records crypto codec,
    Check := fun (priv : Private) (cp : EpochVoteAPI.CheckPayloadQ)
        (pf : ViewProof) => CheckAt crypto codec priv cp pf,
    certificate := fun (priv : Private) (cp : EpochVoteAPI.CheckPayloadQ)
        (id : NodeID)
        (msg : Runtime.Message) (sigs : List Signature) =>
      certificateAt crypto codec priv cp id msg sigs }

def interpretParams (nodes : List (Option EpochVoteImplementation.Node)) :
    AbstractEpochVote.Parameters :=
  let id := SeqUtil.find (EnumeratedNetwork.honestNodes nodes)
  if id < nodes.length ∧ nodes[id]!.isSome = true then
    { duration0 := nodes[id]!.get!.params.duration0, view :=
        nodes[id]!.get!.params.view }
  else
    { duration0 := 0, view := 0 }

noncomputable def castOf (nodes : List (Option EpochVoteImplementation.Node)) :
    Dafny.Map NodeID Runtime.Message :=
  Dafny.Map.ofFinset ((Finset.range nodes.length).filter (fun id =>
      nodes[id]!.isSome = true ∧ nodes[id]!.get!.voted.isSome = true))
    (fun id => nodes[id]!.get!.voted.get!)

noncomputable def interpretExtra
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (params : List (Option EpochVoteAPI.Parameters)) (st : CState) :
    AbstractEpochVote.ExtraState Private :=
  { params := interpretParams st.nodes,
    priv := Private.mk st.nodes st.sched.signed }

def interpretVotes (codec : Codec.Bytes EpochVoteAPI.Message)
    (votes : Dafny.Map NodeID EpochVoteImplementation.Record) :
    Dafny.Map NodeID Runtime.Message :=
  votes.mapValues (fun _ r => payloadOf codec r.raw)

def interpretNodeHelper (codec : Codec.Bytes EpochVoteAPI.Message)
    (node : EpochVoteImplementation.Node) : AbstractEpochVote.Node :=
  { voted := node.voted,
    time := node.time,
    votes := interpretVotes codec node.votes }

def interpretNode (codec : Codec.Bytes EpochVoteAPI.Message)
    (params : List (Option EpochVoteAPI.Parameters)) (st : CState)
    (id : NodeID) (node : EpochVoteImplementation.Node) :
    AbstractEpochVote.Node :=
  interpretNodeHelper codec node

def stepTime (st : CState) (dest : Nat) : Time :=
  if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0

noncomputable def nextSt {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes EpochVoteAPI.Message) (st : CState)
    (tr : CTransition Nonce) : CState :=
  EnumeratedNetwork.nextState crypto addr ((EpochVoteImplementation.program (Env := Buffer)
      (LazySig := LazySignature)).handle codec) st tr

noncomputable def interpretTransition {Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (params : List (Option EpochVoteAPI.Parameters)) (st : CState)
    (tr : CTransition Nonce) : AbstractEpochVote.ExtraTransition Private :=
  let st' := nextSt crypto addr codec st tr
  { priv := Private.mk st'.nodes st'.sched.signed,
    stime := match tr with
      | .local_ dest _ _ => stepTime st dest
      | .global _ => 0 }

def voteRaw (codec : Codec.Bytes EpochVoteAPI.Message)
    (pay : Runtime.Message) : Runtime.Message :=
  codec.enc (.rawVote (pay := pay))

def voteMsg (codec : Codec.Bytes EpochVoteAPI.Message)
    (src : NodeID) (pay : Runtime.Message) : Runtime.Message :=
  codec.enc (.vote (src := src) (raw := voteRaw codec pay))

def voteEvent (codec : Codec.Bytes EpochVoteAPI.Message)
    (pay : Runtime.Message) (src : NodeID) (dest : NodeID) (created : Nat) :
      EnumeratedNetwork.MessageEvent :=
  { created := created, dest := dest, src := src, msg := voteMsg codec src pay,
    sigs := [voteRaw codec pay] }

def voteCreated (codec : Codec.Bytes EpochVoteAPI.Message)
    (pay : Runtime.Message) (src : NodeID) (dest : NodeID)
    (pendingm : Finset EnumeratedNetwork.MessageEvent) : Finset Nat :=
  (pendingm.filter (fun e => e = voteEvent codec pay src dest e.created)).image
    (fun e => e.created)

def timerMeasure (st : CState) (src : NodeID)
    (snode : EpochVoteImplementation.Node)
    (base : Nat) : (Nat × Nat) × EnumeratedNetwork.Task :=
  let send := snode.params.duration0 + snode.sent
  if st.sched.time < send + 1 then
    ((base + 2, send + 1 - st.sched.time), .tickF)
  else if src ∈ st.sched.donet ∧ st.sched.donet.get! src ≥ st.sched.time then
    ((base + 1, 2), .tickF)
  else
    let bit := if src ∈ st.sched.donet then 0 else 1
    let left := if snode.time < bit + send then bit + send - snode.time else 0
    ((base + 1, left + 1), .timeoutF src)

def AllVotedC (nodes : List (Option EpochVoteImplementation.Node)) : Prop :=
  ∀ id : Nat, id < nodes.length ∧ nodes[id]!.isSome = true →
    nodes[id]!.get!.voted.isSome = true

def NoCertC (nodes : List (Option EpochVoteImplementation.Node)) : Prop :=
  ∀ id : Nat, id < nodes.length ∧ nodes[id]!.isSome = true →
    nodes[id]!.get!.cert.isNone = true

def CertActive (st : CState) : Prop :=
  st.sched.stable = true ∧
  AllVotedC st.nodes ∧
  NoCertC st.nodes

def target (nodes : List (Option EpochVoteImplementation.Node)) : Nat :=
  SeqUtil.find (EnumeratedNetwork.honestNodes nodes)

def missing (nodes : List (Option EpochVoteImplementation.Node)) (d : Nat) :
    Finset Nat :=
  (Finset.range nodes.length).filter (fun s =>
    nodes[s]!.isSome = true ∧ s ∉ nodes[d]!.get!.votes)

noncomputable def certifyMeasure
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (st : CState) : (Nat × Nat) × EnumeratedNetwork.Task :=
  let d := target st.nodes
  if ¬ (CertActive st ∧ d < st.nodes.length ∧ st.nodes[d]!.isSome = true) then
    ((0, 0), .stabilizeF)
  else
    let miss := missing st.nodes d
    let s := Set_.min_ miss
    if miss.card = 0 ∨ ¬ (s < st.nodes.length ∧ st.nodes[s]!.isSome = true) then
      ((0, 0), .stabilizeF)
    else
      let sn := st.nodes[s]!.get!
      let pay :=
          if sn.voted.isSome = true then sn.voted.get! else ByteArray.empty
      let created := voteCreated codec pay s d st.sched.pendingm
      if created.card > 0 then
        ((3 * miss.card, 0),
            .messageF (voteEvent codec pay s d (Set_.min_ created)))
      else
        timerMeasure st s sn (3 * miss.card)

noncomputable def measure_ {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (params : List (Option EpochVoteAPI.Parameters))
    (task : AbstractEpochVote.Task) (st : CState) :
    (Nat × Nat) × EnumeratedNetwork.Task :=
  certifyMeasure codec st

def RecordOk {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EpochVoteAPI.Message) (priv : Private)
    (src : NodeID) (rec_ : EpochVoteImplementation.Record) : Prop :=
  src < priv.nodes.length ∧
  (match codec.dec rec_.raw with | some (.rawVote _) => True | _ => False) ∧
  verifier crypto priv src rec_.raw rec_.sig () = true

def RecordsInvar {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EpochVoteAPI.Message) (priv : Private)
    (node : EpochVoteImplementation.Node) : Prop :=
  EpochVoteImplementation.voterIDs node.voters = node.votes.keys ∧
  node.voters.length = node.votes.size ∧
  (∀ i : Nat, i < node.voters.length →
    node.voters[i]!.1 ∈ node.votes ∧ node.votes.get! node.voters[i]!.1 =
      node.voters[i]!.2) ∧
  (∀ i : Nat, i < node.voters.length →
    RecordOk crypto codec priv node.voters[i]!.1 node.voters[i]!.2)

def NodeInvar {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes EpochVoteAPI.Message) (st : CState)
    (node : EpochVoteImplementation.Node) (id : Nat) : Prop :=
  let params := interpretParams st.nodes
  node.params.size = st.nodes.length ∧
  node.params.id = id ∧
  node.params.duration0 = params.duration0 ∧
  node.params.view = params.view ∧
  RecordsInvar crypto codec (Private.mk st.nodes st.sched.signed) node ∧
  (node.cert.isSome = true ↔ Quorum.supermajority st.nodes.length
      node.voters.length = true) ∧
  (node.voted.isSome = true → node.time = stepTime st id) ∧
  (node.voted.isNone = true → node.time = 0 ∧ node.sent = 0) ∧
  node.params.dir.dir = (crypto.directory addr)

def NodesInvar {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes EpochVoteAPI.Message) (st : CState) :
      Prop :=
  ∀ id : Nat, id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
    NodeInvar crypto addr codec st st.nodes[id]!.get! id

def SignedInvar (codec : Codec.Bytes EpochVoteAPI.Message)
    (st : CState) : Prop :=
  ∀ env, env ∈ st.sched.signed ∧ env.src < st.nodes.length ∧
      st.nodes[env.src]!.isSome = true →
    st.nodes[env.src]!.get!.voted.isSome = true ∧
    env.msg = voteRaw codec st.nodes[env.src]!.get!.voted.get!

def NetInvar (st : CState) : Prop :=
  (∀ id, id ∈ st.sched.donet → st.sched.donet.get! id ≤ st.sched.time) ∧
  (∀ e, e ∈ st.sched.pendingm → e.created ≤ st.sched.time) ∧
  (∀ e (i : Nat), e ∈ st.sched.pendingm ∧ i < e.sigs.length →
    EnumeratedNetwork.Envelope.mk e.src e.sigs[i]! ∈ st.sched.signed)

def HonestInvar (st : CState) : Prop :=
  Quorum.supermajority st.nodes.length
    (Partition.count (EnumeratedNetwork.honestNodes st.nodes)) = true

def InvarHelper {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (params : List (Option EpochVoteAPI.Parameters)) (st : CState) : Prop :=
  NodesInvar crypto addr codec st ∧
  SignedInvar codec st ∧
  NetInvar st ∧
  HonestInvar st

def Invar {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (params : List (Option EpochVoteAPI.Parameters)) (st : CState) : Prop :=
  InvarHelper crypto addr codec params st

abbrev Route (Nonce : Type) := ProofBuilder.Route
  EpochVoteAPI.Parameters EpochVoteImplementation.Node
    (AbstractEpochVote.ExtraState Private)
  (AbstractEpochVote.ExtraTransition Private) AbstractEpochVote.Node
  EpochVoteAPI.Message EpochVoteAPI.Context Nonce
    AbstractEpochVote.Task (Nat × Nat)

noncomputable def refinement {Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members) : Route Nonce :=
  { pfx0 := (0, 0),
    Less := Orders.NatNat,
    refst := interpretExtra,
    refn := interpretNode,
    reftr := fun _ => interpretTransition crypto addr,
    measure := measure_,
    Invar := Invar crypto addr }

theorem append_shape5 (a b c d e : Codec.BytesT) :
    a ++ b ++ c ++ d ++ e = a ++ (b ++ (c ++ (d ++ e))) := by
  simp only [ByteArray.append_assoc]

theorem messageCodec_invertible (msg : EpochVoteAPI.Message) :
    EpochVoteImplementation.decodeMessage
      (EpochVoteImplementation.encodeMessage msg) = some msg := by
  cases msg with
  | rawVote pay =>
    simp [EpochVoteImplementation.encodeMessage,
        EpochVoteImplementation.decodeMessage]
  | vote src raw =>
    simp [EpochVoteImplementation.encodeMessage,
        EpochVoteImplementation.decodeMessage]

theorem codec_invertible :
    Codec.Invertible EpochVoteImplementation.messageCodec := by
  intro x
  simp [Codec.invertibleFor, EpochVoteImplementation.messageCodec,
      messageCodec_invertible]

theorem decodes (codec : Codec.Bytes EpochVoteAPI.Message)
    (msg : EpochVoteAPI.Message) (h : Codec.Invertible codec) :
    codec.dec (codec.enc msg) = some msg := by
  simpa [Codec.invertibleFor] using h msg

def CertificateRecordsWellFormed
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (voters : List (NodeID × EpochVoteImplementation.Record)) : Prop :=
  ∀ i : Nat, i < voters.length →
    match codec.dec
      voters[i]!.2.raw with | some (.rawVote _) => True | _ => False

theorem append_shape7 (a b c d e f g h : Codec.BytesT) :
    (a ++ b ++ c ++ d ++ e ++ f ++ g) ++ h =
      a ++ (b ++ (c ++ (d ++ (e ++ (f ++ (g ++ h)))))) := by
  simp only [ByteArray.append_assoc]

theorem encodeVoterRecords_nil :
    EpochVoteImplementation.encodeVoterRecords [] = [0].toByteArray := by
  rw [EpochVoteImplementation.encodeVoterRecords]; simp

theorem encodeVoterRecords_cons (v : NodeID × EpochVoteImplementation.Record)
    (vs : List (NodeID × EpochVoteImplementation.Record)) :
    EpochVoteImplementation.encodeVoterRecords (v :: vs) =
        [1].toByteArray ++ (StreamCodec.encodeNat v.1
        ++ (StreamCodec.encodeNat v.2.raw.size ++ (v.2.raw
        ++ (StreamCodec.encodeNat v.2.sig.size ++
          (v.2.sig ++ EpochVoteImplementation.encodeVoterRecords vs))))) := by
  rw [EpochVoteImplementation.encodeVoterRecords]; simp

theorem voter_records_lossless
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (voters : List (NodeID × EpochVoteImplementation.Record))
    (suffix : Codec.BytesT) (h : CertificateRecordsWellFormed codec voters) :
    EpochVoteImplementation.decodeVoterRecords codec
        (EpochVoteImplementation.encodeVoterRecords voters ++ suffix) =
      some (voters, suffix) := by
  induction voters with
  | nil =>
    rw [encodeVoterRecords_nil, EpochVoteImplementation.decodeVoterRecords]
    simp
  | cons v vs ih =>
    have hv := h 0 (by simp only [List.length_cons, Nat.zero_lt_succ])
    have hvs : CertificateRecordsWellFormed codec vs := by
      intro i hi
      have := h (i + 1)
          (by simp only [List.length_cons, Nat.add_lt_add_iff_right]; omega)
      simpa only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ]
          using this
    obtain ⟨src, raw, sig⟩ := v
    simp only [List.getElem!_cons_zero] at hv
    rw [encodeVoterRecords_cons, EpochVoteImplementation.decodeVoterRecords]
    simp +arith [ih hvs]
    split <;> simp_all

theorem certificate_encoding_invertible
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (cert : EpochVoteImplementation.Certificate)
    (h : CertificateRecordsWellFormed codec cert.voters) :
    EpochVoteImplementation.decodeCertificate codec
        (EpochVoteImplementation.encodeCertificate cert) = some cert := by
  have := voter_records_lossless codec cert.voters ByteArray.empty h
  simp only [ByteArray.append_empty] at this
  simp [EpochVoteImplementation.encodeCertificate,
      EpochVoteImplementation.decodeCertificate, this]

def NetSys (sys : NodeRuntime.Procedures Buffer LazySignature) : Prop :=
  (∀ m, sys.sign m = m) ∧
  (∀ (env : Buffer) (d : NodeID) (m : Runtime.Message)
      (sigs : List LazySignature),
    sys.transmit env d m sigs = env ∪ sys.transmit ∅ d m sigs)

theorem procedures_netSys {Nonce : Type} (crypto : Cryptosystem Nonce)
    (honest : List Bool) (signed : Finset EnumeratedNetwork.Envelope)
    (time : Time) (dir : Runtime.Directory.Indexed) (verify : Verifier) :
    NetSys ((EnumeratedNetwork.procedures crypto honest signed time).atNodes dir) ∧
      NetSys { (EnumeratedNetwork.procedures crypto honest signed time).atNodes dir with
                verify := verify } :=
  ⟨⟨fun _ => rfl, EnumeratedNetwork.transmitter_union dir⟩,
    ⟨fun _ => rfl, EnumeratedNetwork.transmitter_union dir⟩⟩

theorem nodeProcedures_netSys {Nonce : Type} (crypto : Cryptosystem Nonce)
    (d : Runtime.Directory.Indexed)
    (honest : List Bool) (signed : Finset EnumeratedNetwork.Envelope) (time : Time) :
    NetSys (EnumeratedNetwork.nodeProcedures crypto d honest signed time) := by
  refine ⟨fun _ => rfl, fun env d m sigs => ?_⟩
  simp only [EnumeratedNetwork.nodeProcedures, EnumeratedNetwork.nodeTransmit]
  split <;> simp [EnumeratedNetwork.transmit]

theorem transmitAll_spec
    (transmit : NodeRuntime.Transmitter Buffer LazySignature)
    (buf : Buffer) (msg : Runtime.Message)
    (sigs : List LazySignature) (num : NodeID)
    (h : ∀ (env : Buffer) (d : NodeID) (m : Runtime.Message)
      (s : List LazySignature), transmit env d m s = env ∪ transmit ∅ d m s) :
    RuntimeLibrary.transmitAll transmit buf msg sigs num =
      buf ∪ RuntimeLibrary.transmitAll transmit ∅ msg sigs num := by
  induction num generalizing buf with
  | zero => unfold RuntimeLibrary.transmitAll; simp
  | succ k ih =>
    unfold RuntimeLibrary.transmitAll
    simp only [Nat.add_one_ne_zero, ↓reduceDIte, Nat.succ_sub_one]
    rw [ih, ih (transmit ∅ k msg sigs), h, Finset.union_assoc]

def outTxs (codec : Codec.Bytes EpochVoteAPI.Message)
    (dir : Runtime.Directory.Indexed) (id : NodeID)
    (size : Nat) (pay : Runtime.Message) : Finset EnumeratedNetwork.Transmission :=
  Dafny.Set.ofFn size (fun d =>
    ({ dest := dir.address! d, msg := voteMsg codec id pay,
       sigs := [voteRaw codec pay] } : EnumeratedNetwork.Transmission))

def outOf (codec : Codec.Bytes EpochVoteAPI.Message)
    (node : EpochVoteImplementation.Node) (out : Option Runtime.Message) :
    Finset EnumeratedNetwork.Transmission :=
  match out with
  | some pay => outTxs codec node.params.dir node.params.id node.params.size pay
  | none => ∅

def sentTxs (transmit : NodeRuntime.Transmitter Buffer LazySignature)
    (codec : Codec.Bytes EpochVoteAPI.Message) (id : NodeID)
    (size : Nat) (pay : Runtime.Message) : Finset EnumeratedNetwork.Transmission :=
  RuntimeLibrary.transmitAll transmit ∅ (voteMsg codec id pay)
    [voteRaw codec pay] size

def sentOf (transmit : NodeRuntime.Transmitter Buffer LazySignature)
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (node : EpochVoteImplementation.Node) (out : Option Runtime.Message) :
    Finset EnumeratedNetwork.Transmission :=
  match out with
  | some pay => sentTxs transmit codec node.params.id node.params.size pay
  | none => ∅

theorem sentOf_node
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (node : EpochVoteImplementation.Node) (out : Option Runtime.Message) :
    sentOf (EnumeratedNetwork.nodeTransmit node.params.dir) codec node out =
      outOf codec node out := by
  rcases out with _ | pay
  · rfl
  · simp only [sentOf, sentTxs, outOf, outTxs]
    rw [LibraryFacts.transmitAll_node _ _ _ _ _ le_rfl, Finset.empty_union]

theorem broadcast_spec (codec : Codec.Bytes EpochVoteAPI.Message)
    (sys : NodeRuntime.Procedures Buffer LazySignature)
    (env : Buffer) (id : NodeID) (size : NodeID)
    (pay : Runtime.Message) (h : NetSys sys) :
    let raw := codec.enc (.rawVote (pay := pay))
    let sig := sys.sign raw
    let vmsg := codec.enc (.vote (src := id) (raw := raw))
    RuntimeLibrary.transmitAll sys.transmit env vmsg [sig] size =
      env ∪ sentTxs sys.transmit codec id size pay := by
  intro raw sig vmsg
  rw [transmitAll_spec _ _ _ _ _ h.2]
  simp only [sig, h.1]
  rfl

theorem castVote_spec (codec : Codec.Bytes EpochVoteAPI.Message)
    (node : EpochVoteImplementation.Node)
    (rt : NodeRuntime.Input Buffer EpochVoteAPI.Context LazySignature)
    (pay : Runtime.Message) (time : Time) (h : NetSys rt.sys) :
    EpochVoteImplementation.castVote codec node rt pay time =
      ({ node with voted := some pay, time := time, sent := time },
        rt.env ∪ sentTxs rt.sys.transmit codec node.params.id node.params.size
          pay) := by
  have :=
      broadcast_spec codec rt.sys rt.env node.params.id node.params.size pay h
  simp only at this
  simp only [EpochVoteImplementation.castVote, this]

theorem retransmit_spec (codec : Codec.Bytes EpochVoteAPI.Message)
    (node : EpochVoteImplementation.Node)
    (rt : NodeRuntime.Input Buffer EpochVoteAPI.Context LazySignature)
    (time : Time) (h1 : NetSys rt.sys) (h2 : node.voted.isSome = true) :
    EpochVoteImplementation.retransmit codec node rt time =
      ({ node with time := time, sent := time },
        rt.env ∪ sentTxs rt.sys.transmit codec node.params.id node.params.size
          node.voted.get!) := by
  clear h2
  have := broadcast_spec codec rt.sys rt.env node.params.id node.params.size
      node.voted.get! h1
  simp only at this
  simp only [EpochVoteImplementation.retransmit, this]

def Counts (codec : Codec.Bytes EpochVoteAPI.Message)
    (node : EpochVoteImplementation.Node)
    (rt : NodeRuntime.Input Buffer EpochVoteAPI.Context LazySignature) : Prop :=
  match rt.evt with
  | .message emsg esigs =>
    match codec.dec emsg with
    | some (.vote src raw) =>
      src ∉ node.votes ∧
      src < node.params.size ∧
      esigs.length = 1 ∧
      match codec.dec raw with
      | some (.rawVote pay) =>
        rt.sys.verify src raw esigs[0]! () = true ∧
        rt.ctx.checkPayload pay () = true
      | _ => False
    | _ => False
  | _ => False

def countNode (codec : Codec.Bytes EpochVoteAPI.Message)
    (node : EpochVoteImplementation.Node)
    (rt : NodeRuntime.Input Buffer EpochVoteAPI.Context
        LazySignature) : EpochVoteImplementation.Node :=
  match rt.evt with
  | .message emsg esigs =>
    match codec.dec emsg with
    | some (.vote src raw) =>
      let rec_ : EpochVoteImplementation.Record :=
          { raw := raw, sig := esigs[0]! }
      let voters := node.voters ++ [(src, rec_)]
      let votes := node.votes.insert src rec_
      let newq := Quorum.supermajority node.params.size voters.length &&
          node.cert.isNone
      let cert := if newq then some { voters := voters } else node.cert
      { node with votes := votes, voters := voters, cert := cert }
    | _ => node
  | _ => node

noncomputable def stepOf (codec : Codec.Bytes EpochVoteAPI.Message)
    (node : EpochVoteImplementation.Node)
    (rt : NodeRuntime.Input Buffer EpochVoteAPI.Context LazySignature) :
    EpochVoteImplementation.Node × Option Runtime.Message :=
  match rt.evt with
  | .interrupt =>
    let ctrl := rt.ctx.interrupt ()
    match ctrl with
    | .wake pay =>
      if node.voted.isNone = true then
        let time :=
            if rt.sys.clock () > node.time then rt.sys.clock () else node.time
        ({ node with voted := some pay, time := time, sent := time }, some pay)
      else
        (node, none)
    | .noop => (node, none)
  | .timeout etime =>
    if node.voted.isSome = true then
      let time := if etime > node.time then etime else node.time
      if node.sent + node.params.duration0 < time then
        ({ node with time := time, sent := time }, some node.voted.get!)
      else
        ({ node with time := time }, none)
    else
      (node, none)
  | .message _ _ =>
    if Counts codec node rt then
      let node1 := countNode codec node rt
      if Quorum.superminority node.params.size node1.voters.length = true ∧
          node.voted.isNone = true then
        let time :=
            if rt.sys.clock () > node.time then rt.sys.clock () else node.time
        ({ node1 with voted := some (rt.ctx.payload ()), time := time,
                       sent := time },
          some (rt.ctx.payload ()))
      else
        (node1, none)
    else
      (node, none)

theorem handle_is_step (codec : Codec.Bytes EpochVoteAPI.Message)
    (node : EpochVoteImplementation.Node)
    (rt : NodeRuntime.Input Buffer EpochVoteAPI.Context
        LazySignature) (h : NetSys rt.sys) :
    let s := stepOf codec node rt
    EpochVoteImplementation.handleHelper codec node rt =
      (s.1, rt.env ∪ sentOf rt.sys.transmit codec node s.2) := by
  intro s
  simp only [s, stepOf, EpochVoteImplementation.handleHelper]
  rcases hev : rt.evt with _ | etime | ⟨emsg, esigs⟩
  · rcases hc : rt.ctx.interrupt () with pay | _
    · simp only
      split_ifs <;> simp [castVote_spec codec _ rt _ _ h, sentOf]
    · simp [sentOf]
  · simp only
    by_cases hv : node.voted.isSome = true
    · simp only [hv, ite_true]
      split_ifs <;> simp [retransmit_spec codec node rt _ h hv, sentOf]
    · simp [hv, sentOf]
  · simp only
    by_cases hc : Counts codec node rt
    · rw [ite_eq_left hc]
      have hc' := hc
      simp only [Counts, hev] at hc'
      rcases hd :
          codec.dec emsg with _ | ⟨_ | ⟨src, raw⟩⟩ <;> simp only [hd] at hc'
      rcases hr : codec.dec
          raw with _ | ⟨pay | ⟨_, _⟩⟩ <;> simp only [hr, and_false] at hc'
      obtain ⟨h1, h2, h3, h4, h5⟩ := hc'
      simp only [countNode, hev, hd, hr, h1, h3, h4, h5]
      have h2' : ¬ src ≥ node.params.size := Nat.not_le.mpr h2
      simp only [h2', ne_eq, not_true_eq_false, or_false, Bool.and_true,
        Bool.and_eq_true, ↓reduceIte, castVote_spec codec _ rt _ _ h]
      generalize
          (if rt.sys.clock () > node.time then rt.sys.clock () else node.time) =
          time
      split <;> simp only [sentOf, Finset.union_empty]
    · rw [ite_eq_right hc]
      simp only [Counts, hev] at hc
      rcases hd : codec.dec emsg with _ | ⟨_ | ⟨src, raw⟩⟩ <;> try simp [sentOf]
      simp only [hd] at hc
      intro h1 h2 h3
      rcases hr : codec.dec raw with _ | ⟨pay | _⟩ <;> simp_all

theorem verify_filter {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EpochVoteAPI.Message) (honest : List Bool)
    (signed : Finset EnumeratedNetwork.Envelope) (a : NodeID) (b : Runtime.Message)
    (c : Signature) (h : (codec.dec b).isSome = true) :
    EnumeratedNetwork.verify crypto honest signed a b c () =
      EnumeratedNetwork.verify crypto honest (ProofBuilder.signedFilter codec signed) a b
        c () := by
  have hm : EnumeratedNetwork.Envelope.mk a b ∈ signed ↔
      EnumeratedNetwork.Envelope.mk a b ∈ ProofBuilder.signedFilter codec signed := by
    simp only [ProofBuilder.signedFilter, Finset.mem_image, Finset.mem_filter]
    constructor
    · intro hx; exact ⟨_, ⟨hx, h⟩, rfl⟩
    · rintro ⟨⟨s, m⟩, ⟨hx, _⟩, he⟩
      simp only [EnumeratedNetwork.Envelope.mk.injEq] at he
      rw [he.1, he.2] at hx; exact hx
  simp only [EnumeratedNetwork.verify, hm]

theorem counts_verify_eq (codec : Codec.Bytes EpochVoteAPI.Message)
    (node : EpochVoteImplementation.Node)
    (rt : NodeRuntime.Input Buffer EpochVoteAPI.Context
        LazySignature) (v : Verifier)
    (h : ∀ a b c, (codec.dec b).isSome = true → rt.sys.verify a b c
        () = v a b c ()) : Counts codec node rt ↔
      Counts codec node { rt with sys := { rt.sys with verify := v } } := by
  simp only [Counts]
  rcases rt.evt with _ | _ | ⟨emsg, esigs⟩
  · simp
  · simp
  · simp only
    rcases hd : codec.dec emsg with _ | ⟨_ | ⟨src, raw⟩⟩
    · simp
    · simp
    · simp only
      rcases hr : codec.dec raw with _ | ⟨pay | _⟩
      · simp
      · simp only [h src raw _ (by simp [hr])]
      · simp

theorem step_verify_eq (codec : Codec.Bytes EpochVoteAPI.Message)
    (node : EpochVoteImplementation.Node)
    (rt : NodeRuntime.Input Buffer EpochVoteAPI.Context
        LazySignature) (v : Verifier)
    (h : ∀ a b c, (codec.dec b).isSome = true → rt.sys.verify a b c
        () = v a b c ()) : stepOf codec node rt =
      stepOf codec node { rt with sys := { rt.sys with verify := v } } := by
  have hC := counts_verify_eq codec node rt v h
  obtain ⟨sys, env, ctx0, evt⟩ := rt
  unfold stepOf
  cases evt
  · rfl
  · rfl
  · simp only at hC ⊢
    simp only [← hC]
    rfl

theorem step_ctx_eq (codec : Codec.Bytes EpochVoteAPI.Message)
    (node : EpochVoteImplementation.Node)
    (rt : NodeRuntime.Input Buffer EpochVoteAPI.Context
        LazySignature) (ctx : EpochVoteAPI.Context) (h : rt.ctx = ctx) :
    stepOf codec node rt = stepOf codec node { rt with ctx := ctx } := by
  obtain ⟨sys, env, ctx0, evt⟩ := rt
  simp only at h
  subst h
  rfl

theorem out_encoded {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (dir : Runtime.Directory.Indexed) (node : EpochVoteImplementation.Node)
    (out : Option Runtime.Message) :
    ProofBuilder.TransmissionEncodingValidBuffer codec
      (sentOf (dir.transmitter EnumeratedNetwork.transmit) codec node
        out) := by
  intro tx htx
  rcases out with _ | pay
  · simp [sentOf] at htx
  · simp only [sentOf, sentTxs] at htx
    obtain ⟨hm, hs⟩ := LibraryFacts.transmitAll_transmitter_mem _ _ _ _
      _ htx
    obtain ⟨d, m, sigs⟩ := tx
    simp only at hm hs
    subst hm hs
    refine ⟨⟨_, rfl⟩, ?_⟩
    intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    have : i = 0 := by omega
    subst this
    exact ⟨_, rfl⟩

theorem verifyCertificate_eq (checkPayload : EpochVoteAPI.CheckPayloadQ)
    (checkPayload' : EpochVoteAPI.CheckPayloadQ)
    (codec : Codec.Bytes EpochVoteAPI.Message) (v : Verifier)
    (v' : Verifier) (size : NodeID) (cert : EpochVoteImplementation.Certificate)
    (h1 : ∀ a b c, (codec.dec b).isSome = true → v a b c () = v' a b c ())
    (h2 : AbstractEpochVote.CheckPayloadEquivalent checkPayload checkPayload') :
    EpochVoteImplementation.verifyCertificate checkPayload codec
      v size cert () =
      EpochVoteImplementation.verifyCertificate checkPayload' codec v'
        size cert () := by
  unfold EpochVoteImplementation.verifyCertificate
  split
  · rfl
  · simp only [EpochVoteImplementation.allHold, Dafny.Seq.length_gen,
        Dafny.Seq.getElem_gen]
    congr 1
    apply propext
    apply forall_congr'; intro i; apply forall_congr'; intro hi
    obtain ⟨src, rec_⟩ := cert.voters[i]
    simp only
    split
    · rfl
    · rcases hr : codec.dec rec_.raw with _ | ⟨pay | _⟩
      · rfl
      · simp only [h1 src rec_.raw rec_.sig (by simp [hr]), h2 pay]
      · rfl

theorem query_filter_eq {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EpochVoteAPI.Message) (honest : List Bool)
    (signed : Finset EnumeratedNetwork.Envelope) (node : EpochVoteImplementation.Node)
    (sign : Signer LazySignature) (evt : Event) :
    let csys : ProgramQuery.Cryptography LazySignature :=
      { sign := sign, verify := EnumeratedNetwork.verifyKey crypto honest signed, hash := crypto.hash }
    let csysv : ProgramQuery.Cryptography LazySignature :=
      { sign := sign,
        verify := EnumeratedNetwork.verifyKey crypto honest
          (ProofBuilder.signedFilter codec signed), hash := crypto.hash }
    AbstractEpochVote.QueryEquivalence
      (EpochVoteImplementation.interface codec node { sys := csys, evt := evt })
      (EpochVoteImplementation.interface codec node
          { sys := csysv, evt := evt }) := by
  intro csys csysv
  have hv : ∀ a b c, (codec.dec b).isSome = true →
      node.params.dir.verifier (EnumeratedNetwork.verifyKey crypto honest signed) a b c
          () =
        node.params.dir.verifier (EnumeratedNetwork.verifyKey crypto honest
          (ProofBuilder.signedFilter codec signed)) a b c () :=
    fun a b c hb => EnumeratedNetwork.atNodes_verify_congr crypto honest _ _ _ a b c
      (fun src => verify_filter crypto codec honest signed src b c hb)
  refine ⟨rfl, rfl, ?_, ?_, fun _ => rfl, ?_⟩
  · intro cp cp' hcp
    simp only [EpochVoteImplementation.interface,
      ProgramQuery.Input.atNodes, ProgramQuery.Cryptography.atNodes,
      EpochVoteImplementation.interfaceHelper,
      EpochVoteImplementation.nowCertificate,
        EpochVoteImplementation.nowCertificateHelper]
    rcases evt with _ | _ | ⟨emsg, esigs⟩
    · rfl
    · rfl
    · simp only
      rcases hd : codec.dec emsg with _ | ⟨_ | ⟨src, raw⟩⟩
      · rfl
      · rfl
      · simp only
        rcases hr : codec.dec raw with _ | ⟨pay | _⟩
        · rfl
        · simp only [csys, csysv, hv src raw _ (by simp [hr]), hcp pay]
        · rfl
  · intro cp cp' pf hcp
    simp only [EpochVoteImplementation.interface,
      ProgramQuery.Input.atNodes, ProgramQuery.Cryptography.atNodes,
      EpochVoteImplementation.interfaceHelper,
      EpochVoteImplementation.checkReceivedMessage,
      EpochVoteImplementation.checkReceivedMessageHelper]
    rcases EpochVoteImplementation.decodeCertificate codec pf with _ | cert
    · rfl
    · exact verifyCertificate_eq cp cp' codec _ _ _ _ hv hcp
  · intro cp cp' hcp
    simp only [EpochVoteImplementation.interface,
      ProgramQuery.Input.atNodes, ProgramQuery.Cryptography.atNodes,
      EpochVoteImplementation.interfaceHelper,
      EpochVoteImplementation.nowVote, EpochVoteImplementation.nowVoteHelper]
    rcases evt with _ | _ | ⟨emsg, esigs⟩
    · rfl
    · rfl
    · simp only
      rcases hd : codec.dec emsg with _ | ⟨_ | ⟨src, raw⟩⟩
      · rfl
      · rfl
      · simp only
        rcases hr : codec.dec raw with _ | ⟨pay | _⟩
        · rfl
        · simp only [csys, csysv, hv src raw _ (by simp [hr]), hcp pay]
        · rfl

theorem handle_valid_at {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (node : EpochVoteImplementation.Node)
    (inputb : Runtime.Input Buffer EpochVoteAPI.Context
        LazySignature) (ctx : EpochVoteAPI.Context) (honest : List Bool)
    (signed : Finset EnumeratedNetwork.Envelope) (time : Time) :
    ProofBuilder.ProgramHandleValidAt EpochVoteImplementation.program
      EpochVoteImplementation.interface crypto codec Eq
      AbstractEpochVote.QueryEquivalence node inputb ctx honest
        signed time := by
  set dir := node.params.dir with hdir
  have hns := procedures_netSys crypto honest signed time dir
    (dir.verifier (EnumeratedNetwork.verifyKey crypto honest
      (ProofBuilder.signedFilter codec signed)))
  have hv : ∀ a b c, (codec.dec b).isSome = true →
      dir.verifier (EnumeratedNetwork.verifyKey crypto honest signed) a b c () =
        dir.verifier (EnumeratedNetwork.verifyKey crypto honest
          (ProofBuilder.signedFilter codec signed)) a b c () :=
    fun a b c hb => EnumeratedNetwork.atNodes_verify_congr crypto honest _ _ _ a b c
      (fun src => verify_filter crypto codec honest signed src b c hb)
  simp only [ProofBuilder.ProgramHandleValidAt, ProgramCodec.program,
    EpochVoteImplementation.program, EpochVoteImplementation.handle,
    Runtime.Input.atNodes, ← hdir]
  set sys := (EnumeratedNetwork.procedures crypto honest signed time).atNodes dir
    with hsys
  set input : NodeRuntime.Input Buffer EpochVoteAPI.Context LazySignature :=
    { sys := sys, env := inputb.env, ctx := inputb.ctx, evt := inputb.evt }
    with hinput
  have e1 := handle_is_step codec node input hns.1
  have e0 := handle_is_step codec node { input with env := ∅ } hns.1
  set vf := dir.verifier (EnumeratedNetwork.verifyKey crypto honest
      (ProofBuilder.signedFilter codec signed)) with hvf
  have ev :=
      handle_is_step codec node { input with sys := { sys with verify := vf } }
      hns.2
  have s0 : stepOf codec node { input with env := ∅ } =
      stepOf codec node input := rfl
  have sv := step_verify_eq codec node input vf hv
  simp only at e1 e0 ev
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e1, e0, s0]; simp [input]
  · rw [e0, s0]; simp only [Finset.empty_union]
    exact out_encoded crypto codec dir node _
  · rw [e1]
    refine Eq.trans ?_ ev.symm
    rw [← sv]
  · intro hc
    have ec := handle_is_step codec node { input with ctx := ctx } hns.1
    have sc := step_ctx_eq codec node input ctx hc
    simp only at ec
    rw [e1, ec, ← sc]
  · exact query_filter_eq crypto codec honest signed node _ _

theorem programHandleValid {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EpochVoteAPI.Message) :
    ProofBuilder.ProgramHandleValid EpochVoteImplementation.program
      EpochVoteImplementation.interface crypto codec Eq
      AbstractEpochVote.QueryEquivalence := by
  intro node inputb ctx honest signed time
  exact handle_valid_at crypto codec node inputb ctx honest signed time

noncomputable def stepInput {Nonce : Type} (crypto : Cryptosystem Nonce)
    (st : CState) (tr : CTransition Nonce) :
    NodeRuntime.Input Buffer EpochVoteAPI.Context LazySignature :=
  match tr with
  | .local_ dest ctx _ =>
    Runtime.Input.atNodes st.nodes[dest]!.get!.params.dir
      { sys := EnumeratedNetwork.procedures crypto (EnumeratedNetwork.honestNodes st.nodes)
          st.sched.signed (stepTime st dest),
        env := ∅,
        ctx := ctx,
        evt := EnumeratedNetwork.transitionEvent crypto tr }
  | .global _ =>
    { sys := EnumeratedNetwork.nodeProcedures crypto default
        (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed 0,
      env := ∅,
      ctx := ProofBuilder.Sig.ctx0 (AbstractEpochVote.sig Unit Unit Unit),
      evt := EnumeratedNetwork.transitionEvent crypto tr }

noncomputable def stepHandle {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EpochVoteAPI.Message) (st : CState)
    (tr : CTransition Nonce) : EpochVoteImplementation.Node × Buffer :=
  match tr with
  | .local_ dest _ _ =>
    EpochVoteImplementation.handleHelper codec st.nodes[dest]!.get!
        (stepInput crypto st tr)
  | .global _ => default

noncomputable def stepS {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EpochVoteAPI.Message) (st : CState)
    (tr : CTransition Nonce) :
    EpochVoteImplementation.Node × Option Runtime.Message :=
  match tr with
  | .local_ dest _ _ => stepOf codec st.nodes[dest]!.get!
      (stepInput crypto st tr)
  | .global _ => (default, none)

theorem stepInput_local {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (st : CState) (dest : Nat) (ctx : EpochVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hdir : st.nodes[dest]!.get!.params.dir.dir = (crypto.directory addr))
    (hsz : st.nodes[dest]!.get!.params.size = st.nodes.length) :
    stepInput crypto st (.local_ dest ctx l) =
      { sys := EnumeratedNetwork.nodeProcedures crypto st.nodes[dest]!.get!.params.dir
          (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed (stepTime st dest),
        env := ∅, ctx := ctx,
        evt := EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l) } := by
  simp only [stepInput, Runtime.Input.atNodes]
  rw [EnumeratedNetwork.procedures_atNodes crypto _ _ _ _ hdir.symm
    (by simp only [EnumeratedNetwork.honestNodes, List.length_map]; exact hsz)]

theorem stepInput_local_of {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (st : CState) (dest : Nat) (ctx : EpochVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : NodeInvar crypto addr codec st st.nodes[dest]!.get! dest) :
    stepInput crypto st (.local_ dest ctx l) =
      { sys := EnumeratedNetwork.nodeProcedures crypto st.nodes[dest]!.get!.params.dir
          (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed (stepTime st dest),
        env := ∅, ctx := ctx,
        evt := EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l) } :=
  stepInput_local crypto (addr := addr) st dest ctx l h.2.2.2.2.2.2.2.2 h.1

theorem stepHandle_is_step {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EpochVoteAPI.Message) (st : CState)
    (tr : CTransition Nonce)
    (h : match tr with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (hN : NodesInvar crypto addr codec st) :
    match tr with
    | .local_ dest _ _ =>
      let s := stepS crypto codec st tr
      stepHandle crypto codec st tr =
          (s.1, outOf codec st.nodes[dest]!.get! s.2)
    | .global _ => True := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · trivial
  · have hn := hN dest h
    simp only [stepS, stepHandle]
    rw [stepInput_local_of crypto (addr := addr) codec st dest ctx l hn]
    have := handle_is_step codec st.nodes[dest]!.get!
      { sys := EnumeratedNetwork.nodeProcedures crypto st.nodes[dest]!.get!.params.dir
          (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed (stepTime st dest),
        env := ∅, ctx := ctx,
        evt := EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l) }
      (nodeProcedures_netSys crypto _ _ _ _)
    simp only at this
    rw [this, Finset.empty_union]
    simp only [EnumeratedNetwork.nodeProcedures]
    rw [sentOf_node]

theorem nextState_shape {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EpochVoteAPI.Message) (st : CState)
    (tr : CTransition Nonce) :
    let st' := nextSt crypto addr codec st tr
    match tr with
    | .local_ dest _ l =>
      if EnumeratedNetwork.TransitionOk st tr then
        let h := stepHandle crypto codec st tr
        st'.nodes = st.nodes.set dest (some h.1) ∧
        st'.sched =
            EnumeratedNetwork.schedTransmit crypto addr (EnumeratedNetwork.schedHandle st.sched tr) h.2 dest
      else
        st'.nodes = st.nodes ∧
        st'.sched = (match l with
          | .message .. | .timeout _ => EnumeratedNetwork.schedHandle st.sched tr
          | .interrupt => st.sched)
    | .global g =>
      if EnumeratedNetwork.TransitionOk st tr then
        st'.nodes = st.nodes ∧
        st'.sched = (match g with
          | .stabilize => { st.sched with stable := true }
          | .tick => { st.sched with time := st.sched.time + 1 }
          | .noop => st.sched)
      else
        st'.nodes = st.nodes ∧
        st'.sched = st.sched := by
  intro st'
  rcases tr with g | ⟨dest, ctx, l⟩
  · by_cases hok : EnumeratedNetwork.TransitionOk st (.global g : CTransition Nonce)
    · simp only [hok, ite_true, st', nextSt, EnumeratedNetwork.nextState,
          not_true_eq_false, dite_false]
      cases g <;> simp
    · simp only [hok, ite_false, st', nextSt, EnumeratedNetwork.nextState,
          not_false_eq_true, dite_true]
      simp
  · by_cases hok :
        EnumeratedNetwork.TransitionOk st (.local_ dest ctx l : CTransition Nonce)
    · simp only [hok, ite_true, st', nextSt, EnumeratedNetwork.nextState,
          not_true_eq_false, dite_false]
      have hg : st.nodes[dest]!.get hok.2.1 = st.nodes[dest]!.get! :=
        Option.get_eq_get! _
      simp only [hg, stepHandle, stepInput, stepTime]
      exact ⟨rfl, rfl⟩
    · simp only [hok, ite_false, st', nextSt, EnumeratedNetwork.nextState,
          not_false_eq_true, dite_true]
      cases l <;> simp

theorem schedTransmit_facts {Nonce : Type}
    (crypto : EnumeratedNetwork.Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members} (sched : EnumeratedNetwork.Schedule)
    (txs : Finset EnumeratedNetwork.Transmission) (src : Nat) :
    let sched' := EnumeratedNetwork.schedTransmit crypto addr sched txs src
    sched'.stable = sched.stable ∧
    sched'.time = sched.time ∧
    sched'.donet = sched.donet ∧
    sched'.delay = sched.delay ∧
    sched.signed ⊆ sched'.signed ∧
    sched.pendingm ⊆ sched'.pendingm ∧
    (∀ e, e ∈ sched'.pendingm ∧ e ∉ sched.pendingm → e.created =
        sched.time ∧ e.src = src) ∧
    (∀ e (i : Nat), e ∈ sched'.pendingm ∧ e ∉ sched.pendingm ∧
      i < e.sigs.length →
      EnumeratedNetwork.Envelope.mk e.src e.sigs[i]! ∈ sched'.signed) ∧
    (∀ tx d, tx ∈ txs ∧ sched.stable = true →
      ((crypto.directory addr).keyOfAddress? tx.dest).bind crypto.members.rank? =
        some d →
      ({ created := sched.time, dest := d, src := src, msg := tx.msg,
          sigs := tx.sigs } :
        EnumeratedNetwork.MessageEvent) ∈ sched'.pendingm) ∧
    (∀ env, env ∈ sched'.signed ∧ env ∉ sched.signed →
      env.src = src ∧ ∃ tx, ∃ i : Nat, tx ∈ txs ∧ i < tx.sigs.length ∧
        env.msg = tx.sigs[i]!) := by
  intro sched'
  have hsig : ∀ env, env ∈ sched'.signed ∧ env ∉ sched.signed →
      env.src = src ∧ ∃ tx, ∃ i : Nat, tx ∈ txs ∧ i < tx.sigs.length ∧
        env.msg = tx.sigs[i]! := by
    rintro env ⟨h1, h2⟩
    simp only [sched', EnumeratedNetwork.schedTransmit] at h1
    have h1' : env ∈ sched.signed ∪ EnumeratedNetwork.sealMessages txs src := by
      split at h1 <;> exact h1
    simp only [Finset.mem_union, h2, false_or, EnumeratedNetwork.sealMessages,
      Finset.mem_biUnion, Dafny.Set.mem_ofFn] at h1'
    obtain ⟨tx, htx, i, hi, rfl⟩ := h1'
    exact ⟨rfl, tx, i, htx, hi, rfl⟩
  simp only [sched', EnumeratedNetwork.schedTransmit] at hsig ⊢
  split
  · next hs =>
    simp only [hs, ↓reduceIte] at hsig
    refine ⟨rfl, rfl, rfl, rfl, Finset.subset_union_left,
      Finset.subset_union_left, ?_, ?_, ?_, hsig⟩
    · rintro e ⟨h1, h2⟩
      simp only [Finset.mem_union, h2, false_or, EnumeratedNetwork.mem_transmitMessages]
        at h1
      obtain ⟨x, _, _, -, rfl⟩ := h1
      exact ⟨rfl, rfl⟩
    · rintro e i ⟨h1, h2, h3⟩
      simp only [Finset.mem_union, h2, false_or, EnumeratedNetwork.mem_transmitMessages]
        at h1
      obtain ⟨x, hx, _, -, rfl⟩ := h1
      simp only [Finset.mem_union, EnumeratedNetwork.sealMessages, Finset.mem_biUnion,
          Dafny.Set.mem_ofFn]
      exact Or.inr ⟨x, hx, i, h3, rfl⟩
    · rintro tx d ⟨htx, _⟩ hd
      simp only [Finset.mem_union, EnumeratedNetwork.mem_transmitMessages]
      exact Or.inr ⟨tx, htx, d, hd, rfl⟩
  · next hs =>
    simp only [hs, Bool.false_eq_true, ↓reduceIte] at hsig
    refine ⟨rfl, rfl, rfl, rfl, Finset.subset_union_left, subset_refl _,
        ?_, ?_, ?_, hsig⟩
    · rintro e ⟨h1, h2⟩; exact absurd h1 h2
    · rintro e i ⟨h1, h2, _⟩; exact absurd h1 h2
    · rintro tx d ⟨_, h⟩; exact absurd h hs

theorem schedHandle_facts {Nonce : Type} (sched : EnumeratedNetwork.Schedule)
    (tr : CTransition Nonce) :
    let sched' := EnumeratedNetwork.schedHandle sched tr
    sched'.stable = sched.stable ∧
    sched'.time = sched.time ∧
    sched'.delay = sched.delay ∧
    sched'.signed = sched.signed ∧
    sched'.pendingm ⊆ sched.pendingm ∧
    (match tr with
     | .local_ dest _ (.message created src msg presigs) =>
       sched'.pendingm = sched.pendingm \
         {({ created := created, dest := dest, src := src, msg := msg,
             sigs := EnumeratedNetwork.presigsMessages presigs } : EnumeratedNetwork.MessageEvent)}
     | _ => True) ∧
    (match tr with
     | .local_ _ _ (.message ..) => True
     | _ => sched'.pendingm = sched.pendingm) ∧
    (∀ id, id ≠ (match tr with | .local_ dest _ _ => dest | .global _ => 0) ∨
        ¬ (match tr with | .local_ _ _ (.timeout _) => True | _ => False) →
      (id ∈ sched'.donet ↔ id ∈ sched.donet) ∧
      (id ∈ sched.donet → sched'.donet.get! id = sched.donet.get! id)) ∧
    (match tr with
     | .local_ dest _ (.timeout time) =>
       time ≤ sched.time → sched'.donet =
           (if dest ∉ sched.donet ∨ time > sched.donet.get! dest then sched.donet.insert dest time
            else sched.donet)
     | _ => True) ∧
    (match tr with
     | .local_ _ _ (.timeout time) => time > sched.time →
         sched'.donet = sched.donet
     | _ => True) := by
  intro sched'
  rcases tr with g | ⟨dest, ctx, _ | time | ⟨created, src, msg, presigs⟩⟩
  · simp [sched', EnumeratedNetwork.schedHandle]
  · simp [sched', EnumeratedNetwork.schedHandle]
  · simp only [sched', EnumeratedNetwork.schedHandle]
    split_ifs with h1 h2
    · simp only [Finset.Subset.refl, true_and, not_true_eq_false, or_false, h1,
        forall_const]
      refine
          ⟨fun id hid => ⟨?_, fun _ => Dafny.Map.get!_insert_of_ne _ _ _ _ hid⟩,
          fun h => ?_⟩
      · simp [hid]
      · exact absurd h1 (Nat.not_le.mpr h)
    · simp
    · simp only [Finset.Subset.refl, true_and, h1, false_imp_iff]
      simp
    · simp only [Finset.Subset.refl, true_and, h1, false_imp_iff]
      simp
  · simp only [sched', EnumeratedNetwork.schedHandle]
    simp [Finset.sdiff_subset]

def PrivLe (priv : Private) (priv' : Private) : Prop :=
  priv'.nodes.length = priv.nodes.length ∧
  EnumeratedNetwork.honestNodes priv'.nodes = EnumeratedNetwork.honestNodes priv.nodes ∧
  priv.signed ⊆ priv'.signed

theorem verifier_mono {Nonce : Type} (crypto : Cryptosystem Nonce)
    (priv : Private) (priv' : Private) (src : NodeID) (raw : Runtime.Message)
    (sig : Signature)
    (h1 : PrivLe priv priv') (h2 : verifier crypto priv src raw sig () = true) :
    verifier crypto priv' src raw sig () = true := by
  obtain ⟨_, hh, hs⟩ := h1
  simp only [verifier, EnumeratedNetwork.nodeVerify_eq_true_iff, EnumeratedNetwork.verify,
    decide_eq_true_eq, hh] at h2 ⊢
  exact ⟨h2.1, h2.2.1, fun h => hs (h2.2.2 h)⟩

theorem recordsInvar_mono {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EpochVoteAPI.Message) (priv : Private)
    (priv' : Private)
    (node : EpochVoteImplementation.Node) (h1 : PrivLe priv priv')
    (h2 : RecordsInvar crypto codec priv node) :
    RecordsInvar crypto codec priv' node := by
  obtain ⟨a, b, c, d⟩ := h2
  refine ⟨a, b, c, fun i hi => ?_⟩
  obtain ⟨d1, d2, d3⟩ := d i hi
  exact ⟨h1.1 ▸ d1, d2, verifier_mono crypto priv priv' _ _ _ h1 d3⟩

theorem voterIDs_union (xs : List (NodeID × EpochVoteImplementation.Record))
    (ys : List (NodeID × EpochVoteImplementation.Record)) :
    EpochVoteImplementation.voterIDs (xs ++ ys) =
      EpochVoteImplementation.voterIDs xs ∪ EpochVoteImplementation.voterIDs
        ys := by
  ext x
  simp only [EpochVoteImplementation.voterIDs, Finset.mem_union,
    Dafny.Set.mem_ofFn, List.length_append]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases hix : i < xs.length
    · left; refine ⟨i, hix, ?_⟩
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hix]
    · right; refine ⟨i - xs.length, by omega, ?_⟩
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_right
          (Nat.le_of_not_lt hix)]
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · refine ⟨i, by omega, ?_⟩
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hi]
    · refine ⟨xs.length + i, by omega, ?_⟩
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_right]

theorem voterIDs_single (v : NodeID × EpochVoteImplementation.Record) :
    EpochVoteImplementation.voterIDs [v] = {v.1} := by
  ext x
  simp only [EpochVoteImplementation.voterIDs, Dafny.Set.mem_ofFn,
    Finset.mem_singleton, List.length_singleton]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have : i = 0 := by omega
    subst this; simp
  · rintro rfl; exact ⟨0, by omega, by simp⟩

theorem voterIDs_append
    (voters : List (NodeID × EpochVoteImplementation.Record))
    (v : NodeID × EpochVoteImplementation.Record) :
    EpochVoteImplementation.voterIDs (voters ++ [v]) =
      EpochVoteImplementation.voterIDs voters ∪ {v.1} := by
  rw [voterIDs_union, voterIDs_single]

theorem get_bang_append_left {α : Type} [Inhabited α] (xs ys : List α) (i : Nat)
    (h : i < xs.length) : (xs ++ ys)[i]! = xs[i]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left h]

theorem get_bang_append_single {α : Type} [Inhabited α] (xs : List α) (y : α) :
    (xs ++ [y])[xs.length]! = y := by
  simp

theorem count_records {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EpochVoteAPI.Message) (priv : Private)
    (node : EpochVoteImplementation.Node)
    (rt : NodeRuntime.Input Buffer EpochVoteAPI.Context LazySignature)
    (h1 : Counts codec node rt) (h2 : rt.sys.verify = verifier crypto priv)
    (h3 : node.params.size = priv.nodes.length)
    (h4 : RecordsInvar crypto codec priv node) (h5 : node.cert.isSome = true ↔
      Quorum.supermajority priv.nodes.length node.voters.length = true) :
    let node1 := countNode codec node rt
    RecordsInvar crypto codec priv node1 ∧
    (node1.cert.isSome = true ↔
      Quorum.supermajority priv.nodes.length node1.voters.length = true) ∧
    node1.voters.length = node.voters.length + 1 ∧
    (match rt.evt with
     | .message emsg _ =>
       match codec.dec emsg with
       | some (.vote src _) => node1.votes.keys = node.votes.keys ∪ {src}
       | _ => True
     | _ => True) ∧
    node1.params = node.params ∧ node1.voted = node.voted ∧
      node1.time = node.time ∧ node1.sent = node.sent := by
  intro node1
  obtain ⟨sys, env, ctx, evt⟩ := rt
  rcases evt with _ | _ | ⟨emsg, esigs⟩
  · exact absurd h1 (by simp [Counts])
  · exact absurd h1 (by simp [Counts])
  simp only [Counts] at h1 h2
  rcases hd : codec.dec emsg with _ | ⟨_ | ⟨src, raw⟩⟩ <;> simp only [hd] at h1
  rcases hr :
      codec.dec raw with _ | ⟨pay | ⟨_, _⟩⟩ <;> simp only [hr, and_false] at h1
  obtain ⟨c1, c2, c3, c4, c5⟩ := h1
  set rec_ : EpochVoteImplementation.Record :=
      { raw := raw, sig := esigs[0]! } with hrec
  obtain ⟨r1, r2, r3, r4⟩ := h4
  have hkeys : (node.votes.insert src rec_).keys = node.votes.keys ∪ {src} := by
    rw [Dafny.Map.keys_insert, Finset.insert_eq, Finset.union_comm]
  simp only [node1, countNode, hd, ← hrec, List.length_append,
      List.length_singleton]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [voterIDs_append, r1, hkeys]
  · show (node.voters ++ [(src, rec_)]).length = _
    rw [Dafny.Map.size_insert_of_not_mem _ _ _ c1, List.length_append, r2]; rfl
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hil : i < node.voters.length
    · rw [get_bang_append_left _ _ _ hil]
      obtain ⟨m1, m2⟩ := r3 i hil
      have hne : node.voters[i]!.1 ≠ src := fun he => c1 (he ▸ m1)
      refine ⟨?_, ?_⟩
      · exact (Dafny.Map.mem_insert _ _ _ _).mpr (Or.inr m1)
      · rw [Dafny.Map.get!_insert_of_ne _ _ _ _ hne, m2]
    · have : i = node.voters.length := by omega
      subst this
      rw [get_bang_append_single]
      exact ⟨by simp, Dafny.Map.get!_insert_self _ _ _⟩
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hil : i < node.voters.length
    · rw [get_bang_append_left _ _ _ hil]
      exact r4 i hil
    · have : i = node.voters.length := by omega
      subst this
      rw [get_bang_append_single]
      refine ⟨h3 ▸ c2, by simp [hrec, hr], ?_⟩
      simp only [hrec]
      rw [← h2]; exact c4
  · rw [h3]
    by_cases hc : node.cert.isSome = true
    · have hs := h5.mp hc
      have : node.cert.isNone = false := by simp_all
      simp only [this, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte, hc, true_iff]
      simp only [Quorum.supermajority, decide_eq_true_eq] at hs ⊢
      omega
    · have : node.cert.isNone = true := by simpa using hc
      simp only [this, Bool.and_true]
      split_ifs with hq
      · simp [hq]
      · simp only [hc]; simpa using hq
  all_goals first | exact hkeys | trivial

theorem opt_some_none {α : Type} {x : Option α}
    (h : x.isSome = true ∧ x.isNone = true) : False := by
  cases x <;> simp_all

theorem opt_some_get_bang {α : Type} [Inhabited α] {x : Option α}
    (h : x.isSome = true) : x = some x.get! := by
  cases x <;> simp_all

theorem timeout_time_eq {Nonce : Type} (st : CState) (dest : Nat)
    (ctx : EpochVoteAPI.Context)
    (time : Time) (ntime : Time) (h1 : time ≤ st.sched.time)
    (h2 : ntime = stepTime st dest) :
    let sched1 := EnumeratedNetwork.schedHandle st.sched
      (.local_ dest ctx (.timeout time) : CTransition Nonce)
    (if time > ntime then time else ntime) =
      (if dest ∈ sched1.donet then sched1.donet.get! dest else 0) := by
  intro sched1
  simp only [sched1, EnumeratedNetwork.schedHandle, h1, ite_true]
  unfold stepTime at h2
  by_cases hm : dest ∈ st.sched.donet
  · simp only [hm, ite_true] at h2
    by_cases hg : time > st.sched.donet.get! dest
    · simp only [hm, not_true_eq_false, hg, or_true, ite_true,
        Dafny.Map.mem_insert, Dafny.Map.get!_insert_self, h2]
    · simp only [hm, not_true_eq_false, hg, or_false, ite_false, h2, ite_true]
  · simp only [hm, ite_false] at h2
    simp only [hm, not_false_eq_true, true_or, ite_true, Dafny.Map.mem_insert,
      Dafny.Map.get!_insert_self, h2]
    rcases Nat.eq_zero_or_pos time with h | h <;> simp [h]

private theorem ite_gt_zero (t : Time) : (if t > 0 then t else 0) = t := by
  split
  · rfl
  · unfold Time at *; omega

theorem step_facts_local {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (st : CState) (dest : Nat)
    (ctx : EpochVoteAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hl : ∀ time, l = .timeout time → time ≤ st.sched.time)
    (h2 : NodeInvar crypto addr codec st st.nodes[dest]!.get! dest)
    (h3 : NetInvar st) :
    let node := st.nodes[dest]!.get!
    let s := stepOf codec node (stepInput crypto st (.local_ dest ctx l))
    let node' := s.1
    let sched1 :=
      EnumeratedNetwork.schedHandle st.sched (.local_ dest ctx l : CTransition Nonce)
    node'.params = node.params ∧
    (node.voted.isSome = true → node'.voted = node.voted) ∧
    (s.2.isSome = true → node'.voted = some s.2.get!) ∧
    RecordsInvar crypto codec (Private.mk st.nodes st.sched.signed) node' ∧
    (node'.cert.isSome = true ↔
      Quorum.supermajority st.nodes.length node'.voters.length = true) ∧
    (node'.voted.isSome = true → node'.time =
        (if dest ∈ sched1.donet then sched1.donet.get! dest else 0)) ∧
    (node'.voted.isNone = true → node'.time = 0 ∧ node'.sent = 0) ∧
    node.votes.keys ⊆ node'.votes.keys ∧
    (node'.cert.isSome = true ∧ node.cert.isNone = true →
      ∃ c s m p, l = .message c s m p) := by
  intro node s node' sched1
  have h2' : NodeInvar crypto addr codec st node dest := h2
  simp only [NodeInvar] at h2'
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, -⟩ := h2'
  have hclock : stepTime st dest ≤ st.sched.time := by
    unfold stepTime; split
    · exact h3.1 _ ‹_›
    · exact Nat.zero_le _
  have hst : stepTime st dest =
    (if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0) := rfl
  have hclk : (stepInput crypto st (.local_ dest ctx l)).sys.clock () =
      stepTime st dest := rfl
  have hver : (stepInput crypto st (.local_ dest ctx l)).sys.verify =
      verifier crypto (Private.mk st.nodes st.sched.signed) := by
    rw [stepInput_local_of crypto (addr := addr) codec st dest ctx l h2]; rfl
  have hctx : (stepInput crypto st (.local_ dest ctx l)).ctx = ctx := rfl
  simp only [node', s, sched1]
  clear_value node
  clear h2
  generalize hrt : stepInput crypto st (.local_ dest ctx l) =
      rt at hclk hver hctx ⊢
  rcases l with _ | time | ⟨created, src, msg, presigs⟩
  ·
    have hev : rt.evt = .interrupt := by rw [← hrt]; rfl
    have hs1 : EnumeratedNetwork.schedHandle st.sched
      (.local_ dest ctx .interrupt : CTransition Nonce) = st.sched := rfl
    rw [hs1, ← hst]
    rcases hc : ctx.interrupt () with pay | _
    · by_cases hv : node.voted.isNone = true
      · have ht := (n8 hv).1
        have hs : stepOf codec node rt =
            ({ node with
               voted := some pay
               time := stepTime st dest
               sent := stepTime st dest }, some pay) := by
          simp only [stepOf, hev, hctx, hc, hv, ite_true, hclk, ht, ite_gt_zero]
        rw [hs]
        refine ⟨rfl, fun h => (opt_some_none ⟨h, hv⟩).elim, fun _ => rfl, n5,
          n6, fun _ => rfl, fun h => by simp at h,
          Finset.Subset.refl _, fun h => (opt_some_none h).elim⟩
      · have hs : stepOf codec node rt = (node, none) := by
          simp only [stepOf, hev, hctx, hc, hv, Bool.false_eq_true, ↓reduceIte]
        rw [hs]
        refine ⟨rfl, fun _ => rfl, fun h => by simp at h, n5, n6, n7, n8,
          Finset.Subset.refl _, fun h => (opt_some_none h).elim⟩
    · have hs : stepOf codec node rt = (node, none) := by
        simp only [stepOf, hev, hctx, hc]
      rw [hs]
      refine ⟨rfl, fun _ => rfl, fun h => by simp at h, n5, n6, n7, n8,
        Finset.Subset.refl _, fun h => (opt_some_none h).elim⟩
  ·
    have hev : rt.evt = .timeout time := by rw [← hrt]; rfl
    have htime := hl time rfl
    by_cases hv : node.voted.isSome = true
    · have hte := timeout_time_eq (Nonce := Nonce) st dest ctx time
          node.time htime (n7 hv)
      simp only at hte
      rw [← hte]
      by_cases hr : node.sent + node.params.duration0 <
          (if time > node.time then time else node.time)
      · have hs : stepOf codec node rt =
            ({ node with
               time := (if time > node.time then time else node.time)
               sent := (if time > node.time then time else node.time) },
                   some node.voted.get!) := by
          simp only [stepOf, hev, hv, ite_true, hr]
        rw [hs]
        refine ⟨rfl, fun _ => rfl, fun _ => ?_, n5, n6, fun _ => rfl,
          fun h => (opt_some_none ⟨hv, h⟩).elim, Finset.Subset.refl _, fun h =>
            (opt_some_none h).elim⟩
        simp only [Option.get!_some]
        exact opt_some_get_bang hv
      · have hs : stepOf codec node rt =
            ({ node with time :=
                          (if time > node.time then time else node.time) },
                none) := by
          simp only [stepOf, hev, hv, ite_true, hr, ite_false]
        rw [hs]
        refine ⟨rfl, fun _ => rfl, fun h => by simp at h, n5, n6, fun _ => rfl,
          fun h => (opt_some_none ⟨hv, h⟩).elim, Finset.Subset.refl _, fun h =>
                                                        (opt_some_none h).elim⟩
    · have hs : stepOf codec node rt = (node, none) := by
        simp only [stepOf, hev, hv, Bool.false_eq_true, ↓reduceIte]
      rw [hs]
      refine ⟨rfl, fun _ => rfl, fun h => by simp at h, n5, n6,
                                                      fun h => absurd h hv, n8,
        Finset.Subset.refl _, fun h => (opt_some_none h).elim⟩
  ·
    have hev :
        rt.evt = .message msg (EnumeratedNetwork.signMessages crypto presigs src) := by
      rw [← hrt]; rfl
    have hs1 : (EnumeratedNetwork.schedHandle st.sched
        (.local_ dest ctx (.message created src msg presigs) : CTransition
            Nonce)).donet =
        st.sched.donet := rfl
    rw [hs1, ← hst]
    by_cases hC : Counts codec node rt
    · obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ :=
          count_records crypto codec _ node rt hC hver n1 n5 n6
      have hkeys : node.votes.keys ⊆ (countNode codec node rt).votes.keys := by
        have hC' := hC
        simp only [Counts, hev] at hC' c4
        split at hC'
        · next src' raw heq =>
          simp only [heq] at c4
          rw [c4]; exact Finset.subset_union_left
        · exact hC'.elim
      by_cases hq : Quorum.superminority node.params.size
          (countNode codec node rt).voters.length =
          true ∧ node.voted.isNone = true
      · have ht := (n8 hq.2).1
        have hs : stepOf codec node rt =
            ({ countNode codec node rt with
               voted := some (rt.ctx.payload ())
               time := stepTime st dest
               sent := stepTime st dest }, some (rt.ctx.payload ())) := by
          simp only [stepOf, hev, hC, ite_true, hq, and_self, hclk,
              ht, ite_gt_zero]
        rw [hs]
        refine ⟨c5, fun h => (opt_some_none ⟨h, hq.2⟩).elim, fun _ => rfl, c1, c2, fun _ => rfl, fun h => by simp at h,
          hkeys, fun _ => ⟨_, _, _, _, rfl⟩⟩
      · have hs : stepOf codec node rt = (countNode codec node rt, none) := by
          simp only [stepOf, hev, hC, ite_true, hq, ite_false]
        rw [hs]
        refine ⟨c5, fun _ => c6, fun h => by simp at h, c1, c2,
                                                      fun h => ?_, fun h => ?_,
          hkeys, fun _ => ⟨_, _, _, _, rfl⟩⟩
        · rw [c7]; exact n7 (c6 ▸ h)
        · rw [c7, c8]; exact n8 (c6 ▸ h)
    · have hs : stepOf codec node rt = (node, none) := by
        simp only [stepOf, hev, hC, ite_false]
      rw [hs]
      refine ⟨rfl, fun _ => rfl, fun h => by simp at h, n5, n6, n7, n8,
        Finset.Subset.refl _, fun h => (opt_some_none h).elim⟩

theorem step_facts {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EpochVoteAPI.Message) (st : CState)
    (tr : CTransition Nonce)
    (h1 : (match tr with | .local_ _ _ _ => True | .global _ => False) ∧
      EnumeratedNetwork.TransitionOk st tr)
    (h2 : match tr with
      | .local_ dest _ _ => NodeInvar crypto addr codec st st.nodes[dest]!.get! dest
      | .global _ => True)
    (h3 : NetInvar st) :
    match tr with
    | .local_ dest _ l =>
      let node := st.nodes[dest]!.get!
      let s := stepS crypto codec st tr
      let node' := s.1
      let sched1 := EnumeratedNetwork.schedHandle st.sched tr
      node'.params = node.params ∧
      (node.voted.isSome = true → node'.voted = node.voted) ∧
      (s.2.isSome = true → node'.voted = some s.2.get!) ∧
      RecordsInvar crypto codec (Private.mk st.nodes st.sched.signed) node' ∧
      (node'.cert.isSome = true ↔
        Quorum.supermajority st.nodes.length node'.voters.length = true) ∧
      (node'.voted.isSome = true → node'.time =
          (if dest ∈ sched1.donet then sched1.donet.get! dest else 0)) ∧
      (node'.voted.isNone = true → node'.time = 0 ∧ node'.sent = 0) ∧
      node.votes.keys ⊆ node'.votes.keys ∧
      (node'.cert.isSome = true ∧ node.cert.isNone = true →
        match l with | .message .. => True | _ => False)
    | .global _ => True := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · trivial
  · have hok := h1.2
    simp only [EnumeratedNetwork.TransitionOk] at hok
    have hl : ∀ time, l = .timeout time → time ≤ st.sched.time := by
      intro time ht; subst ht; exact hok.2.2
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ :=
        step_facts_local crypto (addr := addr) codec st dest ctx l hl h2 h3
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8,
        fun hc => by obtain ⟨c, s, m, p, rfl⟩ := a9 hc; trivial⟩

theorem set_get_bang {α : Type} [Inhabited α] (xs : List α) (d i : Nat) (x : α)
    (hd : d < xs.length) : (xs.set d x)[i]! = if i = d then x else xs[i]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

theorem honestNodes_eq
    (nodes nodes' : List (Option EpochVoteImplementation.Node))
    (hlen : nodes'.length = nodes.length)
    (hsome : ∀ i : Nat, i < nodes.length → nodes'[i]!.isSome =
        nodes[i]!.isSome) :
    EnumeratedNetwork.honestNodes nodes' = EnumeratedNetwork.honestNodes nodes := by
  apply List.ext_getElem
  · simp [EnumeratedNetwork.honestNodes, hlen]
  · intro i h1 h2
    simp only [EnumeratedNetwork.honestNodes, List.getElem_map]
    have := hsome i (by simpa [EnumeratedNetwork.honestNodes] using h2)
    simp only [List.getElem!_eq_getElem?_getD] at this
    rw
      [List.getElem?_eq_getElem (by simpa [EnumeratedNetwork.honestNodes, hlen] using h2),
      List.getElem?_eq_getElem (by simpa [EnumeratedNetwork.honestNodes] using h2)]
        at this
    simpa using this

theorem interpretParams_eq
    (nodes nodes' : List (Option EpochVoteImplementation.Node))
    (hlen : nodes'.length = nodes.length)
    (hsome : ∀ i : Nat, i < nodes.length → nodes'[i]!.isSome = nodes[i]!.isSome)
    (hp : ∀ i : Nat, i < nodes.length ∧ nodes[i]!.isSome = true →
      nodes'[i]!.get!.params = nodes[i]!.get!.params) :
    interpretParams nodes' = interpretParams nodes := by
  unfold interpretParams
  rw [honestNodes_eq nodes nodes' hlen hsome]
  simp only [hlen]
  split_ifs with h1 h2 h2
  · rw [hp _ h2]
  · exact absurd ⟨h1.1, (hsome _ h1.1) ▸ h1.2⟩ h2
  · exact absurd ⟨h2.1, (hsome _ h2.1).symm ▸ h2.2⟩ h1
  · rfl

theorem stepTime_eq (st st' : CState) (id : Nat)
    (h1 : id ∈ st'.sched.donet ↔ id ∈ st.sched.donet)
    (h2 : id ∈ st.sched.donet → st'.sched.donet.get! id =
        st.sched.donet.get! id) : stepTime st' id = stepTime st id := by
  unfold stepTime
  by_cases h : id ∈ st.sched.donet
  · simp [h, h1, h2 h]
  · simp [h, h1]

def InvarNextConcl {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (cparams : List (Option EpochVoteAPI.Parameters)) (st st' : CState) :
      Prop :=
    InvarHelper crypto addr codec cparams st' ∧
    st'.nodes.length = st.nodes.length ∧
    (∀ i : Nat, i < st.nodes.length → st'.nodes[i]!.isSome =
        st.nodes[i]!.isSome) ∧
    (∀ i : Nat, i < st.nodes.length ∧ st.nodes[i]!.isSome = true →
      st'.nodes[i]!.get!.params = st.nodes[i]!.get!.params) ∧
    EnumeratedNetwork.honestNodes st'.nodes = EnumeratedNetwork.honestNodes st.nodes ∧
    interpretParams st'.nodes = interpretParams st.nodes ∧
    PrivLe (Private.mk st.nodes st.sched.signed)
      (Private.mk st'.nodes st'.sched.signed) ∧
    (∀ i : Nat, i < st.nodes.length ∧ st.nodes[i]!.isSome = true ∧
        st.nodes[i]!.get!.voted.isSome = true →
      st'.nodes[i]!.get!.voted = st.nodes[i]!.get!.voted) ∧
    (∀ i : Nat, i < st.nodes.length ∧ st.nodes[i]!.isSome = true →
      st.nodes[i]!.get!.votes.keys ⊆ st'.nodes[i]!.get!.votes.keys)

theorem invar_next_same {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (cparams : List (Option EpochVoteAPI.Parameters)) (st st' : CState)
    (h : InvarHelper crypto addr codec cparams st) (hn : st'.nodes = st.nodes)
    (hsig : st'.sched.signed = st.sched.signed)
    (hpend : st'.sched.pendingm ⊆ st.sched.pendingm)
    (htime : st.sched.time ≤ st'.sched.time)
    (hdon : ∀ id, id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
      (id ∈ st'.sched.donet ↔ id ∈ st.sched.donet) ∧
      (id ∈ st.sched.donet → st'.sched.donet.get! id = st.sched.donet.get! id))
    (hdon2 : ∀ id, id ∈ st'.sched.donet → st'.sched.donet.get! id ≤
        st'.sched.time) : InvarNextConcl crypto addr codec cparams st st' := by
  obtain ⟨hN, hS, hT, hH⟩ := h
  have hpriv : Private.mk st'.nodes st'.sched.signed =
      Private.mk st.nodes st.sched.signed := by rw [hn, hsig]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, by rw [hn], fun i _ => by rw [hn], fun i _ => by rw
                                                                              [hn],
    by rw [hn], by rw [hn], ?_, fun i _ => by rw [hn], fun i _ => by rw [hn]⟩
  · intro id hid
    rw [hn] at hid
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := hN id hid
    simp only [NodeInvar, hn, hsig]
    refine ⟨n1, n2, n3, n4, n5, n6, fun hv => ?_, n8, n9⟩
    rw [n7 hv]
    exact (stepTime_eq st st' id (hdon id hid).1 (hdon id hid).2).symm
  · intro env henv
    rw [hn, hsig] at henv
    have := hS env henv
    rw [hn]; exact this
  · refine ⟨hdon2, fun e he => ?_, fun e i hei => ?_⟩
    · exact le_trans (hT.2.1 e (hpend he)) htime
    · rw [hsig]; exact hT.2.2 e i ⟨hpend hei.1, hei.2⟩
  · simp only [HonestInvar, hn]; exact hH
  · rw [hn, hsig]; exact ⟨rfl, rfl, Finset.Subset.refl _⟩

theorem invar_next_set {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (cparams : List (Option EpochVoteAPI.Parameters)) (st st' : CState)
    (dest : Nat) (n' : EpochVoteImplementation.Node)
    (out : Option Runtime.Message)
    (sched1 : EnumeratedNetwork.Schedule) (h : InvarHelper crypto addr codec cparams st)
    (hd : dest < st.nodes.length) (hsome : st.nodes[dest]!.isSome = true)
    (hn : st'.nodes = st.nodes.set dest (some n'))
    (hs : st'.sched = EnumeratedNetwork.schedTransmit crypto addr sched1
        (outOf codec st.nodes[dest]!.get! out) dest)
    (f1 : n'.params = st.nodes[dest]!.get!.params)
    (f2 : st.nodes[dest]!.get!.voted.isSome = true → n'.voted =
        st.nodes[dest]!.get!.voted)
    (f3 : out.isSome = true → n'.voted = some out.get!)
    (f4 : RecordsInvar crypto codec (Private.mk st.nodes st.sched.signed) n')
    (f5 : n'.cert.isSome = true ↔ Quorum.supermajority st.nodes.length
        n'.voters.length = true) (f6 : n'.voted.isSome = true →
      n'.time = (if dest ∈ sched1.donet then sched1.donet.get! dest else 0))
    (f7 : n'.voted.isNone = true → n'.time = 0 ∧ n'.sent = 0)
    (f8 : st.nodes[dest]!.get!.votes.keys ⊆ n'.votes.keys)
    (g1 : sched1.signed = st.sched.signed)
    (g2 : sched1.pendingm ⊆ st.sched.pendingm)
    (g3 : sched1.time = st.sched.time)
    (g4 : ∀ id, id ≠ dest → (id ∈ sched1.donet ↔ id ∈ st.sched.donet) ∧
      (id ∈ st.sched.donet → sched1.donet.get! id = st.sched.donet.get! id))
    (g5 : ∀ id, id ∈ sched1.donet → sched1.donet.get! id ≤ sched1.time) :
    InvarNextConcl crypto addr codec cparams st st' := by
  obtain ⟨hN, hS, hT, hH⟩ := h
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩ :=
    schedTransmit_facts crypto (addr := addr) sched1 (outOf codec st.nodes[dest]!.get! out) dest
  rw [← hs] at t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  have hlen : st'.nodes.length = st.nodes.length := by rw [hn, List.length_set]
  have hget :
      ∀ i, st'.nodes[i]! = if i = dest then some n' else st.nodes[i]! := by
    intro i; rw [hn, set_get_bang _ _ _ _ hd]
  have hsome' : ∀ i : Nat, i < st.nodes.length →
      st'.nodes[i]!.isSome = st.nodes[i]!.isSome := by
    intro i _; rw [hget]; split
    · next he => subst he; rw [hsome]; rfl
    · rfl
  have hparams : ∀ i : Nat, i < st.nodes.length ∧ st.nodes[i]!.isSome = true →
      st'.nodes[i]!.get!.params = st.nodes[i]!.get!.params := by
    intro i _; rw [hget]; split
    · next he => subst he; simpa using f1
    · rfl
  have hhon := honestNodes_eq st.nodes st'.nodes hlen hsome'
  have hip := interpretParams_eq st.nodes st'.nodes hlen hsome' hparams
  have hsub : st.sched.signed ⊆ st'.sched.signed := g1 ▸ t5
  have hle : PrivLe (Private.mk st.nodes st.sched.signed)
      (Private.mk st'.nodes st'.sched.signed) := ⟨hlen, hhon, hsub⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hlen, hsome', hparams, hhon, hip, hle, ?_, ?_⟩
  ·
    intro id hid
    rw [hlen] at hid
    have hid' : id < st.nodes.length ∧ st.nodes[id]!.isSome = true :=
        ⟨hid.1, hsome' id hid.1 ▸ hid.2⟩
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := hN id hid'
    simp only [NodeInvar, hlen, hip]
    by_cases he : id = dest
    · subst he
      have hg : st'.nodes[id]!.get! = n' := by rw [hget]; simp
      rw [hg]
      refine ⟨f1 ▸ n1, f1 ▸ n2, f1 ▸ n3, f1 ▸ n4, recordsInvar_mono crypto codec
        _ _ n' hle f4, f5, fun hv => ?_, f7, f1 ▸ n9⟩
      rw [f6 hv]; unfold stepTime; rw [t3]
    · have hg :
          st'.nodes[id]!.get! = st.nodes[id]!.get! := by rw [hget]; simp [he]
      rw [hg]
      refine ⟨n1, n2, n3, n4, recordsInvar_mono crypto codec _ _ _ hle n5, n6,
          fun hv => ?_, n8, n9⟩
      rw [n7 hv]
      apply (stepTime_eq st st' id _ _).symm
      · rw [t3]; exact (g4 id he).1
      · intro hm; rw [t3]; exact (g4 id he).2 hm
  ·
    intro env ⟨he1, he2, he3⟩
    rw [hlen] at he2
    by_cases hold : env ∈ st.sched.signed
    · have he3' : st.nodes[env.src]!.isSome = true := hsome' _ he2 ▸ he3
      obtain ⟨v1, v2⟩ := hS env ⟨hold, he2, he3'⟩
      by_cases hed : env.src = dest
      · have hg : st'.nodes[env.src]!.get! = n' := by rw [hget]; simp [hed]
        rw [hg]
        rw [hed] at v1 v2
        rw [f2 v1]; exact ⟨v1, v2⟩
      · have hg : st'.nodes[env.src]!.get! =
            st.nodes[env.src]!.get! := by rw [hget]; simp [hed]
        rw [hg]; exact ⟨v1, v2⟩
    · obtain ⟨hsrc, tx, i, htx, hi, hmsg⟩ := t10 env ⟨he1, g1 ▸ hold⟩
      have hg : st'.nodes[env.src]!.get! = n' := by rw [hget]; simp [hsrc]
      rw [hg]
      rcases out with _ | pay
      · simp [outOf] at htx
      · simp only [outOf, outTxs, Dafny.Set.mem_ofFn] at htx
        obtain ⟨d, _, rfl⟩ := htx
        simp only [List.length_cons, List.length_nil] at hi
        have : i = 0 := by omega
        subst this
        rw [f3 rfl]
        simp only [Option.isSome_some, Option.get!_some, true_and]
        simpa using hmsg
  ·
    refine ⟨fun id hid => ?_, fun e he => ?_, fun e i hei => ?_⟩
    · have := g5 id (t3 ▸ hid); rw [t3, t2]; exact this
    · rw [t2]
      by_cases ho : e ∈ sched1.pendingm
      · rw [g3]; exact hT.2.1 e (g2 ho)
      · exact le_of_eq (t7 e ⟨he, ho⟩).1
    · by_cases ho : e ∈ sched1.pendingm
      · exact hsub (hT.2.2 e i ⟨g2 ho, hei.2⟩)
      · exact t8 e i ⟨hei.1, ho, hei.2⟩
  · simp only [HonestInvar, hlen, hhon]; exact hH
  · intro i ⟨hi1, hi2, hi3⟩
    by_cases he : i = dest
    · subst he
      have hg : st'.nodes[i]!.get! = n' := by rw [hget]; simp
      rw [hg]; exact f2 hi3
    · have hg :
          st'.nodes[i]!.get! = st.nodes[i]!.get! := by rw [hget]; simp [he]
      rw [hg]
  · intro i ⟨hi1, hi2⟩
    by_cases he : i = dest
    · subst he
      have hg : st'.nodes[i]!.get! = n' := by rw [hget]; simp
      rw [hg]; exact f8
    · have hg :
          st'.nodes[i]!.get! = st.nodes[i]!.get! := by rw [hget]; simp [he]
      rw [hg]

theorem schedHandle_donet_le {Nonce : Type} (sched : EnumeratedNetwork.Schedule)
    (tr : CTransition Nonce)
    (h : ∀ id, id ∈ sched.donet → sched.donet.get! id ≤ sched.time) :
    ∀ id, id ∈ (EnumeratedNetwork.schedHandle sched tr).donet →
      (EnumeratedNetwork.schedHandle sched tr).donet.get! id ≤
        (EnumeratedNetwork.schedHandle sched tr).time := by
  rcases tr with g | ⟨dest, ctx, _ | time | ⟨created, src, msg, presigs⟩⟩
  · exact h
  · exact h
  · simp only [EnumeratedNetwork.schedHandle]
    split_ifs with h1 h2
    · intro id hid
      simp only [Dafny.Map.mem_insert] at hid
      by_cases he : id = dest
      · subst he; rw [Dafny.Map.get!_insert_self]; exact h1
      · rw [Dafny.Map.get!_insert_of_ne _ _ _ _ he]; exact h id
            (hid.resolve_left he)
    · exact h
    · exact h
  · exact h

theorem invar_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (cparams : List (Option EpochVoteAPI.Parameters)) (st : CState)
    (tr : CTransition Nonce) (h : InvarHelper crypto addr codec cparams st) :
    let st' := nextSt crypto addr codec st tr
    InvarHelper crypto addr codec cparams st' ∧
    st'.nodes.length = st.nodes.length ∧
    (∀ i : Nat, i < st.nodes.length → st'.nodes[i]!.isSome =
        st.nodes[i]!.isSome) ∧
    (∀ i : Nat, i < st.nodes.length ∧ st.nodes[i]!.isSome = true →
      st'.nodes[i]!.get!.params = st.nodes[i]!.get!.params) ∧
    EnumeratedNetwork.honestNodes st'.nodes = EnumeratedNetwork.honestNodes st.nodes ∧
    interpretParams st'.nodes = interpretParams st.nodes ∧
    PrivLe (Private.mk st.nodes st.sched.signed)
      (Private.mk st'.nodes st'.sched.signed) ∧
    (∀ i : Nat, i < st.nodes.length ∧ st.nodes[i]!.isSome = true ∧
        st.nodes[i]!.get!.voted.isSome = true →
      st'.nodes[i]!.get!.voted = st.nodes[i]!.get!.voted) ∧
    (∀ i : Nat, i < st.nodes.length ∧ st.nodes[i]!.isSome = true →
      st.nodes[i]!.get!.votes.keys ⊆ st'.nodes[i]!.get!.votes.keys) := by
  show InvarNextConcl crypto addr codec cparams st (nextSt crypto addr codec st tr)
  have hshape := nextState_shape (addr := addr) crypto codec st tr
  have hT := h.2.2.1
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ :=
      schedHandle_facts st.sched tr
  have hdl := schedHandle_donet_le st.sched tr hT.1
  generalize nextSt crypto addr codec st tr = st' at hshape ⊢
  rcases tr with g | ⟨dest, ctx, l⟩
  · by_cases hok : EnumeratedNetwork.TransitionOk st (.global g : CTransition Nonce)
    · simp only [hok, ite_true] at hshape
      obtain ⟨hn, hs⟩ := hshape
      cases g
      · simp only at hs
        exact invar_next_same crypto (addr := addr) codec cparams st st' h hn
          (by rw [hs]) (by rw [hs])
          (by rw [hs]) (fun id _ => by rw [hs]; exact ⟨Iff.rfl, fun _ => rfl⟩)
          (by rw [hs]; exact hT.1)
      · simp only at hs
        exact invar_next_same crypto (addr := addr) codec cparams st st' h hn
          (by rw [hs]) (by rw [hs]) (by rw [hs]; exact Nat.le_succ _)
            (fun id _ => by rw [hs]; exact ⟨Iff.rfl, fun _ => rfl⟩)
          (by rw [hs]; exact fun id hid => Nat.le_succ_of_le (hT.1 id hid))
      · simp only at hs
        exact invar_next_same crypto (addr := addr) codec cparams st st' h hn
          (by rw [hs]) (by rw [hs])
          (by rw [hs]) (fun id _ => by rw [hs]; exact ⟨Iff.rfl, fun _ => rfl⟩)
          (by rw [hs]; exact hT.1)
    · simp only [hok, ite_false] at hshape
      obtain ⟨hn, hs⟩ := hshape
      exact invar_next_same crypto (addr := addr) codec cparams st st' h hn
        (by rw [hs]) (by rw [hs])
        (by rw [hs]) (fun id _ => by rw [hs]; exact ⟨Iff.rfl, fun _ => rfl⟩)
        (by rw [hs]; exact hT.1)
  · by_cases hok :
        EnumeratedNetwork.TransitionOk st (.local_ dest ctx l : CTransition Nonce)
    · simp only [hok, ite_true] at hshape
      obtain ⟨hn, hs⟩ := hshape
      have hok' := hok
      simp only [EnumeratedNetwork.TransitionOk] at hok'
      obtain ⟨hd, hsm, _⟩ := hok'
      have hstep :=
          stepHandle_is_step crypto (addr := addr) codec st (.local_ dest ctx l) ⟨hd, hsm⟩ h.1
      simp only at hstep
      rw [hstep] at hn hs
      have hnodeinv := h.1 dest ⟨hd, hsm⟩
      obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, _⟩ :=
        step_facts crypto (addr := addr) codec st (.local_ dest ctx l)
          ⟨trivial, hok⟩ hnodeinv hT
      exact invar_next_set crypto (addr := addr) codec cparams st st' dest _ _ _ h hd hsm hn hs
        f1 f2 f3 f4 f5 f6 f7 f8 s4 s5 s2 (fun id he => s8 id (Or.inl he)) hdl
    · simp only [hok, ite_false] at hshape
      obtain ⟨hn, hs⟩ := hshape
      rcases l with _ | time | ⟨created, src, msg, presigs⟩
      · simp only at hs
        exact invar_next_same crypto (addr := addr) codec cparams st st' h hn
          (by rw [hs]) (by rw [hs])
          (by rw [hs]) (fun id _ => by rw [hs]; exact ⟨Iff.rfl, fun _ => rfl⟩)
          (by rw [hs]; exact hT.1)
      · simp only at hs
        rw [← hs] at s2 s4 s5 s8 s10 hdl
        refine invar_next_same crypto (addr := addr) codec cparams st st' h hn s4 s5
          (le_of_eq s2.symm) (fun id hid => ?_) (s2 ▸ hdl)
        by_cases he : id = dest
        · subst he
          have hgt : time > st.sched.time := by
            by_contra hc
            exact hok ⟨hid.1, hid.2, Nat.le_of_not_lt hc⟩
          rw [s10 hgt]; exact ⟨Iff.rfl, fun _ => rfl⟩
        · exact s8 id (Or.inl he)
      · simp only at hs
        rw [← hs] at s2 s4 s5 s8 hdl
        exact invar_next_same crypto (addr := addr) codec cparams st st' h hn s4 s5
          (le_of_eq s2.symm) (fun id _ => s8 id (Or.inr (by simp))) (s2 ▸ hdl)

noncomputable def aState (codec : Codec.Bytes EpochVoteAPI.Message)
    (cparams : List (Option EpochVoteAPI.Parameters)) (st : CState) :
    AbstractEpochVote.State Private :=
  ProofBuilder.interpretStateExtra codec cparams interpretExtra interpretNode st

noncomputable def aTrans {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (cparams : List (Option EpochVoteAPI.Parameters)) (st : CState)
    (tr : CTransition Nonce) : AbstractEpochVote.Transition Private Nonce :=
  { base := NetworkAbstraction.filterTransition st tr,
    abs := interpretTransition crypto addr codec cparams st tr }

theorem a_nodeAt (codec : Codec.Bytes EpochVoteAPI.Message)
    (cparams : List (Option EpochVoteAPI.Parameters)) (st : CState) (id : Nat) :
    (aState codec cparams st).nodes.length = st.nodes.length ∧
    (id < st.nodes.length →
      (aState codec cparams st).nodes[id]!.isSome = st.nodes[id]!.isSome) ∧
    (id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
      (aState codec cparams st).nodes[id]!.get! =
        interpretNodeHelper codec st.nodes[id]!.get!) := by
  simp only [aState, ProofBuilder.interpretStateExtra,
      ProofBuilder.interpretNodes]
  refine ⟨by simp, fun h => ?_, fun h => ?_⟩
  · rw [Dafny.Seq.getElem!_gen _ _ _ h, List.getElem!_eq_getElem _ _ h]
    simp only
    split <;> simp_all
  · obtain ⟨hl, h2⟩ := h
    rw [Dafny.Seq.getElem!_gen _ _ _ hl]
    rw [List.getElem!_eq_getElem _ _ hl] at h2 ⊢
    simp only
    split
    · simp_all
    · next n hn => simp only [Fin.getElem_fin] at hn; simp [hn, interpretNode]

theorem interpretVotes_keys
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (votes : Dafny.Map NodeID EpochVoteImplementation.Record) :
    (interpretVotes codec votes).keys = votes.keys ∧
    (interpretVotes codec votes).size = votes.size := by
  have hk : (interpretVotes codec votes).keys = votes.keys := by
    ext k; simp [interpretVotes]
  exact ⟨hk, by simp only [Dafny.Map.size_eq_card_keys, hk]⟩

theorem interpret_cert (codec : Codec.Bytes EpochVoteAPI.Message)
    (node : EpochVoteImplementation.Node) (size : Nat)
    (hl : node.voters.length = node.votes.size)
    (hc : node.cert.isSome = true ↔
      Quorum.supermajority size node.voters.length = true) :
    (interpretNodeHelper codec node).cert size = node.cert.isSome := by
  rw [AbstractEpochVote.Node.cert, interpretNodeHelper,
    (interpretVotes_keys codec node.votes).2, ← hl]
  exact Bool.eq_iff_iff.mpr hc.symm

theorem interpretVotes_insert
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (votes : Dafny.Map NodeID EpochVoteImplementation.Record)
    (src : NodeID) (r : EpochVoteImplementation.Record) :
    interpretVotes codec (votes.insert src r) =
      (interpretVotes codec votes).insert src (payloadOf codec r.raw) := by
  ext k
  simp only [interpretVotes, Dafny.Map.get?_mapValues, Dafny.Map.get?_insert_eq]
  split <;> simp

theorem interp_count {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (node : EpochVoteImplementation.Node)
    (rt : NodeRuntime.Input Buffer EpochVoteAPI.Context
        LazySignature) (h : Counts codec node rt) :
    match rt.evt with
    | .message emsg _ =>
      match codec.dec emsg with
      | some (.vote src raw) =>
        match codec.dec raw with
        | some (.rawVote pay) =>
          interpretVotes codec (countNode codec node rt).votes =
            (interpretVotes codec node.votes).insert src pay
        | _ => True
      | _ => True
    | _ => True := by
  obtain ⟨sys, env, ctx, evt⟩ := rt
  rcases evt with _ | _ | ⟨emsg, esigs⟩
  · trivial
  · trivial
  simp only
  rcases hd : codec.dec emsg with _ | ⟨_ | ⟨src, raw⟩⟩
  · trivial
  · trivial
  simp only
  rcases hr : codec.dec raw with _ | ⟨pay | _⟩
  · trivial
  · simp only [countNode, hd, interpretVotes_insert, payloadOf, hr]
  · trivial

theorem countedVote_is {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EpochVoteAPI.Message) (priv : Private)
    (node : EpochVoteImplementation.Node)
    (rt : NodeRuntime.Input Buffer EpochVoteAPI.Context LazySignature)
    (atr : AbstractEpochVote.Transition Private Nonce) (dest : Nat)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : atr.base = .local_ dest rt.ctx l)
    (hver : rt.sys.verify = verifier crypto priv)
    (hsize : node.params.size = priv.nodes.length) :
    let v := AbstractEpochVote.countedVote (privateCall crypto codec) priv
      (interpretNodeHelper codec node) atr rt.evt
    (v.isSome = true ↔ Counts codec node rt) ∧
    (v.isSome = true →
      (interpretNodeHelper codec node).votes.insert v.get!.1 v.get!.2 =
        interpretVotes codec (countNode codec node rt).votes) := by
  intro v
  obtain ⟨sys, env, ctx, evt⟩ := rt
  simp only at hb hver
  obtain ⟨sign, verify, transmit, clock⟩ := sys
  simp only at hver
  subst hver
  rcases evt with _ | _ | ⟨emsg, esigs⟩
  · simp [v, AbstractEpochVote.countedVote, Counts]
  · simp [v, AbstractEpochVote.countedVote, Counts]
  simp only [v, AbstractEpochVote.countedVote, hb, Counts]
  rcases hd : codec.dec emsg with _ | ⟨_ | ⟨src, raw⟩⟩
  · simp [privateCall, vote, voteAt, hd]
  · simp [privateCall, vote, voteAt, hd]
  rcases hr : codec.dec raw with _ | ⟨pay | _⟩
  · simp [privateCall, vote, voteAt, hd, hr]
  · simp only [privateCall, vote, voteAt, hd, hr]
    have hmem : ∀ k, k ∈ (interpretNodeHelper codec node).votes ↔
        k ∈ node.votes := by intro k; simp [interpretNodeHelper, interpretVotes]
    by_cases hA : src ≥ priv.nodes.length ∨ esigs.length ≠ 1
    · simp only [hA, ite_true]
      simp only [Option.isSome_none, Bool.false_eq_true, false_and,
        ite_false, false_iff, false_implies, and_true]
      intro h1
      rcases hA with hA | hA
      · exact absurd (hsize ▸ h1.2.1) (Nat.not_lt.mpr hA)
      · exact hA h1.2.2.1
    · simp only [hA, ite_false]
      have hA' : src < node.params.size ∧ esigs.length = 1 := by
        rw [hsize]; constructor
        · exact Nat.lt_of_not_le (fun h => hA (Or.inl h))
        · exact Classical.not_not.mp (fun h => hA (Or.inr h))
      by_cases hV : verifier crypto priv src raw esigs[0]! () = true
      · simp only [hV, ite_true, Option.isSome_some, Option.get!_some,
            true_and, hmem]
        by_cases hc : src ∉ node.votes ∧ ctx.checkPayload pay () = true
        · simp only [hc, and_self, hA'.1, hA'.2]
          simp only [countNode, hd, interpretVotes_insert, payloadOf, hr]
          simp
          rfl
        · simp only [hc, ite_false, Option.isSome_none,
            Bool.false_eq_true, false_iff, false_implies, and_true]
          intro h1
          exact hc ⟨h1.1, h1.2.2.2⟩
      · simp only [hV, ite_false, Option.isSome_none, Bool.false_eq_true,
          false_and, ite_false,
          false_implies, and_true, and_false, Option.get!_none]
  · simp [privateCall, vote, voteAt, hd, hr]

theorem stepOf_interp {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EpochVoteAPI.Message) (priv : Private)
    (node : EpochVoteImplementation.Node)
    (rt : NodeRuntime.Input Buffer EpochVoteAPI.Context
        LazySignature) (ast : AbstractEpochVote.State Private)
    (atr : AbstractEpochVote.Transition Private Nonce) (dest : Nat)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : atr.base = .local_ dest rt.ctx l)
    (hev : rt.evt = EnumeratedNetwork.transitionEvent crypto atr.base)
    (hclk : atr.abs.stime = rt.sys.clock ())
    (hver : rt.sys.verify = verifier crypto priv)
    (hpriv : ast.extra.priv = priv)
    (hsize : node.params.size = priv.nodes.length)
    (htime : ∀ ltime, l = .timeout ltime → ltime ≤ ast.time)
    (hrec : RecordsInvar crypto codec priv node)
    (hcert : node.cert.isSome = true ↔ Quorum.supermajority priv.nodes.length
        node.voters.length = true) :
    interpretNodeHelper codec (stepOf codec node rt).1 =
      AbstractEpochVote.nextNodeLocal (privateCall crypto codec) crypto codec
        priv.nodes.length ast atr (interpretNodeHelper codec node) := by
  have hcv := countedVote_is crypto codec priv node rt atr dest l hb hver hsize
  simp only at hcv
  unfold AbstractEpochVote.nextNodeLocal
  rw [hb]
  simp only [hb] at hev
  rcases l with _ | ltime | ⟨created, src, msg, presigs⟩
  · simp only [EnumeratedNetwork.transitionEvent] at hev
    simp only [stepOf, hev, AbstractEpochVote.InterruptWakeOk, hb]
    rcases hc : rt.ctx.interrupt () with pay | _
    · by_cases hv : node.voted.isNone = true
      · have hv' : (interpretNodeHelper codec node).voted.isNone = true := hv
        simp only [hv, hv', ite_true, and_self, hclk]
        rfl
      · have hv' : ¬ (interpretNodeHelper codec node).voted.isNone = true := hv
        simp only [hv, hv', Bool.false_eq_true, ite_false, and_false]
    · simp
  · simp only [EnumeratedNetwork.transitionEvent] at hev
    have ht := htime ltime rfl
    simp only [stepOf, hev, ht, and_true]
    by_cases hv : node.voted.isSome = true
    · have hv' : (interpretNodeHelper codec node).voted.isSome = true := hv
      simp only [hv, ite_true, interpretNodeHelper]
      by_cases h1 : ltime > node.time
      · by_cases h2 : node.sent + node.params.duration0 < ltime
        · simp [h1, h2]
        · simp [h1, h2]
      · by_cases h2 : node.sent + node.params.duration0 < node.time
        · simp [h1, h2]
        · simp [h1, h2]
    · have hv' : ¬ (interpretNodeHelper codec node).voted.isSome = true := hv
      simp only [hv, hv', Bool.false_eq_true, ite_false]
  · have hev' : EnumeratedNetwork.transitionEvent crypto
        (EnumeratedNetwork.Transition.local_ dest rt.ctx
            (.message created src msg presigs)) = rt.evt := hev.symm
    simp only [hev']
    by_cases hC : Counts codec node rt
    · have hvs := hcv.1.mpr hC
      have hvotes := hcv.2 hvs
      obtain ⟨c1, c2, c3, _, c5, c6, c7, _⟩ :=
          count_records crypto codec priv node rt hC hver hsize hrec hcert
      have hsz : ((interpretNodeHelper codec node).votes.insert
          (AbstractEpochVote.countedVote (privateCall crypto codec) priv
            (interpretNodeHelper codec node) atr rt.evt).get!.1
          (AbstractEpochVote.countedVote (privateCall crypto codec) priv
            (interpretNodeHelper codec node) atr rt.evt).get!.2).size =
              (countNode codec node rt).voters.length := by
        rw [hvotes, (interpretVotes_keys codec _).2, c1.2.1]
      simp only [hpriv, hvs, ite_true, hvotes]
      have hsz2 : (interpretVotes codec (countNode codec node rt).votes).size =
          (countNode codec node rt).voters.length := by
        rw [(interpretVotes_keys codec _).2, c1.2.1]
      have hev2 :
          rt.evt = .message msg (EnumeratedNetwork.signMessages crypto presigs src) := by
        rw [hev]; rfl
      have hstep : stepOf codec node rt =
          (if Quorum.superminority node.params.size
              (countNode codec node rt).voters.length = true ∧
              node.voted.isNone = true then
            ({ countNode codec node rt with
               voted := some (rt.ctx.payload ())
               time :=
                   if rt.sys.clock
                   () > node.time then rt.sys.clock () else node.time
               sent :=
                   if rt.sys.clock
                   () > node.time then rt.sys.clock () else node.time },
              some (rt.ctx.payload ()))
          else (countNode codec node rt, none)) := by
        simp only [stepOf, hev2, hC, ite_true]
      rw [hstep, hsz2, hsize, hclk]
      have ev : (interpretNodeHelper codec node).voted = node.voted := rfl
      have et : (interpretNodeHelper codec node).time = node.time := rfl
      rw [ev, et]
      by_cases hq : Quorum.superminority priv.nodes.length
          (countNode codec node rt).voters.length =
          true ∧ node.voted.isNone = true
      · rw [ite_eq_left hq, ite_eq_left hq]
        rfl
      · rw [ite_eq_right hq, ite_eq_right hq]
        show interpretNodeHelper codec (countNode codec node rt) = _
        unfold interpretNodeHelper
        rw [c6, c7]
    · have hvs :
          ¬ (AbstractEpochVote.countedVote (privateCall crypto codec) priv
          (interpretNodeHelper codec node) atr rt.evt).isSome = true :=
            fun h => hC (hcv.1.mp h)
      have hev2 :
          rt.evt = .message msg (EnumeratedNetwork.signMessages crypto presigs src) := by
        rw [hev]; rfl
      simp only [hpriv, hvs, Bool.false_eq_true, ite_false]
      simp only [stepOf, hC, hev2, ite_false]

theorem node_next_local_at {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (cparams : List (Option EpochVoteAPI.Parameters))
    (st : CState) (dest : Nat) (ctx : EpochVoteAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (h1 : InvarHelper crypto addr codec cparams st)
    (hd : dest < st.nodes.length) (hs : st.nodes[dest]!.isSome = true) :
    let tr : CTransition Nonce := .local_ dest ctx l
    let st' := nextSt crypto addr codec st tr
    let ast := aState codec cparams st
    let atr := aTrans crypto addr codec cparams st tr
    st'.nodes.length = st.nodes.length ∧ st'.nodes[dest]!.isSome = true ∧
      interpretNodeHelper codec st'.nodes[dest]!.get! =
        AbstractEpochVote.nextNodeLocal (privateCall crypto codec) crypto codec
          st.nodes.length
          ast atr (interpretNodeHelper codec st.nodes[dest]!.get!) := by
  intro tr st' ast atr
  have hns := nextState_shape (addr := addr) crypto codec st tr
  have hlen := (invar_next crypto (addr := addr) codec cparams st tr h1).2.1
  have hnode := h1.1 dest ⟨hd, hs⟩
  have hver : (stepInput crypto st (.local_ dest ctx l)).sys.verify =
      verifier crypto (Private.mk st.nodes st.sched.signed) := by
    rw [stepInput_local_of crypto (addr := addr) codec st dest ctx l hnode]; rfl
  simp only [NodeInvar] at hnode
  obtain ⟨n1, -, -, -, n5, n6, -, -, -⟩ := hnode
  have hb : atr.base = .local_ dest ctx l := by
    simp [atr, aTrans, NetworkAbstraction.filterTransition, tr]
  have hpriv : ast.extra.priv = Private.mk st.nodes st.sched.signed := rfl
  have hastime : ast.time = st.sched.time := rfl
  refine ⟨hlen, ?_⟩
  by_cases hok : EnumeratedNetwork.TransitionOk st tr
  · simp only [tr, hok, ite_true] at hns
    obtain ⟨hn, _⟩ := hns
    have hstep := stepHandle_is_step crypto (addr := addr) codec st tr ⟨hd, hs⟩ h1.1
    simp only [tr] at hstep
    rw [hstep] at hn
    have hget : st'.nodes[dest]! = some (stepS crypto codec st tr).1 := by
      simp only [st', tr, hn]
      rw [set_get_bang _ _ _ _ hd, ite_eq_left rfl]
    rw [hget]
    refine ⟨rfl, ?_⟩
    simp only [Option.get!_some, stepS, tr]
    have hok' := hok
    simp only [EnumeratedNetwork.TransitionOk] at hok'
    refine stepOf_interp crypto codec (Private.mk st.nodes st.sched.signed) _ _
      ast atr dest l hb
      (by rw [hb]; rfl) rfl hver hpriv n1 (fun ltime hl => ?_) n5 n6
    subst hl; exact hok'.2.2
  · simp only [tr, hok, ite_false] at hns
    obtain ⟨hn, _⟩ := hns
    have hst : st'.nodes = st.nodes := hn
    rw [hst]
    refine ⟨hs, ?_⟩
    have hT : ∃ ltime, l = .timeout ltime ∧ ¬ ltime ≤ st.sched.time := by
      rcases l with _ | ltime | _
      · exact absurd ⟨hd, hs, trivial⟩ hok
      · exact ⟨ltime, rfl, fun h => hok ⟨hd, hs, h⟩⟩
      · exact absurd ⟨hd, hs, trivial⟩ hok
    obtain ⟨ltime, rfl, hlt⟩ := hT
    unfold AbstractEpochVote.nextNodeLocal
    rw [hb]
    simp only [hastime, hlt, and_false, ite_false]

theorem node_next_local {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (cparams : List (Option EpochVoteAPI.Parameters)) (st : CState)
    (tr : CTransition Nonce) (h1 : InvarHelper crypto addr codec cparams st)
    (h2 : match tr with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False) :
    let st' := nextSt crypto addr codec st tr
    let ast := aState codec cparams st
    let atr := aTrans crypto addr codec cparams st tr
    st'.nodes.length = st.nodes.length ∧
    match tr with
    | .local_ dest _ _ =>
      st'.nodes[dest]!.isSome = true ∧
      interpretNodeHelper codec st'.nodes[dest]!.get! =
        AbstractEpochVote.nextNodeLocal (privateCall crypto codec) crypto codec
          st.nodes.length
          ast atr (interpretNodeHelper codec st.nodes[dest]!.get!)
    | .global _ => True := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact h2.elim
  · obtain ⟨hd, hs⟩ := h2
    exact node_next_local_at crypto (addr := addr) codec cparams st dest ctx l h1 hd hs

noncomputable def aNext {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EpochVoteAPI.Message) :
    AbstractEpochVote.State Private →
      AbstractEpochVote.Transition Private Nonce →
      AbstractEpochVote.State Private :=
  ProofBuilder.next AbstractEpochVote.TickOk
    (AbstractEpochVote.nextBase (privateCall crypto codec) crypto codec)
    (AbstractEpochVote.nextNode (privateCall crypto codec) crypto codec)

theorem aState_nodes (codec : Codec.Bytes EpochVoteAPI.Message)
    (cparams : List (Option EpochVoteAPI.Parameters)) (st : CState) :
    (aState codec cparams st).nodes =
      st.nodes.map (Option.map (interpretNodeHelper codec)) := by
  apply List.ext_getElem
  · simp [aState, ProofBuilder.interpretStateExtra, ProofBuilder.interpretNodes]
  · intro i h1 h2
    simp only [aState, ProofBuilder.interpretStateExtra,
      ProofBuilder.interpretNodes, Dafny.Seq.getElem_gen, List.getElem_map]
    split <;> simp_all [interpretNode]

theorem nextNodes_other {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EpochVoteAPI.Message) (st : CState)
    (tr : CTransition Nonce)
    (i : Nat) (hi : ¬ (match tr with
      | .local_ dest _ _ => i = dest ∧ EnumeratedNetwork.TransitionOk st tr
      | .global _ => False)) :
    (nextSt crypto addr codec st tr).nodes[i]? = st.nodes[i]? := by
  have hns := nextState_shape (addr := addr) crypto codec st tr
  rcases tr with g | ⟨dest, ctx, l⟩
  · by_cases hok : EnumeratedNetwork.TransitionOk st (.global g : CTransition Nonce)
    · simp only [hok, ite_true] at hns; rw [hns.1]
    · simp only [hok, ite_false] at hns; rw [hns.1]
  · by_cases hok :
        EnumeratedNetwork.TransitionOk st (.local_ dest ctx l : CTransition Nonce)
    · simp only [hok, ite_true] at hns
      have hne : i ≠ dest := fun h => hi ⟨h, hok⟩
      rw [hns.1, List.getElem?_set_ne (Ne.symm hne)]
    · simp only [hok, ite_false] at hns; rw [hns.1]

theorem nodes_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (cparams : List (Option EpochVoteAPI.Parameters)) (st : CState)
    (tr : CTransition Nonce) (h : InvarHelper crypto addr codec cparams st) :
    let st' := nextSt crypto addr codec st tr
    (aState codec cparams st').nodes =
      (aNext crypto codec (aState codec cparams st)
          (aTrans crypto addr codec cparams st tr)).nodes := by
  intro st'
  simp only [st']
  have hlen := (invar_next (addr := addr) crypto codec cparams st tr h).2.1
  rcases tr with g | ⟨dest, ctx, l⟩
  · have hb : (aTrans crypto addr codec cparams st (.global g)).base =
        NetworkAbstraction.filterTransition st (.global g) := rfl
    have hsame : st'.nodes = st.nodes := by
      apply List.ext_getElem? ; intro i
      exact nextNodes_other crypto (addr := addr) codec st (.global g) i (by simp)
    simp only [aNext, ProofBuilder.next]
    split_ifs
    · rw [aState_nodes, aState_nodes, hsame]
    · rw [hb]
      unfold NetworkAbstraction.filterTransition
      split_ifs
      · rw [aState_nodes, aState_nodes, hsame]
      · cases g <;> simp only <;> rw [aState_nodes, aState_nodes, hsame]
  · have hb : (aTrans crypto addr codec cparams st (.local_ dest ctx l)).base =
        .local_ dest ctx l := by
      simp [aTrans, NetworkAbstraction.filterTransition]
    simp only [aNext, ProofBuilder.next, hb]
    simp only [Bool.false_eq_true, false_and, ite_false]
    rw [aState_nodes]
    apply List.ext_getElem
    · simp [ProofBuilder.nextNodes, aState_nodes, hlen]
    · intro i h1 h2
      simp only [List.getElem_map, ProofBuilder.nextNodes,
          Dafny.Seq.getElem_gen]
      have hlen2 : i < st.nodes.length := by simpa [hlen] using h1
      have hm : (aState codec cparams
          st).nodes[i]'(by simpa [aState_nodes] using hlen2) =
          st.nodes[i].map (interpretNodeHelper codec) := by
        simp [aState_nodes]
      by_cases hv : i = dest ∧ st.nodes[dest]!.isSome = true
      · obtain ⟨rfl, hs⟩ := hv
        obtain ⟨_, hs', hnl⟩ :=
            node_next_local_at crypto (addr := addr) codec cparams st i ctx l h hlen2 hs
        rw [List.getElem!_eq_getElem _ _ hlen2] at hs
        rw [List.getElem!_eq_getElem _ _ (by simpa [hlen] using hlen2)]
            at hs' hnl
        rw [List.getElem!_eq_getElem _ _ hlen2] at hnl
        simp only [Fin.getElem_fin]
        rw [hm]
        obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
        obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.mp hs'
        rw [hn'] at hnl ⊢
        rw [hn] at hnl ⊢
        simp only [Option.get!_some] at hnl
        simp only [Option.map_some, AbstractEpochVote.nextNode, hb, ite_true]
        rw [hnl, aState_nodes, List.length_map]
      · have ho := nextNodes_other (addr := addr) crypto codec st (.local_ dest ctx l) i (by
          rintro ⟨rfl, hok⟩
          exact hv ⟨rfl, hok.2.1⟩)
        simp only [Fin.getElem_fin]
        rw [hm]
        have h1' :
            i < (nextSt crypto addr codec st (.local_ dest ctx l)).nodes.length := by
          rw [hlen]; exact hlen2
        rw [List.getElem?_eq_getElem h1', List.getElem?_eq_getElem hlen2] at ho
        simp only [Option.some.injEq] at ho
        rw [ho]
        rcases hn : st.nodes[i] with _ | n
        · rfl
        · simp only [Option.map_some, AbstractEpochVote.nextNode, hb]
          split_ifs with he
          · subst he
            exact absurd
                ⟨rfl, by rw [List.getElem!_eq_getElem _ _ hlen2, hn]; rfl⟩ hv
          · rfl

theorem verifyCertificate_mono_gen (cp cp' : EpochVoteAPI.CheckPayloadQ)
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (v v' : Verifier) (size : NodeID)
    (cert : EpochVoteImplementation.Certificate)
    (h1 : ∀ a b c, v a b c () = true → v' a b c () = true)
    (h2 : ∀ pay, cp pay () = true → cp' pay () = true)
    (h : EpochVoteImplementation.verifyCertificate cp codec v size
        cert () = true) :
    EpochVoteImplementation.verifyCertificate cp' codec v' size cert () =
      true := by
  unfold EpochVoteImplementation.verifyCertificate at h ⊢
  split at h
  · exact absurd h (by simp [RuntimeLibrary.futureFalse])
  · next hq =>
    rw [ite_eq_right hq]
    simp only [EpochVoteImplementation.allHold, Dafny.Seq.length_gen,
      Dafny.Seq.getElem_gen, decide_eq_true_eq] at h ⊢
    intro i hi
    have hh := h i hi
    revert hh
    obtain ⟨src, rec_⟩ := cert.voters[i]
    simp only
    split
    · exact id
    · rcases hr : codec.dec rec_.raw with _ | ⟨pay | _⟩
      · exact id
      · simp only [Bool.and_eq_true]
        exact fun ⟨a, b⟩ => ⟨h1 _ _ _ a, h2 _ b⟩
      · exact id

theorem check_mono' {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EpochVoteAPI.Message) (priv : Private)
    (priv' : Private) (h : PrivLe priv priv') :
    AbstractEpochVote.CheckMonotonic (privateCall crypto codec) priv priv' := by
  refine ⟨fun cp pf hc => ?_, fun pf _ => rfl⟩
  obtain ⟨hc1, hc2⟩ := hc
  refine ⟨hc1, ?_⟩
  rw [h.1]
  exact verifyCertificate_mono_gen cp cp codec _ _ _ _
    (fun a b c hv => verifier_mono crypto priv priv' a b c h hv)
      (fun _ x => x) hc2

theorem extra_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (cparams : List (Option EpochVoteAPI.Parameters)) (st : CState)
    (tr : CTransition Nonce) (h : InvarHelper crypto addr codec cparams st) :
    let st' := nextSt crypto addr codec st tr
    (aState codec cparams st').extra =
      (aNext crypto codec (aState codec cparams st)
          (aTrans crypto addr codec cparams st tr)).extra := by
  intro st'
  simp only [st']
  obtain ⟨_, _, _, _, _, hip, hle, _, _⟩ :=
      invar_next crypto (addr := addr) codec cparams st tr h
  have hns := nextState_shape (addr := addr) crypto codec st tr
  obtain ⟨_, _, _, s4, _⟩ := schedHandle_facts st.sched tr
  rcases tr with g | ⟨dest, ctx, l⟩
  · have hsame : (nextSt crypto addr codec st (.global g)).nodes = st.nodes ∧
        (nextSt crypto addr codec st (.global g)).sched.signed =
          st.sched.signed := by
      by_cases hok : EnumeratedNetwork.TransitionOk st (.global g : CTransition Nonce)
      · simp only [hok, ite_true] at hns
        rw [hns.1, hns.2]; cases g <;> simp
      · simp only [hok, ite_false] at hns
        rw [hns.1, hns.2]; simp
    have hx :
        (aState codec cparams (nextSt crypto addr codec st (.global g))).extra =
        (aState codec cparams st).extra := by
      simp only [aState, ProofBuilder.interpretStateExtra, interpretExtra,
          hsame.1, hsame.2]
    rw [hx]
    simp only [aNext, ProofBuilder.next]
    split_ifs
    · rfl
    · simp only [aTrans, NetworkAbstraction.filterTransition]
      split_ifs
      · rfl
      · cases g <;> simp [AbstractEpochVote.nextBase_old, aState,
          ProofBuilder.interpretStateExtra, interpretExtra]
  · have hb : (aTrans crypto addr codec cparams st (.local_ dest ctx l)).base =
        .local_ dest ctx l := by
      simp [aTrans, NetworkAbstraction.filterTransition]
    simp only [aNext, ProofBuilder.next, hb, Bool.false_eq_true,
        false_and, ite_false]
    simp only [AbstractEpochVote.nextBase_old, hb]
    obtain ⟨a1, a2, a3⟩ := a_nodeAt codec cparams st dest
    by_cases hv : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
    · have hv' : dest < (aState codec cparams st).nodes.length ∧
          (aState codec cparams st).nodes[dest]!.isSome = true := by
        rw [a1, a2 hv.1]; exact hv
      rw [ite_eq_right (not_not.mpr hv')]
      unfold AbstractEpochVote.nextExtra
      have hmono : AbstractEpochVote.CheckMonotonic (privateCall crypto codec)
          (aState codec cparams st).extra.priv
          (aTrans crypto addr codec cparams st (.local_ dest ctx l)).abs.priv :=
            check_mono' crypto codec _ _ hle
      rw [ite_eq_left_of_eq_true _ _ (eq_true hmono)]
      simp only [aState, ProofBuilder.interpretStateExtra,
        interpretExtra, aTrans, interpretTransition, hip]
    · rw [ite_eq_left
          (by intro h'; exact hv (by rw [a1, a2 h'.1] at h'; exact h'))]
      have hok :
          ¬ EnumeratedNetwork.TransitionOk st (.local_ dest ctx l : CTransition Nonce) :=
        fun h' => hv ⟨h'.1, h'.2.1⟩
      simp only [hok, ite_false] at hns
      obtain ⟨hn, hs⟩ := hns
      have hsig : (nextSt crypto addr codec st (.local_ dest ctx l)).sched.signed =
          st.sched.signed := by
        rw [hs]; rcases l with _ | _ | _
        · rfl
        · exact s4
        · exact s4
      simp only [aState, ProofBuilder.interpretStateExtra,
          interpretExtra, hn, hsig]

def VoterFacts (checkPayload : EpochVoteAPI.CheckPayloadQ)
    (codec : Codec.Bytes EpochVoteAPI.Message) (v : Verifier)
    (size : NodeID) (src : NodeID)
    (rec_ : EpochVoteImplementation.Record) : Prop :=
  src < size ∧
  match codec.dec rec_.raw with
  | some (.rawVote pay) =>
    v src rec_.raw rec_.sig () = true ∧
    checkPayload pay () = true
  | _ => False

theorem allHold_at (fs : List Future) (i : Nat)
    (h1 : EpochVoteImplementation.allHold fs () = true) (h2 : i < fs.length) :
    fs[i] () = true := by
  simp only [EpochVoteImplementation.allHold, decide_eq_true_eq] at h1
  exact h1 i h2

theorem verifyCertificate_shape (checkPayload : EpochVoteAPI.CheckPayloadQ)
    (codec : Codec.Bytes EpochVoteAPI.Message) (v : Verifier)
    (size : NodeID) (cert : EpochVoteImplementation.Certificate) :
    (EpochVoteImplementation.verifyCertificate checkPayload codec v size
      cert () = true ↔ (Quorum.supermajority size
        (EpochVoteImplementation.voterIDs cert.voters).card = true ∧
        ∀ i : Nat, i < cert.voters.length →
          VoterFacts checkPayload codec v size cert.voters[i]!.1
            cert.voters[i]!.2)) := by
  unfold EpochVoteImplementation.verifyCertificate
  by_cases hq : Quorum.supermajority size
      (EpochVoteImplementation.voterIDs cert.voters).card = true
  · simp only [hq, Bool.not_true, Bool.false_eq_true, ite_false, true_and,
      EpochVoteImplementation.allHold, Dafny.Seq.length_gen,
        Dafny.Seq.getElem_gen,
      decide_eq_true_eq]
    apply forall_congr'; intro i
    apply forall_congr'; intro hi
    rw [List.getElem!_eq_getElem _ _ hi]
    simp only [Fin.getElem_fin]
    obtain ⟨src, rec_⟩ := cert.voters[i]
    simp only [VoterFacts]
    by_cases hs : src ≥ size
    · simp [hs, RuntimeLibrary.futureFalse]
    · simp only [hs, ite_false]
      rcases hr : codec.dec rec_.raw with _ | ⟨pay | _⟩
      · simp [RuntimeLibrary.futureFalse]
      · simp only [Bool.and_eq_true]; constructor
        · intro h; exact ⟨Nat.lt_of_not_le hs, h⟩
        · intro h; exact h.2
      · simp [RuntimeLibrary.futureFalse]
  · simp [hq, RuntimeLibrary.futureFalse]

theorem records_well_formed {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EpochVoteAPI.Message) (priv : Private)
    (node : EpochVoteImplementation.Node)
    (h : RecordsInvar crypto codec priv node) :
    CertificateRecordsWellFormed codec node.voters := by
  intro i hi
  exact (h.2.2.2 i hi).2.1

theorem honest_record_authentic {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EpochVoteAPI.Message) (st : CState)
    (src : NodeID) (raw : Runtime.Message) (sig : Signature)
    (h1 : SignedInvar codec st) (h2 : Codec.Invertible codec)
    (h3 : src < st.nodes.length ∧ st.nodes[src]!.isSome = true)
    (h4 : verifier crypto (Private.mk st.nodes st.sched.signed) src raw
        sig () = true) : st.nodes[src]!.get!.voted.isSome = true ∧
    raw = voteRaw codec st.nodes[src]!.get!.voted.get! ∧
    payloadOf codec raw = st.nodes[src]!.get!.voted.get! ∧
    (src ∈ castOf st.nodes ∧ (castOf st.nodes).get! src =
        st.nodes[src]!.get!.voted.get!) := by
  have hh : (EnumeratedNetwork.honestNodes st.nodes)[src]! = true := by
    rw [List.getElem!_eq_getElem _ _
        (by rw [← EnumeratedNetwork.honestNodes_spec]; exact h3.1)]
    simp only [EnumeratedNetwork.honestNodes, List.getElem_map]
    rw [← List.getElem!_eq_getElem _ _ h3.1]; exact h3.2
  simp only [verifier, EnumeratedNetwork.nodeVerify_eq_true_iff, EnumeratedNetwork.verify,
    decide_eq_true_eq] at h4
  have henv := h4.2.2 ⟨by rw [← EnumeratedNetwork.honestNodes_spec]; exact h3.1, hh⟩
  obtain ⟨hv, hraw⟩ := h1 ⟨src, raw⟩ ⟨henv, h3.1, h3.2⟩
  simp only at hv hraw
  refine ⟨hv, hraw, ?_, ?_⟩
  · rw [hraw]; simp only [payloadOf, voteRaw, decodes codec _ h2]
  · have hc : src ∈ (Finset.range st.nodes.length).filter (fun id =>
        st.nodes[id]!.isSome = true ∧
            st.nodes[id]!.get!.voted.isSome = true) := by
      simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨h3.1, h3.2, hv⟩
    refine ⟨by simp only [castOf, Dafny.Map.mem_ofFinset]; exact hc, ?_⟩
    simp only [castOf, Dafny.Map.get!, Dafny.Map.get?_ofFinset, hc, ite_true,
        Option.get!_some]

theorem recordsOf_len (codec : Codec.Bytes EpochVoteAPI.Message)
    (voters : List (NodeID × EpochVoteImplementation.Record)) :
    (recordsOf codec voters).length = voters.length := by
  simp [recordsOf]

theorem recordsOf_at (codec : Codec.Bytes EpochVoteAPI.Message)
    (voters : List (NodeID × EpochVoteImplementation.Record)) (i : Nat)
    (h : i < voters.length) : (recordsOf codec voters)[i]! =
      (voters[i]!.1, payloadOf codec voters[i]!.2.raw) := by
  rw [recordsOf, Dafny.Seq.getElem!_gen _ _ _ h,
      List.getElem!_eq_getElem _ _ h]; rfl

theorem voters_recordsOf (codec : Codec.Bytes EpochVoteAPI.Message)
    (voters : List (NodeID × EpochVoteImplementation.Record)) :
    AbstractEpochVote.voters (recordsOf codec voters) =
      EpochVoteImplementation.voterIDs voters := by
  simp only [AbstractEpochVote.voters, EpochVoteImplementation.voterIDs,
    Dafny.Set.ofFn, recordsOf_len]
  apply Finset.image_congr
  intro i hi
  simp only [Finset.coe_range, Set.mem_Iio] at hi
  simp only [recordsOf_at codec voters i hi]

theorem aState_extra (codec : Codec.Bytes EpochVoteAPI.Message)
    (cparams : List (Option EpochVoteAPI.Parameters)) (st : CState) :
    (aState codec cparams st).extra.priv = Private.mk st.nodes st.sched.signed ∧
    (aState codec cparams st).extra.params = interpretParams st.nodes :=
  ⟨rfl, rfl⟩

theorem castOf_aState (codec : Codec.Bytes EpochVoteAPI.Message)
    (cparams : List (Option EpochVoteAPI.Parameters)) (st : CState) :
    AbstractEpochVote.castOf (aState codec cparams st).nodes = castOf st.nodes := by
  ext k
  obtain ⟨a1, a2, a3⟩ := a_nodeAt codec cparams st k
  rw [AbstractEpochVote.castOf_get?, a1]
  simp only [castOf, Dafny.Map.get?_ofFinset, Finset.mem_filter, Finset.mem_range]
  by_cases hk : k < st.nodes.length
  · rw [a2 hk]
    by_cases hs : st.nodes[k]!.isSome = true
    · rw [a3 ⟨hk, hs⟩]; rfl
    · simp only [hs, Bool.false_eq_true, false_and, and_false, ite_false]
  · simp only [hk, false_and, ite_false]

theorem checkAt_ok_aux {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EpochVoteAPI.Message) (priv : Private)
    (node : EpochVoteImplementation.Node)
    (input : NodeRuntime.QueryInput LazySignature)
    (cp : EpochVoteAPI.CheckPayloadQ) (pf : ViewProof)
    (h1 : node.params.size = priv.nodes.length)
    (h2 : input.sys.verify = verifier crypto priv) :
    (EpochVoteImplementation.checkReceivedMessage codec node input
      cp pf () = true ↔ CheckAt crypto codec priv cp pf) := by
  simp only [EpochVoteImplementation.checkReceivedMessage,
    EpochVoteImplementation.checkReceivedMessageHelper, CheckAt, h1, h2]
  cases EpochVoteImplementation.decodeCertificate codec pf with
  | none => simp [RuntimeLibrary.futureFalse]
  | some c => simp

theorem certificateAt_ok_aux {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EpochVoteAPI.Message) (priv : Private)
    (id : NodeID) (node : EpochVoteImplementation.Node)
    (input : NodeRuntime.QueryInput LazySignature)
    (cp : EpochVoteAPI.CheckPayloadQ)
    (h1 : id < priv.nodes.length ∧ priv.nodes[id]! = some node)
    (h2 : node.params.size = priv.nodes.length)
    (h3 : input.sys.verify = verifier crypto priv) :
    EpochVoteImplementation.nowCertificateHelper codec node input cp () =
      (match input.evt with
       | .message msg sigs => certificateAt crypto codec priv cp id msg sigs
       | _ => none) := by
  unfold EpochVoteImplementation.nowCertificateHelper
  rcases input with ⟨sys, evt⟩
  simp only at h3 ⊢
  cases evt with
  | message emsg esigs =>
    simp only [certificateAt, h1.2, Option.isSome_some, Option.get!_some,
      h1.1, and_self, not_true_eq_false, ite_false, h2, h3]
    rcases codec.dec emsg with _ | ⟨_ | ⟨src, raw⟩⟩
    · rfl
    · rfl
    · simp only
      rcases codec.dec raw with _ | ⟨pay | _⟩
      · rfl
      · simp only [List.length_append, List.length_singleton]
        by_cases hc :
            (src ∉ node.votes ∧ src < priv.nodes.length ∧ esigs.length = 1)
        · rw [ite_eq_left_iff.mpr (fun h => absurd hc h)]
          simp only [hc, true_and, Bool.and_eq_true]
          by_cases hd : (verifier crypto priv src raw esigs[0]! () = true ∧
              cp pay () = true ∧
              Quorum.supermajority priv.nodes.length (node.voters.length + 1) =
                true ∧
              node.cert.isNone = true)
          · simp only [hd, and_self, ite_true]; simp
          · rw [ite_eq_right_iff.mpr
                (fun h => absurd ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩ hd)]
            simp only [hd, and_false, ite_false]
        · simp only [hc, ite_false]
          rw [ite_eq_right_iff.mpr (fun h => absurd ⟨h.1, h.2.1, h.2.2.1⟩ hc)]
          rfl
      · rfl
  | _ => rfl

theorem checkSecureAt_ok {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (cparams : List (Option EpochVoteAPI.Parameters)) (st : CState)
    (node : EpochVoteImplementation.Node)
    (input : NodeRuntime.QueryInput LazySignature)
    (cp : EpochVoteAPI.CheckPayloadQ) (pf : ViewProof)
    (h1 : InvarHelper crypto addr codec cparams st) (h2 : Codec.Invertible codec)
    (h3 : node.params.size = st.nodes.length)
    (h4 : input.sys.verify = verifier crypto
        (Private.mk st.nodes st.sched.signed))
    (h5 : EpochVoteImplementation.checkReceivedMessage codec node input cp
        pf () = true) :
    AbstractEpochVote.CheckSecureAt (privateCall crypto codec)
    (aState codec cparams st) cp pf := by
  have hc := (checkAt_ok_aux crypto codec _ node input cp pf h3 h4).mp h5
  obtain ⟨hs, hv⟩ := hc
  obtain ⟨c, hcd⟩ := Option.isSome_iff_exists.mp hs
  rw [hcd, Option.get!_some] at hv
  have hv' := (verifyCertificate_shape cp codec _ _ c).mp hv
  have hlen := (a_nodeAt codec cparams st 0).1
  have hrec :
      (privateCall crypto codec).records (aState codec cparams st).extra.priv
      pf = some (recordsOf codec c.voters) := by
    simp only [privateCall, records, recordsAt, hcd]
  simp only [AbstractEpochVote.CheckSecureAt, hrec, Option.isSome_some,
    Option.get!_some, true_and, voters_recordsOf, recordsOf_len, hlen]
  refine ⟨hv'.1, fun i hi => ?_,
    (AbstractEpochVote.recordsAuthentic_iff _ _).2 fun i ⟨hi, hs1, hs2⟩ => ?_⟩
  · rw [recordsOf_at codec _ i hi]
    have hf := hv'.2 i hi
    simp only [VoterFacts] at hf
    obtain ⟨hf1, hf2⟩ := hf
    refine ⟨hf1, ?_⟩
    simp only [payloadOf]
    revert hf2
    rcases codec.dec c.voters[i]!.2.raw with _ | ⟨pay | _⟩
    · simp
    · exact fun h => h.2
    · simp
  · rw [recordsOf_len] at hi
    rw [recordsOf_at codec _ i hi] at hs1 hs2 ⊢
    simp only at hs1 hs2 ⊢
    rw [hlen] at hs1
    have hs2' := (a_nodeAt codec cparams st _).2.1 hs1
    rw [hs2'] at hs2
    have hf := hv'.2 i hi
    simp only [VoterFacts] at hf
    obtain ⟨_, hf2⟩ := hf
    have hver :
        verifier crypto (Private.mk st.nodes st.sched.signed) c.voters[i]!.1
        c.voters[i]!.2.raw c.voters[i]!.2.sig () = true := by
      revert hf2
      rcases codec.dec c.voters[i]!.2.raw with _ | ⟨pay | _⟩
      · simp
      · exact fun h => h.1
      · simp
    obtain ⟨_, _, hp, hc1, hc2⟩ :=
      honest_record_authentic crypto codec st _ _ _ h1.2.1 h2 ⟨hs1, hs2⟩ hver
    rw [castOf_aState]
    exact ⟨hc1, by rw [hc2, hp]⟩

theorem checkSecure_ok {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (cparams : List (Option EpochVoteAPI.Parameters)) (st : CState)
    (node : EpochVoteImplementation.Node)
    (input : NodeRuntime.QueryInput LazySignature)
    (h1 : InvarHelper crypto addr codec cparams st) (h2 : Codec.Invertible codec)
    (h3 : node.params.size = st.nodes.length)
    (h4 : input.sys.verify = verifier crypto
        (Private.mk st.nodes st.sched.signed)) :
    AbstractEpochVote.CheckSecure (privateCall crypto codec)
      (aState codec cparams st)
      (EpochVoteImplementation.checkReceivedMessage codec node input) := by
  intro cp pf h
  exact checkSecureAt_ok crypto (addr := addr) codec cparams st node input cp pf h1 h2 h3 h4 h

def QueryVote (codec : Codec.Bytes EpochVoteAPI.Message)
    (node : EpochVoteImplementation.Node)
    (input : NodeRuntime.QueryInput LazySignature)
    (cp : EpochVoteAPI.CheckPayloadQ) : Prop :=
  match input.evt with
  | .message emsg esigs =>
    match codec.dec emsg with
    | some (.vote src raw) =>
      src ∉ node.votes ∧
      src < node.params.size ∧
      esigs.length = 1 ∧
      match codec.dec raw with
      | some (.rawVote pay) =>
        input.sys.verify src raw esigs[0]! () = true ∧
        cp pay () = true
      | _ => False
    | _ => False
  | _ => False

theorem queryVote_is_voteAt {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EpochVoteAPI.Message) (st : CState)
    (node : EpochVoteImplementation.Node)
    (input : NodeRuntime.QueryInput LazySignature)
    (cp : EpochVoteAPI.CheckPayloadQ) (h1 : node.params.size = st.nodes.length)
    (h2 : input.sys.verify = verifier crypto
        (Private.mk st.nodes st.sched.signed)) :
    ((match input.evt with | .message _ _ => False | _ => True) →
      ¬ QueryVote codec node input cp) ∧
    (match input.evt with
     | .message msg sigs =>
       let v :=
           voteAt crypto codec (Private.mk st.nodes st.sched.signed) msg sigs
       (QueryVote codec node input cp ↔
         v.isSome = true ∧ v.get!.1 ∉ node.votes ∧ cp v.get!.2 () = true)
     | _ => True) ∧
    (QueryVote codec node input cp →
      match input.evt with
      | .message msg sigs =>
        match codec.dec msg with
        | some (.vote src raw) =>
          match codec.dec raw with
          | some (.rawVote pay) =>
            voteAt crypto codec (Private.mk st.nodes st.sched.signed) msg sigs =
                some (src, pay)
          | _ => True
        | _ => True
      | _ => True) := by
  rcases input with ⟨sys, evt⟩
  simp only at h2
  cases evt with
  | message msg sigs =>
    simp only [QueryVote, voteAt, h1, h2, IsEmpty.forall_iff, true_and]
    rcases codec.dec msg with _ | ⟨_ | ⟨src, raw⟩⟩
    · simp
    · simp
    · simp only
      rcases codec.dec raw with _ | ⟨pay | _⟩
      · simp
      · simp only
        by_cases hc : src ≥ st.nodes.length ∨ sigs.length ≠ 1
        · simp only [hc, ite_true, Option.isSome_none, Bool.false_eq_true,
              false_and, iff_false]
          refine ⟨fun h => ?_, fun h => ?_⟩
          · rcases hc with hc | hc
            · exact absurd h.2.1 (Nat.not_lt_of_le hc)
            · exact hc h.2.2.1
          · rcases hc with hc | hc
            · exact absurd h.2.1 (Nat.not_lt_of_le hc)
            · exact (hc h.2.2.1).elim
        · simp only [hc, ite_false]
          have hc1 : src < st.nodes.length := by
            by_contra h; exact hc (Or.inl (Nat.le_of_not_lt h))
          have hc2 : sigs.length = 1 := by by_contra h; exact hc (Or.inr h)
          by_cases hv :
              verifier crypto (Private.mk st.nodes st.sched.signed) src raw
              sigs[0]! () = true
          · simp only [hv, ite_true, Option.isSome_some, Option.get!_some,
                hc1, hc2, true_and]
            exact fun _ => trivial
          · simp only [hv, ite_false, Option.isSome_none, Bool.false_eq_true,
              false_and, and_false, hc1, hc2, true_and]
            exact fun h => h.elim
      · simp
  | _ => simp [QueryVote]

theorem interpretVotes_get (codec : Codec.Bytes EpochVoteAPI.Message)
    (votes : Dafny.Map NodeID EpochVoteImplementation.Record)
    (k : NodeID) (h : k ∈ votes) : (interpretVotes codec votes).get! k =
      payloadOf codec (votes.get! k).raw := by
  obtain ⟨r, hr⟩ :=
      Option.isSome_iff_exists.mp ((Dafny.Map.mem_iff_get?_isSome _ _).mp h)
  simp only [interpretVotes, Dafny.Map.get!, Dafny.Map.get?_mapValues, hr,
    Option.map_some, Option.get!_some]

theorem new_cert_checks {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (priv : Private) (node : EpochVoteImplementation.Node)
    (src : NodeID) (raw pay : Runtime.Message) (sig : Signature)
    (cp : EpochVoteAPI.CheckPayloadQ)
    (hri : RecordsInvar crypto codec priv node)
    (hraw : codec.dec raw = some (.rawVote pay))
    (hsrc : src ∉ node.votes) (hlt : src < priv.nodes.length)
    (hv : verifier crypto priv src raw sig () = true) (hcp : cp pay () = true)
    (hq : Quorum.supermajority priv.nodes.length (node.voters.length + 1) =
        true)
    (hall : ∀ k, k ∈ node.votes → cp (payloadOf codec (node.votes.get! k).raw)
        () = true) :
    CheckAt crypto codec priv cp (EpochVoteImplementation.encodeCertificate
        { voters := node.voters ++ [(src, { raw := raw, sig := sig })] }) := by
  have hwf : CertificateRecordsWellFormed codec
      (node.voters ++ [(src, { raw := raw, sig := sig })]) := by
    intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hi' : i < node.voters.length
    · rw [get_bang_append_left _ _ _ hi']
      exact records_well_formed crypto codec priv node hri i hi'
    · have : i = node.voters.length := by omega
      subst this
      rw [get_bang_append_single]; simp only [hraw]
  have hdec := certificate_encoding_invertible codec _ hwf
  refine ⟨by rw [hdec]; rfl, ?_⟩
  rw [hdec, Option.get!_some]
  apply (verifyCertificate_shape cp codec _ _ _).mpr
  refine ⟨?_, fun i hi => ?_⟩
  · rw [voterIDs_append, hri.1]
    simp only
    rw [Finset.card_union_of_disjoint (by simpa using hsrc),
      Finset.card_singleton, ← Dafny.Map.size_eq_card_keys, ← hri.2.1]
    exact hq
  · simp only [List.length_append, List.length_singleton] at hi
    by_cases hi' : i < node.voters.length
    · rw [get_bang_append_left _ _ _ hi']
      obtain ⟨r1, r2, r3⟩ := hri.2.2.2 i hi'
      obtain ⟨hm, hg⟩ := hri.2.2.1 i hi'
      have hc := hall _ hm
      rw [hg] at hc
      refine ⟨r1, ?_⟩
      revert r2 hc
      simp only [payloadOf]
      rcases codec.dec node.voters[i]!.2.raw with _ | ⟨p | _⟩
      · simp
      · exact fun _ hc => ⟨r3, hc⟩
      · simp
    · have : i = node.voters.length := by omega
      subst this
      rw [get_bang_append_single]
      exact ⟨hlt, by simp only [hraw]; exact ⟨hv, hcp⟩⟩

theorem nowCertificate_ok {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (cparams : List (Option EpochVoteAPI.Parameters)) (st : CState)
    (id : NodeID) (evt : Event) (input : NodeRuntime.QueryInput LazySignature)
    (cp : EpochVoteAPI.CheckPayloadQ) (h1 : InvarHelper crypto addr codec cparams st)
    (h2 : Codec.Invertible codec)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h4 : input.sys.verify = verifier crypto
        (Private.mk st.nodes st.sched.signed)) (h5 : input.evt = evt) :
    let node := st.nodes[id]!.get!
    AbstractEpochVote.NowCertificateOkAt codec (privateCall crypto codec)
      (aState codec cparams st) id evt (interpretNodeHelper codec node) cp
      (EpochVoteImplementation.nowCertificateHelper codec node
          input cp ()) := by
  have _ := h2
  intro node
  have hn : NodeInvar crypto addr codec st node id := h1.1 id h3
  have hsome : st.nodes[id]! = some node := opt_some_get_bang h3.2
  have hA :=
    certificateAt_ok_aux crypto codec (Private.mk st.nodes st.sched.signed)
    id node input cp ⟨h3.1, hsome⟩ hn.1 h4
  rw [h5] at hA
  have hri := hn.2.2.2.2.1
  have hmem : ∀ k, k ∈ (interpretNodeHelper codec node).votes ↔
      k ∈ node.votes := by
    intro k
    simp only [interpretNodeHelper, interpretVotes, Dafny.Map.mem_mapValues]
  have hsz : (interpretNodeHelper codec node).votes.size =
      node.voters.length := by
    rw [hri.2.1]; exact (interpretVotes_keys codec node.votes).2
  have hlen := (a_nodeAt codec cparams st 0).1
  simp only [AbstractEpochVote.NowCertificateOkAt, hA,
      (aState_extra codec cparams st).1, hlen]
  cases evt with
  | message msg sigs =>
    simp only [privateCall, vote, true_and]
    simp only [certificateAt, hsome, Option.isSome_some, Option.get!_some,
      h3.1, and_self, not_true_eq_false, ite_false, voteAt]
    rcases codec.dec msg with _ | ⟨_ | ⟨src, raw⟩⟩
    · simp
    · simp
    · simp only
      rcases hraw : codec.dec raw with _ | ⟨pay | _⟩
      · simp
      · simp only [hsz, hmem]
        rw [interpret_cert codec node _ hri.2.1 hn.2.2.2.2.2.1]
        by_cases hg : src ≥ st.nodes.length ∨ sigs.length ≠ 1
        · have hC :
              ¬ (src ∉ node.votes ∧ src < st.nodes.length ∧ sigs.length = 1 ∧
              verifier crypto (Private.mk st.nodes st.sched.signed) src raw
                sigs[0]! () = true ∧
              cp pay () = true ∧
              Quorum.supermajority st.nodes.length (node.voters.length + 1) =
                true ∧
              node.cert.isNone = true) := by
            rintro ⟨_, a, b, _⟩
            rcases hg with hg | hg
            · exact absurd a (Nat.not_lt_of_le hg)
            · exact hg b
          simp only [hC, hg, ite_true, ite_false, Option.isSome_none,
            Bool.false_eq_true,
            false_and, and_false, IsEmpty.forall_iff, and_self]
        · have hc1 : src < st.nodes.length := by
            by_contra h; exact hg (Or.inl (Nat.le_of_not_lt h))
          have hc2 : sigs.length = 1 := by by_contra h; exact hg (Or.inr h)
          simp only [hg, ite_false]
          by_cases hv :
              verifier crypto (Private.mk st.nodes st.sched.signed) src raw
              sigs[0]! () = true
          · simp only [hv, ite_true, Option.isSome_some, Option.get!_some,
                hc1, hc2, true_and]
            by_cases hC : src ∉ node.votes ∧ cp pay () = true ∧
                Quorum.supermajority st.nodes.length (node.voters.length + 1) =
                  true ∧
                node.cert.isNone = true
            · rw [ite_eq_left_iff.mpr (fun h => absurd hC h)]
              simp only [Option.isSome_some, Option.get!_some, true_and]
              refine ⟨iff_of_true trivial ⟨?_, hC.1, hC.2.1, hC.2.2.1⟩,
                  fun hall => ?_⟩
              · intro h; have := hC.2.2.2; simp_all
              · refine new_cert_checks crypto codec _ node src raw pay sigs[0]!
                  cp hri hraw hC.1 hc1 hv hC.2.1 hC.2.2.1 (fun k hk => ?_)
                have := hall k hk
                rwa
                  [show (interpretNodeHelper codec node).votes = interpretVotes
                    codec node.votes
                  from rfl, interpretVotes_get codec _ k hk] at this
            · have hC' : ¬ (src ∉ node.votes ∧ cp pay () = true ∧
                  Quorum.supermajority st.nodes.length
                    (node.voters.length + 1) = true ∧
                  node.cert.isNone = true) := hC
              rw [ite_eq_right_iff.mpr (fun h => absurd h hC')]
              simp only [Option.isSome_none, Bool.false_eq_true, false_and,
                IsEmpty.forall_iff, and_true, false_iff]
              rintro ⟨a, b, c, d⟩
              exact hC ⟨b, c, d, by simpa using a⟩
          · simp only [hv, ite_false, Option.isSome_none, Bool.false_eq_true,
              false_and, and_false, IsEmpty.forall_iff, and_self]
      · simp
  | _ => simp

theorem checkAt_ok {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EpochVoteAPI.Message) (priv : Private)
    (node : EpochVoteImplementation.Node)
    (input : NodeRuntime.QueryInput LazySignature)
    (cp : EpochVoteAPI.CheckPayloadQ) (pf : ViewProof)
    (h1 : node.params.size = priv.nodes.length)
    (h2 : input.sys.verify = verifier crypto priv) :
    (EpochVoteImplementation.checkReceivedMessage codec node input
      cp pf () = true ↔ CheckAt crypto codec priv cp pf) :=
  checkAt_ok_aux crypto codec priv node input cp pf h1 h2

theorem check_in_payload {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EpochVoteAPI.Message) (priv : Private) :
    AbstractEpochVote.CheckMonotonicInPayload
      (privateCall crypto codec) priv := by
  rintro cp cp' pf ⟨⟨hc1, hc2⟩, hcp⟩
  exact ⟨hc1, verifyCertificate_mono_gen cp cp' codec _ _ _ _
      (fun _ _ _ x => x) hcp hc2⟩

theorem gen_snd {A B : Type} (l : List (A × B)) :
    Dafny.Seq.gen l.length (fun i : Fin l.length => l[i].2) =
      l.map Prod.snd := by
  apply List.ext_getElem <;> simp

theorem payloads_ok (codec : Codec.Bytes EpochVoteAPI.Message)
    (pf : ViewProof) : EpochVoteImplementation.payloadsImpl codec pf =
      (let r := recordsAt codec pf
       if r.isNone = true then none
       else some (Dafny.Seq.gen r.get!.length
                                (fun i : Fin r.get!.length => r.get![i].2))) :=
                                by
  simp only [gen_snd, EpochVoteImplementation.payloadsImpl, recordsAt]
  cases EpochVoteImplementation.decodeCertificate codec pf with
  | none => rfl
  | some c =>
    simp only [Option.isNone_some, Bool.false_eq_true, ite_false,
      Option.get!_some, Option.some.injEq]
    apply List.ext_getElem
    · simp [EpochVoteImplementation.payloads, recordsOf]
    · intro i h1 h2
      have hi : i < c.voters.length := by
        simpa [EpochVoteImplementation.payloads] using h1
      simp only [EpochVoteImplementation.payloads, recordsOf, payloadOf,
        List.getElem_map, Dafny.Seq.getElem_gen, Fin.getElem_fin]
      rcases codec.dec c.voters[i].2.raw with _ | ⟨_ | _⟩ <;> rfl

theorem voteAt_some {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EpochVoteAPI.Message) (priv : Private)
    (msg : Runtime.Message) (sigs : List Signature)
    (h : (voteAt crypto codec priv msg sigs).isSome = true) :
    ∃ raw, codec.dec msg =
      some (.vote (voteAt crypto codec priv msg sigs).get!.1 raw) ∧
      codec.dec raw =
        some (.rawVote (voteAt crypto codec priv msg sigs).get!.2) ∧
      (voteAt crypto codec priv msg sigs).get!.1 < priv.nodes.length ∧
      verifier crypto priv (voteAt crypto codec priv msg sigs).get!.1 raw
        sigs[0]! () = true := by
  revert h
  simp only [voteAt]
  rcases hm : codec.dec msg with _ | ⟨_ | ⟨src, raw⟩⟩
  · simp
  · simp
  · simp only
    rcases hr : codec.dec raw with _ | ⟨pay | _⟩
    · simp
    · simp only
      by_cases hc : src ≥ priv.nodes.length ∨ sigs.length ≠ 1
      · simp [hc]
      · by_cases hv : verifier crypto priv src raw sigs[0]! () = true
        · simp only [hc, hv, ite_false, ite_true, Option.isSome_some,
            Option.get!_some, forall_const]
          exact ⟨raw, rfl, hr, Nat.lt_of_not_le (fun h => hc (Or.inl h)), hv⟩
        · simp only [hc, hv, ite_false, Option.isSome_none, Bool.false_eq_true,
            IsEmpty.forall_iff]
    · simp

theorem voter_of {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EpochVoteAPI.Message) (priv : Private)
    (node : EpochVoteImplementation.Node) (v : NodeID)
    (hri : RecordsInvar crypto codec priv node) (hv : v ∈ node.votes) :
    ∃ i, i < node.voters.length ∧ node.voters[i]!.1 = v := by
  have : v ∈ EpochVoteImplementation.voterIDs node.voters := by
    rw [hri.1]; simpa using hv
  simpa [EpochVoteImplementation.voterIDs] using this

theorem votesAuthentic_ok {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (cparams : List (Option EpochVoteAPI.Parameters)) (st : CState)
    (id : NodeID) (h1 : InvarHelper crypto addr codec cparams st)
    (h2 : Codec.Invertible codec)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    let ast := aState codec cparams st
    let anode := interpretNodeHelper codec st.nodes[id]!.get!
    let pcall := privateCall crypto codec
    AbstractEpochVote.VoteAuthentic pcall ast ∧
    AbstractEpochVote.VotesAuthentic ast anode ∧
    (∀ v, v ∈ anode.votes → v < ast.nodes.length) ∧
    (∀ (msg : Runtime.Message) (sigs : List Signature),
      (pcall.vote ast.extra.priv msg sigs).isSome = true →
      (pcall.vote ast.extra.priv msg sigs).get!.1 < ast.nodes.length) := by
  intro ast anode pcall
  have hn : NodeInvar crypto addr codec st st.nodes[id]!.get! id := h1.1 id h3
  have hri := hn.2.2.2.2.1
  have hlen : ast.nodes.length = st.nodes.length :=
      (a_nodeAt codec cparams st 0).1
  have hpriv : ast.extra.priv = Private.mk st.nodes st.sched.signed := rfl
  have hcast : AbstractEpochVote.castOf ast.nodes = castOf st.nodes :=
    castOf_aState codec cparams st
  have hmem : ∀ k, k ∈ anode.votes ↔ k ∈ st.nodes[id]!.get!.votes := by
    intro k
    simp only [anode, interpretNodeHelper, interpretVotes,
        Dafny.Map.mem_mapValues]
  have hvote : ∀ msg sigs, pcall.vote ast.extra.priv msg sigs =
      voteAt crypto codec (Private.mk st.nodes st.sched.signed) msg sigs :=
        fun _ _ => rfl
  refine ⟨(AbstractEpochVote.voteAuthentic_iff _ _).2 fun msg sigs hs => ?_,
    (AbstractEpochVote.votesAuthentic_iff _ _).2 fun v ⟨hv, hv1, hv2⟩ =>
      ?_, fun v hv => ?_,
    fun msg sigs hs => ?_⟩
  · rw [hvote] at hs ⊢
    dsimp only
    intro ⟨ha, hb⟩
    rw [hlen] at ha
    rw [(a_nodeAt codec cparams st _).2.1 ha] at hb
    obtain ⟨raw, _, hr, _, hver⟩ := voteAt_some crypto codec _ msg sigs hs
    obtain ⟨_, _, hp, hc1, hc2⟩ :=
        honest_record_authentic crypto codec st _ _ _ h1.2.1 h2 ⟨ha, hb⟩ hver
    rw [hcast]
    refine ⟨hc1, ?_⟩
    rw [hc2, ← hp]
    simp only [payloadOf, hr]
  · rw [hmem] at hv
    rw [hlen] at hv1
    rw [(a_nodeAt codec cparams st _).2.1 hv1] at hv2
    obtain ⟨i, hi, hiv⟩ := voter_of crypto codec _ _ v hri hv
    obtain ⟨_, _, hver⟩ := hri.2.2.2 i hi
    obtain ⟨_, hg⟩ := hri.2.2.1 i hi
    rw [hiv] at hver hg
    obtain ⟨_, _, hp, hc1, hc2⟩ :=
        honest_record_authentic crypto codec st _ _ _ h1.2.1 h2 ⟨hv1, hv2⟩ hver
    rw [hcast]
    refine ⟨hc1, ?_⟩
    rw [hc2, ← hp]
    show _ = (interpretVotes codec st.nodes[id]!.get!.votes).get! v
    rw [interpretVotes_get codec _ v hv, hg]
  · rw [hmem] at hv
    rw [hlen]
    obtain ⟨i, hi, hiv⟩ := voter_of crypto codec _ _ v hri hv
    obtain ⟨hl, _, _⟩ := hri.2.2.2 i hi
    rw [hiv] at hl
    exact hl
  · rw [hvote] at hs ⊢
    rw [hlen]
    obtain ⟨_, _, _, hl, _⟩ := voteAt_some crypto codec _ msg sigs hs
    exact hl

theorem nowVote_is (codec : Codec.Bytes EpochVoteAPI.Message)
    (node : EpochVoteImplementation.Node)
    (input : NodeRuntime.QueryInput LazySignature)
    (cp : EpochVoteAPI.CheckPayloadQ) :
    EpochVoteImplementation.nowVoteHelper codec node input cp () = true ↔
      QueryVote codec node input cp ∧
      Quorum.superminority node.params.size (node.voters.length + 1) = true ∧
      node.voted.isNone = true := by
  rcases input with ⟨sys, evt⟩
  cases evt with
  | message msg sigs =>
    simp only [EpochVoteImplementation.nowVoteHelper, QueryVote]
    rcases codec.dec msg with _ | ⟨_ | ⟨src, raw⟩⟩
    · simp [RuntimeLibrary.futureFalse]
    · simp [RuntimeLibrary.futureFalse]
    · simp only
      rcases codec.dec raw with _ | ⟨pay | _⟩
      · simp [RuntimeLibrary.futureFalse]
      · simp only
        by_cases hc : src ∉ node.votes ∧ src < node.params.size ∧
            sigs.length = 1
        · rw [ite_eq_left_iff.mpr (fun h => absurd hc h)]
          simp only [Bool.and_eq_true, List.length_append,
              List.length_singleton]
          constructor
          · rintro ⟨⟨⟨a, b⟩, c⟩, d⟩; exact ⟨⟨hc.1, hc.2.1, hc.2.2, a, b⟩, c, d⟩
          · rintro ⟨⟨_, _, _, a, b⟩, c, d⟩; exact ⟨⟨⟨a, b⟩, c⟩, d⟩
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hc)]
          simp only [RuntimeLibrary.futureFalse, Bool.false_eq_true, false_iff]
          rintro ⟨⟨a, b, c, _⟩, _⟩; exact hc ⟨a, b, c⟩
      · simp [RuntimeLibrary.futureFalse]
  | _ =>
     simp [EpochVoteImplementation.nowVoteHelper, QueryVote,
      RuntimeLibrary.futureFalse]

theorem queryOk {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (cparams : List (Option EpochVoteAPI.Parameters)) (st : CState)
    (id : NodeID) (evt : Event) (input : NodeRuntime.QueryInput LazySignature)
    (h1 : InvarHelper crypto addr codec cparams st) (h2 : Codec.Invertible codec)
    (h3 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h4 : input.sys.verify = verifier crypto
        (Private.mk st.nodes st.sched.signed)) (h5 : input.evt = evt) :
    AbstractEpochVote.QueryValid ((privateCall crypto) codec) codec
      (aState codec cparams st) id evt
      (EpochVoteImplementation.interfaceHelper codec st.nodes[id]!.get!
        input) := by
  have hn : NodeInvar crypto addr codec st st.nodes[id]!.get! id := h1.1 id h3
  have hri := hn.2.2.2.2.1
  obtain ⟨hlen, hsome, hget⟩ := a_nodeAt codec cparams st id
  have hc : id < (aState codec cparams st).nodes.length ∧
      (aState codec cparams st).nodes[id]!.isSome = true := by
    rw [hlen, hsome h3.1]; exact h3
  simp only [AbstractEpochVote.QueryValid, ifHonest_eq_ite_get!]
  split
  · next _ =>
    rw [hget h3]
    obtain ⟨va1, va2, va3, va4⟩ :=
        votesAuthentic_ok crypto (addr := addr) codec cparams st id h1 h2 h3
    refine ⟨rfl, by rw [hlen, interpret_cert codec _ _ hri.2.1 hn.2.2.2.2.2.1]; rfl,
      fun pf => payloads_ok codec pf,
      fun cp pf => checkAt_ok crypto codec _ _ input cp pf hn.1 h4,
      check_in_payload crypto codec _, fun cp => ?_, va1, va2, va3, va4,
        ?_, fun cp => ?_⟩
    · show AbstractEpochVote.NowVoteOkAt _ _ _ _ _
        (EpochVoteImplementation.nowVoteHelper codec _ input cp ())
      simp only [AbstractEpochVote.NowVoteOkAt, nowVote_is]
      obtain ⟨q1, q2, _⟩ :=
          queryVote_is_voteAt crypto codec st _ input cp hn.1 h4
      have hmem :
          ∀ k, k ∈ (interpretNodeHelper codec st.nodes[id]!.get!).votes ↔
          k ∈ st.nodes[id]!.get!.votes := by
        intro k
        simp only [interpretNodeHelper, interpretVotes, Dafny.Map.mem_mapValues]
      have hsz : (interpretNodeHelper codec st.nodes[id]!.get!).votes.size =
          st.nodes[id]!.get!.voters.length := by
        rw [hri.2.1]; exact (interpretVotes_keys codec _).2
      rw [hsz, hn.1, hlen]
      subst h5
      rcases input with ⟨sys, evt⟩
      cases evt with
      | message msg sigs =>
        simp only at q2 ⊢
        rw [q2, hmem]
        show _ ↔ st.nodes[id]!.get!.voted.isNone = true ∧ _
        constructor
        · rintro ⟨⟨a, b, c⟩, d, e⟩; exact ⟨e, a, b, c, d⟩
        · rintro ⟨e, a, b, c, d⟩; exact ⟨⟨a, b, c⟩, d, e⟩
      | _ =>
        simp only at q1 ⊢
        simp only [q1 trivial, false_and]
    · exact checkSecure_ok crypto (addr := addr) codec cparams st _ input h1 h2 hn.1 h4
    · exact nowCertificate_ok (addr := addr) crypto codec cparams st id evt input
          cp h1 h2 h3 h4 h5
  · next h => exact absurd hc h

theorem honestNodes_at (nodes : List (Option EpochVoteImplementation.Node))
    (i : Nat) (h : i < (EnumeratedNetwork.honestNodes nodes).length) :
    (EnumeratedNetwork.honestNodes nodes)[i] = nodes[i]!.isSome := by
  have hi : i < nodes.length := by rw [EnumeratedNetwork.honestNodes_spec nodes]; exact h
  simp only [EnumeratedNetwork.honestNodes, List.getElem_map]
  rw [List.getElem!_eq_getElem _ _ hi]

theorem target_ok (nodes : List (Option EpochVoteImplementation.Node))
    (id0 : Nat) (h1 : id0 < nodes.length ∧ nodes[id0]!.isSome = true) :
    target nodes < nodes.length ∧ nodes[target nodes]!.isSome = true := by
  have hlen := EnumeratedNetwork.honestNodes_spec nodes
  have hf := SeqUtil.find_spec (EnumeratedNetwork.honestNodes nodes)
  have hlt : SeqUtil.find (EnumeratedNetwork.honestNodes nodes) < nodes.length := by
    by_contra hc
    have hle : id0 < SeqUtil.find (EnumeratedNetwork.honestNodes nodes) := by omega
    have := SeqUtil.find_at (EnumeratedNetwork.honestNodes nodes) id0 hle
    rw [honestNodes_at] at this
    rw [h1.2] at this; cases this
  have hs1 := hf.2 (by omega)
  rw [honestNodes_at] at hs1
  exact ⟨hlt, hs1⟩

theorem interpretParams_is (nodes : List (Option EpochVoteImplementation.Node))
    (id0 : Nat) (duration0 : Time) (view : Nat)
    (h1 : id0 < nodes.length ∧ nodes[id0]!.isSome = true)
    (h2 : ∀ id : Nat, id < nodes.length ∧ nodes[id]!.isSome = true →
      nodes[id]!.get!.params.duration0 = duration0 ∧
        nodes[id]!.get!.params.view = view) :
    interpretParams nodes = { duration0 := duration0, view := view } := by
  have ht := target_ok nodes id0 h1
  simp only [target] at ht
  simp only [interpretParams]
  rw [ite_eq_left_iff.mpr (fun h => absurd ht h)]
  obtain ⟨a, b⟩ := h2 _ ht
  exact EpochVoteAPI.PublicParameters.ext a b

theorem initNodes_get (cparams : List (Option EpochVoteAPI.Parameters))
    (i : Nat) : (EnumeratedNetwork.initNodes EpochVoteImplementation.init cparams)[i]! =
      Option.map EpochVoteImplementation.init cparams[i]! := by
  by_cases hi : i < cparams.length
  · rw [getElem!_pos _ i (by simpa [EnumeratedNetwork.initNodes] using hi),
        getElem!_pos _ i hi]
    simp only [EnumeratedNetwork.initNodes, Dafny.Seq.getElem_gen]
    split <;> simp_all
  · rw [getElem!_neg _ i (by simpa [EnumeratedNetwork.initNodes] using hi),
        getElem!_neg _ i hi]
    rfl

theorem interpretVotes_empty
    (codec : Codec.Bytes EpochVoteAPI.Message) :
    interpretVotes codec Dafny.Map.empty = Dafny.Map.empty := by
  apply Dafny.Map.ext; intro k
  simp only [interpretVotes, Dafny.Map.get?_mapValues]
  show ((∅ : Dafny.Map _ _).get? k).map _ = (∅ : Dafny.Map _ _).get? k
  simp

def ParamsFull (params : List (Option EpochVoteAPI.Parameters)) : Prop :=
  ProofBuilder.Params.ParamsOkFull
    EpochVoteAPI.Parameters.size EpochVoteAPI.Parameters.id
    (fun p q => p.toPublicParameters = q.toPublicParameters) params

theorem ParamsFull.of_agree {params : List (Option EpochVoteAPI.Parameters)}
    (h : ProofBuilder.Params.Agree
      (fun p : EpochVoteAPI.Parameters => p.toPublicParameters) params)
    (hI : EpochVoteImplementation.implParamsOk params) : ParamsFull params := by
  obtain ⟨pub, hpub⟩ := h
  obtain ⟨hid, hq⟩ := hI
  obtain ⟨i0, p0, h0⟩ := hq.exists
  refine ProofBuilder.Params.ParamsOkFull.of_old
      ⟨⟨i0, h0.lt, h0.isSome, ?_⟩, hq⟩
  rw [honestNode_iff_getElem!.1 h0, Option.get!_some]
  intro i p hp
  exact ⟨(hpub i p hp).trans (hpub i0 p0 h0).symm, (hid i p hp).1,
      (hid i p hp).2⟩

theorem init_ok {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (cparams : List (Option EpochVoteAPI.Parameters)) (st : CState)
    (h1 : ParamsFull cparams)
    (hD : ProofBuilder.Params.DirectoryAt EpochVoteAPI.Parameters.dir
      (crypto.directory addr) cparams)
    (h2 : EnumeratedNetwork.Init EpochVoteImplementation.init cparams st) :
    InvarHelper crypto addr codec cparams st ∧
    ProofBuilder.PublicInit (S := AbstractEpochVote.sig
          (Codec.Bytes EpochVoteAPI.Message →
            AbstractEpochVote.PrivateCall Private) Private
          EpochVoteAPI.Message) cparams
      (AbstractEpochVote.Init (Private := Private))
        (aState codec cparams st) := by
  obtain ⟨⟨_, hsig, hpm, hdon⟩, hnodes⟩ := h2
  have hsig' : st.sched.signed = ∅ := Finset.card_eq_zero.mp hsig
  have hpm' : st.sched.pendingm = ∅ := Finset.card_eq_zero.mp hpm
  have hdon' : ∀ k, k ∉ st.sched.donet := by
    intro k hk
    rw [Dafny.Map.size_eq_card_keys, Finset.card_eq_zero] at hdon
    have : k ∈ st.sched.donet.keys := by simpa using hk
    rw [hdon] at this; simp at this
  have hget : ∀ i : Nat, st.nodes[i]! = Option.map EpochVoteImplementation.init
      cparams[i]! := by intro i; rw [hnodes, initNodes_get]
  have hlen : st.nodes.length =
      cparams.length := by rw [hnodes]; simp [EnumeratedNetwork.initNodes]
  obtain ⟨⟨i0, hi0, hs0, hpi⟩, hmaj⟩ := ProofBuilder.Params.ParamsOkFull.old h1
  have hnode : ∀ i, i < st.nodes.length ∧ st.nodes[i]!.isSome = true →
      ∃ p, cparams[i]! = some p ∧
        st.nodes[i]!.get! = EpochVoteImplementation.init p ∧
        p.size = st.nodes.length ∧ p.id = i ∧
          p.duration0 = cparams[i0]!.get!.duration0 ∧
        p.view = cparams[i0]!.get!.view := by
    intro i ⟨hi, hs⟩
    rw [hget] at hs ⊢
    cases hp : cparams[i]! with
    | none => rw [hp] at hs; cases hs
    | some p =>
      obtain ⟨hpub, c, d⟩ := hpi.get i ⟨by omega, by rw [hp]; rfl⟩
      have a := congrArg EpochVoteAPI.PublicParameters.duration0 hpub
      have b := congrArg EpochVoteAPI.PublicParameters.view hpub
      rw [hp] at a b c d
      exact ⟨p, rfl, rfl, by rw [hlen]; exact c, d, a, b⟩
  have hip : interpretParams st.nodes =
      { duration0 := cparams[i0]!.get!.duration0, view :=
          cparams[i0]!.get!.view } := by
    apply interpretParams_is st.nodes i0
    · refine ⟨by omega, ?_⟩
      rw [hget]; simpa using hs0
    · intro id hid
      obtain ⟨p, _, hn, _, _, a, b⟩ := hnode id hid
      rw [hn]; exact ⟨a, b⟩
  have hhon : EnumeratedNetwork.honestNodes st.nodes = EnumeratedNetwork.honestNodes cparams := by
    apply List.ext_getElem
    · simp [EnumeratedNetwork.honestNodes, EnumeratedNetwork.honestNodes, hlen]
    · intro i h1 h2
      simp only [EnumeratedNetwork.honestNodes, EnumeratedNetwork.honestNodes, List.getElem_map]
      have hi : i < st.nodes.length := by simpa [EnumeratedNetwork.honestNodes] using h1
      rw [← List.getElem!_eq_getElem _ _ hi, ← List.getElem!_eq_getElem _ _
          (by omega), hget]
      cases cparams[i]! <;> rfl
  refine
    ⟨⟨fun id hid => ?_, fun env ⟨he, _⟩ => ?_, ⟨fun k hk => absurd hk (hdon' k),
    fun e he => ?_, fun e i ⟨he, _⟩ => ?_⟩, ?_⟩, ?_, ?_⟩
  · obtain ⟨p, hp, hn, a, b, c, d⟩ := hnode id hid
    rw [hn]
    simp only [NodeInvar, EpochVoteImplementation.init, hip]
    refine ⟨a, b, c, d,
      ⟨?_, rfl, fun i hi => by simp at hi, fun i hi => by simp at hi⟩, ?_,
      fun h => by simp at h, fun _ => by simp, hD id p
        (honestNode_iff_getElem!.2 hp)⟩
    · simp [EpochVoteImplementation.voterIDs, Dafny.Map.keys]; rfl
    · simp [Quorum.supermajority]
  · rw [hsig'] at he; simp at he
  · rw [hpm'] at he; simp at he
  · rw [hpm'] at he; simp at he
  · simp only [HonestInvar, hhon]
    have : (EnumeratedNetwork.honestNodes cparams).length = st.nodes.length := by
      simp [EnumeratedNetwork.honestNodes, EnumeratedNetwork.honestNodes, hlen]
    rw [← this]; exact hmaj
  · intro i p hp
    have hp1 := (hpi.get i ⟨hp.lt, hp.isSome⟩).1
    rw [honestNode_iff_getElem!.1 hp, Option.get!_some] at hp1
    show p.toPublicParameters = (aState codec cparams st).extra.params
    rw [(aState_extra codec cparams st).2, hip]
    exact EpochVoteAPI.PublicParameters.ext
      (congrArg EpochVoteAPI.PublicParameters.duration0 hp1)
      (congrArg EpochVoteAPI.PublicParameters.view hp1)
  · refine (AbstractEpochVote.initNodes_iff _).2 fun i ⟨hi, hs⟩ => ?_
    rw [(a_nodeAt codec cparams st 0).1] at hi
    rw [(a_nodeAt codec cparams st i).2.1 hi] at hs
    rw [(a_nodeAt codec cparams st i).2.2 ⟨hi, hs⟩]
    obtain ⟨p, _, hn, _⟩ := hnode i ⟨hi, hs⟩
    rw [hn]
    simp only [interpretNodeHelper, EpochVoteImplementation.init,
      interpretVotes_empty, AbstractEpochVote.initNode]

theorem state_ok {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (cparams : List (Option EpochVoteAPI.Parameters)) (st : CState)
    (h : ParamsFull cparams)
    (hD : ProofBuilder.Params.DirectoryAt EpochVoteAPI.Parameters.dir
      (crypto.directory addr) cparams) :
    ProofBuilder.ReducedConditionsStateAt codec cparams
      interpretExtra interpretNode
      (Invar crypto addr) EpochVoteImplementation.program AbstractEpochVote.TickOk
      (ProofBuilder.PublicInit (S := AbstractEpochVote.sig
          (Codec.Bytes EpochVoteAPI.Message →
            AbstractEpochVote.PrivateCall Private) Private
          EpochVoteAPI.Message) cparams
        (AbstractEpochVote.Init (Private := Private))) st := by
  refine ⟨fun ⟨hinv, htick⟩ hst id => (AbstractEpochVote.nodeTickOk_iff _ _).2
    fun ⟨hid, hs, hv⟩ => ?_,
    fun hinit => init_ok crypto (addr := addr) codec cparams st h hD hinit⟩
  have hlen := (a_nodeAt codec cparams st 0).1
  change id < (aState codec cparams st).nodes.length at hid
  rw [hlen] at hid
  change (aState codec cparams st).nodes[id]!.isSome = true at hs
  rw [(a_nodeAt codec cparams st id).2.1 hid] at hs
  change ((aState codec cparams st).nodes[id]!.get!).voted.isSome = true at hv
  change (aState codec cparams st).time ≤
    (aState codec cparams st).nodes[id]!.get!.time +
    (aState codec cparams st).delay
  rw [(a_nodeAt codec cparams st id).2.2 ⟨hid, hs⟩] at hv ⊢
  have hn : NodeInvar crypto addr codec st st.nodes[id]!.get! id :=
      hinv.1 id ⟨hid, hs⟩
  have ht := hn.2.2.2.2.2.2.1 hv
  obtain ⟨hd1, hd2⟩ := htick.2 id ⟨hst, hid⟩
  simp only [interpretNodeHelper, ht, stepTime, hd1, ite_true]
  exact hd2

theorem queryInput_verify {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EpochVoteAPI.Message) (st : CState)
    (id : Nat) (signed : Finset EnumeratedNetwork.Envelope)
    (node : EpochVoteImplementation.Node)
    (hn : NodeInvar crypto addr codec st node id) : node.params.dir.verifier
        (EnumeratedNetwork.verifyKey crypto (EnumeratedNetwork.honestNodes st.nodes) signed) =
      EnumeratedNetwork.nodeVerify crypto (EnumeratedNetwork.honestNodes st.nodes) signed :=
  EnumeratedNetwork.verifier_verifyKey crypto _ _ _ hn.2.2.2.2.2.2.2.2.symm
    (by simp only [EnumeratedNetwork.honestNodes, List.length_map]; exact hn.1)

theorem query_init {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (cparams : List (Option EpochVoteAPI.Parameters)) (st : CState)
    (id : NodeID) (evt : Event) (h1 : ParamsFull cparams)
    (hD : ProofBuilder.Params.DirectoryAt EpochVoteAPI.Parameters.dir
      (crypto.directory addr) cparams) (h2 : Codec.Invertible codec) :
    ProofBuilder.ReducedConditionsStateNodeAt crypto codec cparams
      interpretExtra interpretNode EpochVoteImplementation.program
        (AbstractEpochVote.QueryValid (privateCall crypto codec) codec)
      EpochVoteImplementation.interface st id evt := by
  intro ⟨hinit, hid, hs⟩
  have hinv := (init_ok crypto (addr := addr) codec cparams st h1 hD hinit).1
  have hg : st.nodes[id]!.get hs = st.nodes[id]!.get! := Option.get_eq_get! _
  simp only
  rw [hg]
  simp only [EpochVoteImplementation.interface]
  exact queryOk crypto (addr := addr) codec cparams st id evt _ hinv h2 ⟨hid, hs⟩
    (queryInput_verify crypto (addr := addr) codec st id _ _ (hinv.1 id ⟨hid, hs⟩)) rfl

theorem query_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (cparams : List (Option EpochVoteAPI.Parameters)) (st : CState)
    (tr : CTransition Nonce) (id : NodeID) (evt : Event)
    (h : Codec.Invertible codec) :
    ProofBuilder.ReducedConditionsTransitionNodeAt crypto addr codec
      cparams interpretExtra interpretNode (fun _ => interpretTransition crypto addr) (Invar crypto addr)
        EpochVoteImplementation.program
      (AbstractEpochVote.QueryValid (privateCall crypto codec) codec)
        EpochVoteImplementation.interface AbstractEpochVote.ContextStep st tr id
        evt := by
  intro ⟨hinv, hid, hs, _⟩ _
  obtain ⟨hinv', hlen, hsome, _, hhon, _⟩ :=
      invar_next crypto (addr := addr) codec cparams st tr hinv
  have hs' : (nextSt crypto addr codec st tr).nodes[id]!.isSome = true := by
    rw [hsome id hid]; exact hs
  have hid' : id < (nextSt crypto addr codec st tr).nodes.length := by
    rw [hlen]; exact hid
  have heq := opt_some_get_bang hs'
  have heq' : (EnumeratedNetwork.nextState crypto
      addr ((EpochVoteImplementation.program (Env := Buffer)
        (LazySig := LazySignature)).handle codec) st tr).nodes[id]! =
      some (nextSt crypto addr codec st tr).nodes[id]!.get! := heq
  rw [heq']
  simp only [EpochVoteImplementation.interface]
  apply queryOk crypto (addr := addr) codec cparams (nextSt crypto addr codec st tr) id evt _ hinv'
      h ⟨hid', hs'⟩ _ rfl
  show (nextSt crypto addr codec st tr).nodes[id]!.get!.params.dir.verifier
    (EnumeratedNetwork.verifyKey crypto (EnumeratedNetwork.honestNodes st.nodes) _) = _
  rw [← hhon, queryInput_verify crypto (addr := addr) codec _ id _ _ (hinv'.1 id ⟨hid', hs'⟩)]
  rfl

theorem queryEquivalence_sym (x : EpochVoteAPI.Query) (y : EpochVoteAPI.Query)
    (h : AbstractEpochVote.QueryEquivalence x y) :
    AbstractEpochVote.QueryEquivalence y x := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine
    ⟨h1.symm, h2.symm, fun cp cp' hc => (h3 cp' cp (fun p => (hc p).symm)).symm,
    fun cp cp' pf hc => (h4 cp' cp pf (fun p => (hc p).symm)).symm,
      fun pf => (h5 pf).symm,
    fun cp cp' hc => (h6 cp' cp (fun p => (hc p).symm)).symm⟩

theorem queryEquivalence_trans (x : EpochVoteAPI.Query) (y : EpochVoteAPI.Query)
    (z : EpochVoteAPI.Query) (h : AbstractEpochVote.QueryEquivalence x y ∧
        AbstractEpochVote.QueryEquivalence y z) :
    AbstractEpochVote.QueryEquivalence x z := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, ⟨b1, b2, b3, b4, b5, b6⟩⟩ := h
  refine ⟨a1.trans b1, a2.trans b2, fun cp cp' hc => (a3 cp cp' hc).trans
    (b3 cp' cp' (fun _ => rfl)),
    fun cp cp' pf hc => (a4 cp cp' pf hc).trans (b4 cp' cp' pf (fun _ => rfl)),
    fun pf => (a5 pf).trans (b5 pf),
    fun cp cp' hc => (a6 cp cp' hc).trans (b6 cp' cp' (fun _ => rfl))⟩

theorem queryEquivalence_relation :
    Equivalence_.Relation AbstractEpochVote.QueryEquivalence := by
  refine ⟨fun x y => ⟨queryEquivalence_sym x y, queryEquivalence_sym y x⟩,
    fun x y z h => queryEquivalence_trans x y z h⟩

theorem query_compatible {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes EpochVoteAPI.Message) :
    ProofBuilder.QueryValidCompatible AbstractEpochVote.QueryEquivalence
      (AbstractEpochVote.QueryValid (privateCall crypto codec) codec) := by
  intro st id evt qy qy' heq
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := heq
  have hnc : ∀ cp, qy.nowCertificate cp () = qy'.nowCertificate cp () :=
    fun cp => h3 cp cp (fun _ => rfl)
  have hcr : ∀ cp pf, qy.checkReceivedMessage cp pf () =
      qy'.checkReceivedMessage cp pf () :=
    fun cp pf => h4 cp cp pf (fun _ => rfl)
  have hnv : ∀ cp, qy.nowVote cp () = qy'.nowVote cp () :=
    fun cp => h6 cp cp (fun _ => rfl)
  simp only [AbstractEpochVote.QueryValid, AbstractEpochVote.CheckSecure, h1,
    h2, hnc, hcr, hnv, h5]

theorem true_set_count (part : Partition.T) :
    ((Finset.range part.length).filter (fun i => part[i]! = true)).card =
      Partition.count part := by
  induction part with
  | nil => simp [Partition.count_nil]
  | cons a l ih =>
    rw [Partition.count_cons, List.length_cons, Finset.range_add_one',
      Finset.filter_insert, Finset.filter_map]
    have hm : ((Finset.range l.length).filter ((fun i => (a :: l)[i]! = true) ∘
        ⇑(⟨Nat.succ, Nat.succ_injective⟩ : ℕ ↪ ℕ))) =
        (Finset.range l.length).filter (fun i => l[i]! = true) := by
      apply Finset.filter_congr; intro i _; simp
    rw [hm]
    cases a
    · simp only [List.getElem!_cons_zero, Bool.false_eq_true, ite_false,
          Finset.card_map, ih]; simp
    · simp only [List.getElem!_cons_zero, ite_true]
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, ih]; omega

theorem missing_nonempty {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (cparams : List (Option EpochVoteAPI.Parameters)) (st : CState)
    (h1 : InvarHelper crypto addr codec cparams st) (h2 : CertActive st) :
    (target st.nodes < st.nodes.length ∧
        st.nodes[target st.nodes]!.isSome = true) ∧
    (missing st.nodes (target st.nodes)).card > 0 := by
  have hcount := true_set_count (EnumeratedNetwork.honestNodes st.nodes)
  have hhl := EnumeratedNetwork.honestNodes_spec st.nodes
  have hset : (Finset.range (EnumeratedNetwork.honestNodes st.nodes).length).filter
      (fun i => (EnumeratedNetwork.honestNodes st.nodes)[i]! = true) =
      (Finset.range st.nodes.length).filter
        (fun i => st.nodes[i]!.isSome = true) := by
    rw [← hhl]
    apply Finset.filter_congr
    intro i hi
    simp only [Finset.mem_range] at hi
    rw [List.getElem!_eq_getElem _ _ (by omega), honestNodes_at]
  rw [hset] at hcount
  have hmaj := h1.2.2.2
  simp only [HonestInvar, Quorum.supermajority, decide_eq_true_eq] at hmaj
  have hpos : ((Finset.range st.nodes.length).filter
      (fun i => st.nodes[i]!.isSome = true)).card > 0 := by rw [hcount]; omega
  obtain ⟨i0, hi0⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_range] at hi0
  have ht := target_ok st.nodes i0 hi0
  refine ⟨ht, ?_⟩
  by_contra hc
  have hz : missing st.nodes (target st.nodes) = ∅ := by
    apply Finset.card_eq_zero.mp; omega
  have hn : NodeInvar crypto addr codec st st.nodes[target st.nodes]!.get!
      (target st.nodes) := h1.1 _ ht
  have hsub : (Finset.range st.nodes.length).filter
      (fun i => st.nodes[i]!.isSome = true) ⊆
      st.nodes[target st.nodes]!.get!.votes.keys := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    by_contra hk
    have : i ∈ missing st.nodes (target st.nodes) := by
      simp only [missing, Finset.mem_filter, Finset.mem_range]
      exact ⟨hi.1, hi.2, by simpa using hk⟩
    rw [hz] at this; simp at this
  have hle := Finset.card_le_card hsub
  rw [hcount, ← Dafny.Map.size_eq_card_keys, ← hn.2.2.2.2.1.2.1] at hle
  have hq : Quorum.supermajority st.nodes.length
      st.nodes[target st.nodes]!.get!.voters.length = true := by
    simp only [Quorum.supermajority, decide_eq_true_eq]; omega
  have hcert := hn.2.2.2.2.2.1.mpr hq
  have hnc := h2.2.2 _ ht
  revert hnc hcert
  cases (st.nodes[target st.nodes]!.get!).cert <;> simp

theorem voteCreated_in (codec : Codec.Bytes EpochVoteAPI.Message)
    (pay : Runtime.Message) (src : NodeID) (dest : NodeID)
    (pendingm : Finset EnumeratedNetwork.MessageEvent) (x : Nat) :
    x ∈ voteCreated codec pay src dest pendingm ↔
      voteEvent codec pay src dest x ∈ pendingm := by
  simp only [voteCreated, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨e, ⟨he, heq⟩, rfl⟩
    rw [← heq]; exact he
  · intro h
    exact ⟨_, ⟨h, rfl⟩, rfl⟩

theorem min_le (xs : Finset Nat) (y : Nat) (h : y ∈ xs) :
    Set_.min_ xs ∈ xs ∧ Set_.min_ xs ≤ y := by
  have hs := Set_.min_spec xs
  have hc : xs.card ≠ 0 := Finset.card_ne_zero.mpr ⟨y, h⟩
  rw [ite_eq_right_iff.mpr (fun h => absurd h hc)] at hs
  refine ⟨hs.1, ?_⟩
  have := hs.2
  simp only [Set_.boundedLess, decide_eq_true_eq] at this
  exact this y h

theorem min_eq (xs : Finset Nat) (m : Nat) (h1 : m ∈ xs)
    (h2 : ∀ y, y ∈ xs → m ≤ y) : Set_.min_ xs = m := by
  have := min_le xs m h1
  exact Nat.le_antisymm this.2 (h2 _ this.1)

def removed {Nonce : Type} (tr : CTransition Nonce) : EnumeratedNetwork.MessageEvent :=
  match tr with
  | .local_ dest _ (.message created src msg presigs) =>
    { created := created, dest := dest, src := src, msg := msg,
      sigs := EnumeratedNetwork.presigsMessages presigs }
  | _ => default

theorem local_sched {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (st : CState) (dest : Nat)
    (ctx : EpochVoteAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce) :
    let tr : CTransition Nonce := .local_ dest ctx l
    let sched1 := EnumeratedNetwork.schedHandle st.sched tr
    let sched' := (nextSt crypto addr codec st tr).sched
    sched'.stable = sched1.stable ∧ sched'.time = sched1.time ∧
      sched'.donet = sched1.donet ∧
    sched1.pendingm ⊆ sched'.pendingm ∧
    (∀ e, e ∈ sched'.pendingm ∧ e ∉ sched1.pendingm → e.created =
        sched1.time) := by
  intro tr sched1 sched'
  have hns := nextState_shape (addr := addr) crypto codec st tr
  simp only [tr] at hns
  split at hns
  · have hs : sched' = EnumeratedNetwork.schedTransmit crypto addr sched1
        (stepHandle crypto codec st tr).2 dest := hns.2
    obtain ⟨a, b, c, _, _, f, g, _⟩ :=
        schedTransmit_facts crypto (addr := addr) sched1 (stepHandle crypto codec st tr).2 dest
    rw [hs]
    exact ⟨a, b, c, f, fun e he => (g e he).1⟩
  · have hs : sched' = sched1 := by
      show (nextSt crypto addr codec st (.local_ dest ctx l)).sched =
        EnumeratedNetwork.schedHandle st.sched (.local_ dest ctx l)
      rw [hns.2]; cases l <;> rfl
    rw [hs]
    exact ⟨rfl, rfl, rfl, fun _ h => h, fun e ⟨h1, h2⟩ => absurd h1 h2⟩

theorem net_step {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EpochVoteAPI.Message) (st : CState)
    (tr : CTransition Nonce) :
    let st' := nextSt crypto addr codec st tr
    (st.sched.stable = true → st'.sched.stable = true) ∧
    st'.sched.time =
      (if tr = .global .tick ∧ EnumeratedNetwork.TickOk st.sched st.nodes.length then st.sched.time + 1
       else st.sched.time) ∧
    (∀ e, e ∈ st.sched.pendingm ∧
        ¬ ((match tr with | .local_ _ _ (.message ..) => True | _ => False) ∧
            e = removed tr) →
      e ∈ st'.sched.pendingm) ∧
    (∀ e, e ∈ st'.sched.pendingm ∧ e ∉ st.sched.pendingm → e.created =
        st.sched.time) ∧
    (∀ id : Nat,
      ¬ (match tr with
         | .local_ dest _ (.timeout time) => dest = id ∧ time ≤ st.sched.time
         | _ => False) →
      (id ∈ st'.sched.donet ↔ id ∈ st.sched.donet) ∧
      (id ∈ st.sched.donet → st'.sched.donet.get! id =
          st.sched.donet.get! id)) ∧
    (match tr with
     | .local_ dest _ (.timeout time) =>
       time ≤ st.sched.time → st'.sched.donet =
           (if dest ∉ st.sched.donet ∨ time > st.sched.donet.get! dest then
             st.sched.donet.insert dest time
           else st.sched.donet)
     | _ => True) := by
  intro st'
  rcases tr with g | ⟨dest, ctx, l⟩
  · have hns := nextState_shape (addr := addr) crypto codec st (.global g)
    simp only at hns
    have hsched : st'.sched = st.sched ∨
        st'.sched = { st.sched with stable := true } ∨
        (st'.sched = { st.sched with time := st.sched.time + 1 } ∧ g = .tick ∧
          EnumeratedNetwork.TickOk st.sched st.nodes.length) := by
      split at hns
      · next hok =>
        cases g with
        | stabilize => exact Or.inr (Or.inl hns.2)
        | tick => exact Or.inr (Or.inr ⟨hns.2, rfl, hok trivial⟩)
        | noop => exact Or.inl hns.2
      · exact Or.inl hns.2
    have htime : st'.sched.time =
        (if (EnumeratedNetwork.Transition.global g : CTransition Nonce) = .global .tick ∧
          EnumeratedNetwork.TickOk st.sched st.nodes.length then
            st.sched.time + 1 else st.sched.time) := by
      split at hns
      · next hok =>
        cases g with
        | stabilize => rw [hns.2]; simp
        | tick =>
           rw
            [hns.2, ite_eq_left_iff.mpr (fun h => absurd ⟨rfl, hok trivial⟩ h)]
        | noop => rw [hns.2]; simp
      · next hok =>
        rw [hns.2]
        rw [ite_eq_right_iff.mpr]
        rintro ⟨h1, h2⟩
        cases h1
        exact absurd (fun _ => h2) hok
    rcases hsched with h | h | ⟨h, _⟩ <;>
    · rw [h] at htime ⊢
      refine ⟨fun x => by simp [x], htime, fun e ⟨he, _⟩ => he,
                           fun e ⟨h1, h2⟩ => absurd h1 h2,
        fun _ _ => ⟨Iff.rfl, fun _ => rfl⟩, trivial⟩
  · obtain ⟨a, b, c, d, e⟩ := local_sched crypto (addr := addr) codec st dest ctx l
    obtain ⟨s1, s2, _, _, s5, s6, s7, s8, s9, s10⟩ :=
      schedHandle_facts st.sched (.local_ dest ctx l : CTransition Nonce)
    refine ⟨fun x => by rw [a, s1]; exact x, ?_, ?_, ?_, ?_, ?_⟩
    · rw [b, s2, ite_eq_right_iff.mpr]
      rintro ⟨h, _⟩; cases h
    · rintro ev ⟨hev, hn⟩
      apply d
      cases l with
      | message created src msg presigs =>
        simp only at s6
        rw [s6]
        simp only [Finset.mem_sdiff, Finset.mem_singleton]
        exact ⟨hev, fun h => hn ⟨trivial, h⟩⟩
      | _ => simp only at s7; rw [s7]; exact hev
    · rintro ev ⟨h1, h2⟩
      have := e ev ⟨h1, fun h => h2 (s5 h)⟩
      rw [this, s2]
    · intro id hn
      rw [c]
      cases l with
      | timeout time =>
        by_cases hid : id = dest
        · subst hid
          by_cases ht : time ≤ st.sched.time
          · exact absurd ⟨rfl, ht⟩ hn
          · simp only at s10
            rw [s10 (Nat.lt_of_not_le ht)]
            exact ⟨Iff.rfl, fun _ => rfl⟩
        · exact s8 id (Or.inl hid)
      | _ => exact s8 id (Or.inr (by simp))
    · cases l with
      | timeout time =>
        intro ht
        rw [c]
        exact s9 ht
      | _ => trivial

theorem ok_step {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (st : CState) (dest : Nat)
    (ctx : EpochVoteAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hok : EnumeratedNetwork.TransitionOk st (.local_ dest ctx l : CTransition Nonce))
    (hN : NodesInvar crypto addr codec st) :
    let tr : CTransition Nonce := .local_ dest ctx l
    let s := stepOf codec st.nodes[dest]!.get! (stepInput crypto st tr)
    (nextSt crypto addr codec st tr).nodes[dest]! = some s.1 ∧
    (nextSt crypto addr codec st tr).sched =
      EnumeratedNetwork.schedTransmit crypto addr (EnumeratedNetwork.schedHandle st.sched tr)
        (outOf codec st.nodes[dest]!.get! s.2) dest := by
  intro tr s
  have hns := nextState_shape (addr := addr) crypto codec st tr
  simp only [tr, hok, ite_true] at hns
  have hsh := stepHandle_is_step crypto (addr := addr) codec st tr ⟨hok.1, hok.2.1⟩ hN
  simp only [tr] at hsh
  rw [hsh] at hns
  refine ⟨?_, hns.2⟩
  rw [hns.1, getElem!_pos _ dest (by simpa using hok.1)]
  simp [stepS, s, tr]

theorem src_step {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (cparams : List (Option EpochVoteAPI.Parameters)) (st : CState)
    (tr : CTransition Nonce) (src : NodeID)
    (h1 : InvarHelper crypto addr codec cparams st)
    (h2 : src < st.nodes.length ∧ st.nodes[src]!.isSome = true)
    (h3 : st.nodes[src]!.get!.voted.isSome = true) :
    let st' := nextSt crypto addr codec st tr
    let n := st.nodes[src]!.get!
    let ok :=
      (match tr with | .local_ dest _ _ => dest = src | .global _ => False) ∧
      EnumeratedNetwork.TransitionOk st tr
    src < st'.nodes.length ∧ st'.nodes[src]!.isSome = true ∧
    (let n' := st'.nodes[src]!.get!
     n'.params = n.params ∧
     n'.voted = n.voted ∧
     (¬ ok → n' = n) ∧
     (ok ∧ ¬ (match tr with | .local_ _ _ (.timeout _) => True | _ => False) →
       n'.time = n.time ∧ n'.sent = n.sent) ∧
     (match tr with
      | .local_ _ _ (.timeout ltime) =>
        ok →
          let time := if ltime > n.time then ltime else n.time
          n'.time = time ∧
          (if n.sent + n.params.duration0 < time then
            n'.sent = time ∧
            (st.sched.stable = true → ∀ d : Nat, d < st.nodes.length →
              voteEvent codec n.voted.get! src d st.sched.time ∈
                st'.sched.pendingm)
          else
            n'.sent = n.sent)
      | _ => True)) := by
  intro st' n ok
  obtain ⟨_, hlen, hsome, hpar, _, _, _, hvot, _⟩ :=
      invar_next crypto (addr := addr) codec cparams st tr h1
  have hn : NodeInvar crypto addr codec st n src := h1.1 src h2
  refine ⟨by simp only [st']; rw [hlen]; exact h2.1, by simp only [st']; rw
                                                         [hsome src h2.1]; exact
                                                         h2.2,
    hpar src h2, hvot src ⟨h2.1, h2.2, h3⟩, ?_⟩
  have hvn : n.voted.isNone = false := by
    revert h3; show n.voted.isSome = true → _; cases n.voted <;> simp
  have h3' : n.voted.isSome = true := h3
  by_cases hok : ok
  · obtain ⟨hd, htok⟩ := hok
    rcases tr with g | ⟨dest, ctx, l⟩
    · exact hd.elim
    · simp only at hd
      subst hd
      obtain ⟨hst, hsch⟩ := ok_step crypto (addr := addr) codec st dest ctx l htok h1.1
      have hn' : st'.nodes[dest]!.get! =
          (stepOf codec n (stepInput crypto st (.local_ dest ctx l))).1 := by
        simp only [st']; rw [hst]; rfl
      refine ⟨fun h => absurd ⟨rfl, htok⟩ h, ?_⟩
      rw [hn']
      cases l with
      | interrupt =>
        refine ⟨fun _ => ?_, trivial⟩
        rw [stepInput_local_of crypto (addr := addr) codec st dest ctx _ hn]
        simp only [stepOf, EnumeratedNetwork.transitionEvent]
        cases ctx.interrupt () with
        | wake pay => simp only [hvn, Bool.false_eq_true, ite_false]; exact
                       ⟨trivial, trivial⟩
        | noop => simp only; exact ⟨trivial, trivial⟩
      | timeout ltime =>
        refine ⟨fun h => absurd trivial h.2, fun _ => ?_⟩
        by_cases hr : n.sent + n.params.duration0 <
            (if ltime > n.time then ltime else n.time)
        · have hs2 : (stepOf codec n
              (stepInput crypto st (.local_ dest ctx (.timeout ltime)))).2 =
              some n.voted.get! := by
            rw [stepInput_local_of crypto (addr := addr) codec st dest ctx _ hn]
            simp only [stepOf, EnumeratedNetwork.transitionEvent, h3', ite_true, hr]
          rw [stepInput_local_of crypto (addr := addr) codec st dest ctx _ hn]
          simp only [stepOf, EnumeratedNetwork.transitionEvent, h3', ite_true, hr]
          refine ⟨by trivial, by trivial, fun hstab d hd => ?_⟩
          show _ ∈ (nextSt crypto addr codec st
              (.local_ dest ctx (.timeout ltime))).sched.pendingm
          rw [hsch, hs2]
          obtain ⟨a1, a2, _⟩ := schedHandle_facts st.sched
            (.local_ dest ctx (.timeout ltime) : CTransition Nonce)
          obtain ⟨_, _, _, _, _, _, _, _, ftx, _⟩ := schedTransmit_facts crypto (addr := addr)
            (EnumeratedNetwork.schedHandle st.sched
                (.local_ dest ctx (.timeout ltime) : CTransition Nonce))
            (outOf codec n (some n.voted.get!)) dest
          have hdn : d < n.params.dir.size := by
            show d < n.params.size
            rw [hn.1]; exact hd
          have hm :=
              ftx (EnumeratedNetwork.Transmission.mk (n.params.dir.address! d)
                (voteMsg codec dest n.voted.get!)
              [voteRaw codec n.voted.get!]) d ⟨?_, by rw [a1]; exact hstab⟩
              (EnumeratedNetwork.resolve_address! crypto _ _ hn.2.2.2.2.2.2.2.2.symm hdn)
          · rw [a2] at hm; exact hm
          · simp only [outOf, outTxs, Dafny.Set.mem_ofFn]
            refine ⟨d, by rw [hn.1]; exact hd, ?_⟩
            rw [hn.2.1]
        · rw [stepInput_local_of crypto (addr := addr) codec st dest ctx _ hn]
          simp only [stepOf, EnumeratedNetwork.transitionEvent, h3',
              ite_true, hr, ite_false]
          exact ⟨by trivial, by trivial⟩
      | message created msrc msg presigs =>
        refine ⟨fun _ => ?_, trivial⟩
        have hev : (stepInput crypto st
            (.local_ dest ctx (.message created msrc msg presigs))).evt =
            .message msg (EnumeratedNetwork.signMessages crypto presigs msrc) := rfl
        by_cases hc : Counts codec n (stepInput crypto st
            (.local_ dest ctx (.message created msrc msg presigs)))
        · have hc' :=
            count_records crypto codec (Private.mk st.nodes st.sched.signed) n _
            hc (by rw [stepInput_local_of crypto (addr := addr) codec st dest ctx _ hn]; rfl)
            hn.1 hn.2.2.2.2.1 hn.2.2.2.2.2.1
          simp only [stepOf, hev, hc, ite_true, hvn, Bool.false_eq_true,
              and_false, ite_false]
          exact ⟨hc'.2.2.2.2.2.2.1, hc'.2.2.2.2.2.2.2⟩
        · simp only [stepOf, hev, hc, ite_false]
          exact ⟨by trivial, by trivial⟩
  · have hne : (nextSt crypto addr codec st tr).nodes[src]? = st.nodes[src]? := by
      apply nextNodes_other
      rcases tr with g | ⟨dest, ctx, l⟩
      · simp
      · simp only
        rintro ⟨rfl, h⟩
        exact hok ⟨rfl, h⟩
    have heq : st'.nodes[src]! = st.nodes[src]! := by
      simp only [st', getElem!_def, hne]
    refine ⟨fun _ => by rw [heq], fun h => absurd h.1 hok, ?_⟩
    split
    · intro h; exact absurd h hok
    · trivial

theorem timerMeasure_eq (st st' : CState) (src : NodeID)
    (n n' : EpochVoteImplementation.Node) (base : Nat)
    (ht : st'.sched.time = st.sched.time)
    (hm : src ∈ st'.sched.donet ↔ src ∈ st.sched.donet)
    (hg : src ∈ st.sched.donet → st'.sched.donet.get! src =
        st.sched.donet.get! src)
    (hp : n'.params = n.params) (hs : n'.sent = n.sent)
    (htm : n'.time = n.time) :
    timerMeasure st' src n' base = timerMeasure st src n base := by
  unfold timerMeasure
  rw [ht, hp, hs, htm]
  by_cases h : src ∈ st.sched.donet
  · simp only [hm, h, hg h, true_and, ite_true]
  · simp only [hm, h, false_and, ite_false]

theorem fair_tick {Nonce : Type} (st : CState) (tr : CTransition Nonce) :
    SimpleNetwork.Fair .tickF st tr ↔
      (tr = .global .tick ∧ EnumeratedNetwork.TickOk st.sched st.nodes.length) := by
  rcases tr with g | ⟨_, _, _⟩
  · cases g <;> simp [SimpleNetwork.Fair]
  · simp [SimpleNetwork.Fair]

theorem timerMeasure_a (st : CState) (src : NodeID)
    (n : EpochVoteImplementation.Node)
    (base : Nat) (h : st.sched.time < n.params.duration0 + n.sent + 1) :
    timerMeasure st src n base =
      ((base + 2, n.params.duration0 + n.sent + 1 - st.sched.time),
          .tickF) := by
  simp only [timerMeasure, h, ite_true]

theorem timerMeasure_b (st : CState) (src : NodeID)
    (n : EpochVoteImplementation.Node)
    (base : Nat) (h : ¬ st.sched.time < n.params.duration0 + n.sent + 1)
    (hb : src ∈ st.sched.donet ∧ st.sched.donet.get! src ≥ st.sched.time) :
    timerMeasure st src n base = ((base + 1, 2), .tickF) := by
  simp only [timerMeasure, h, ite_false]
  rw [ite_eq_left_iff.mpr (fun h' => absurd hb h')]

theorem timerMeasure_c (st : CState) (src : NodeID)
    (n : EpochVoteImplementation.Node)
    (base : Nat) (h : ¬ st.sched.time < n.params.duration0 + n.sent + 1)
    (hb : ¬ (src ∈ st.sched.donet ∧ st.sched.donet.get! src ≥ st.sched.time)) :
    timerMeasure st src n base =
      ((base + 1, (if n.time < (if src ∈ st.sched.donet then 0 else 1) +
          (n.params.duration0 + n.sent) then
        (if src ∈ st.sched.donet then 0 else 1) +
            (n.params.duration0 + n.sent) - n.time
        else 0) + 1), .timeoutF src) := by
  simp only [timerMeasure, h, ite_false]
  rw [ite_eq_right_iff.mpr (fun h' => absurd h' hb)]

theorem timer_step {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (cparams : List (Option EpochVoteAPI.Parameters)) (st : CState)
    (tr : CTransition Nonce) (src : NodeID) (base : Nat)
    (h1 : InvarHelper crypto addr codec cparams st)
    (h2 : src < st.nodes.length ∧ st.nodes[src]!.isSome = true)
    (h3 : st.nodes[src]!.get!.voted.isSome = true)
    (h4 : let st' := nextSt crypto addr codec st tr
      let n := st.nodes[src]!.get!
      let ok :=
        (match tr with | .local_ dest _ _ => dest = src | .global _ => False) ∧
        EnumeratedNetwork.TransitionOk st tr
      src < st'.nodes.length ∧ st'.nodes[src]!.isSome = true ∧
      (let n' := st'.nodes[src]!.get!
       n'.params = n.params ∧
       n'.voted = n.voted ∧
       n'.sent = n.sent ∧
       (¬ ok → n' = n) ∧
       (ok ∧ ¬ (match tr with | .local_ _ _ (.timeout _) => True | _ => False) →
         n'.time = n.time) ∧
       (match tr with
        | .local_ _ _ (.timeout ltime) =>
          ok → n'.time = (if ltime > n.time then ltime else n.time) ∧
            ¬ (n.sent + n.params.duration0 < n'.time)
        | _ => True))) :
    let st' := nextSt crypto addr codec st tr
    let (amu, ctask) := timerMeasure st src st.nodes[src]!.get! base
    let (amu', ctask') := timerMeasure st' src st'.nodes[src]!.get! base
    Orders.NatNat amu' amu ∨
        (¬ SimpleNetwork.Fair ctask st tr ∧ amu = amu' ∧ ctask = ctask') := by
  intro st'
  obtain ⟨hl', hs', hp, hv, hsent, hnok, hnt, htmo⟩ := h4
  obtain ⟨_, htime', _, _, hdon, hdonT⟩ := net_step crypto (addr := addr) codec st tr
  obtain ⟨hinv', hlen, hsome, _⟩ := invar_next crypto (addr := addr) codec cparams st tr h1
  have hn : NodeInvar crypto addr codec st st.nodes[src]!.get! src := h1.1 src h2
  have hn' : NodeInvar crypto addr codec (nextSt crypto addr codec st tr)
      (nextSt crypto addr codec st tr).nodes[src]!.get! src := hinv'.1 src ⟨hl', hs'⟩
  have hnt0 : st.nodes[src]!.get!.time = stepTime st src := hn.2.2.2.2.2.2.1 h3
  have hnt1 : (nextSt crypto addr codec st tr).nodes[src]!.get!.time =
      stepTime (nextSt crypto addr codec st tr) src :=
    hn'.2.2.2.2.2.2.1 (by rw [hv]; exact h3)
  have hdle : src ∈ st.sched.donet → st.sched.donet.get! src ≤ st.sched.time :=
      h1.2.2.1.1 src
  have key : Orders.NatNat (timerMeasure (nextSt crypto addr codec st tr) src
      (nextSt crypto addr codec st tr).nodes[src]!.get! base).1
      (timerMeasure st src st.nodes[src]!.get! base).1 ∨
      (¬ SimpleNetwork.Fair (timerMeasure st src st.nodes[src]!.get! base).2 st
        tr ∧ (timerMeasure st src st.nodes[src]!.get! base).1 =
          (timerMeasure (nextSt crypto addr codec st tr) src
              (nextSt crypto addr codec st tr).nodes[src]!.get! base).1 ∧
        (timerMeasure st src st.nodes[src]!.get! base).2 =
          (timerMeasure (nextSt crypto addr codec st tr) src
              (nextSt crypto addr codec st tr).nodes[src]!.get! base).2) := by
    have hsrcl := h2.1
    have hsrcs := h2.2
    clear hn hn' hs' hl' hsome hlen hinv' h2 h3 h1 hv
    generalize st.nodes[src]!.get! = n at *
    generalize (nextSt crypto addr codec st tr).nodes[src]!.get! = n' at *
    generalize nextSt crypto addr codec st tr = S at *
    simp only [stepTime] at hnt0 hnt1
    have hsend : n'.params.duration0 + n'.sent = n.params.duration0 +
        n.sent := by rw [hp, hsent]
    by_cases htick : tr = .global .tick ∧
        EnumeratedNetwork.TickOk st.sched st.nodes.length
    ·
      obtain ⟨rfl, htok⟩ := htick
      have hnn : n' = n := hnok (fun h => h.1)
      subst n'
      have ht' : S.sched.time = st.sched.time + 1 := by
        rw [htime', ite_eq_left_iff.mpr (fun h => absurd ⟨rfl, htok⟩ h)]
      obtain ⟨hd1, hd2⟩ := hdon src (by simp)
      by_cases hA : st.sched.time < n.params.duration0 + n.sent + 1
      · rw [timerMeasure_a st src n base hA]
        by_cases hA' : S.sched.time < n.params.duration0 + n.sent + 1
        · rw [timerMeasure_a S src n base hA']
          left; right; refine ⟨rfl, ?_⟩
          show n.params.duration0 + n.sent + 1 - S.sched.time <
            n.params.duration0 + n.sent + 1 - st.sched.time
          tomega
        · left; left
          by_cases hB' : src ∈ S.sched.donet ∧
              S.sched.donet.get! src ≥ S.sched.time
          · rw [timerMeasure_b S src n base hA' hB'];
                show base + 1 < base + 2; tomega
          · rw [timerMeasure_c S src n base hA' hB'];
                show base + 1 < base + 2; tomega
      · have hA' : ¬ S.sched.time < n.params.duration0 + n.sent + 1 := by tomega
        by_cases hB : src ∈ st.sched.donet ∧
            st.sched.donet.get! src ≥ st.sched.time
        · have hB' :
              ¬ (src ∈ S.sched.donet ∧ S.sched.donet.get! src ≥ S.sched.time) :=
              by
            rintro ⟨_, h⟩; rw [hd2 hB.1] at h; have := hdle hB.1; tomega
          have hnT : n.time = st.sched.time := by
            rw [hnt0, ite_eq_left_iff.mpr (fun h => absurd hB.1 h)];
                have := hdle hB.1; tomega
          rw [timerMeasure_b st src n base hA hB, timerMeasure_c S src
              n base hA' hB']
          left; right; refine ⟨rfl, ?_⟩
          simp only [hd1, hB.1, ite_true, hnT]
          split_ifs <;> tomega
        · have hB' :
              ¬ (src ∈ S.sched.donet ∧ S.sched.donet.get! src ≥ S.sched.time) :=
              by
            rintro ⟨h1, h⟩; rw [hd1] at h1; rw [hd2 h1] at h; have :=
                                                               hdle h1; tomega
          rw [timerMeasure_c st src n base hA hB, timerMeasure_c S src
              n base hA' hB']
          right
          refine ⟨?_, ?_, rfl⟩
          · simp only [SimpleNetwork.Fair]
            intro h
            apply h
            refine ⟨hsrcl, fun hm => ?_⟩
            have := hdle hm
            by_contra hc
            exact hB ⟨hm, by tomega⟩
          · by_cases hm : src ∈ st.sched.donet
            · simp only [hd1, hm, ite_true]
            · simp only [hd1, hm, ite_false]
    · have ht' : S.sched.time = st.sched.time := by
        rw [htime', ite_eq_right_iff.mpr (fun h => absurd h htick)]
      have hnf : ¬ SimpleNetwork.Fair .tickF st tr :=
          fun h => htick ((fair_tick st tr).mp h)
      by_cases hto : ∃ ctx ltime, tr = .local_ src ctx (.timeout ltime) ∧
          ltime ≤ st.sched.time
      · obtain ⟨ctx, ltime, rfl, hle⟩ := hto
        have hok : (src = src) ∧ EnumeratedNetwork.TransitionOk st
            (.local_ src ctx (.timeout ltime) : CTransition Nonce) :=
              ⟨rfl, hsrcl, hsrcs, hle⟩
        obtain ⟨htm, hnr⟩ := htmo hok
        have hdT := hdonT hle
        have hmax : ltime ≤ n'.time ∧ n.time ≤ n'.time := by
          rw [htm]; split_ifs <;> tomega
        by_cases hA : st.sched.time < n.params.duration0 + n.sent + 1
        · have hA' : S.sched.time < n'.params.duration0 + n'.sent +
              1 := by rw [ht', hsend]; exact hA
          rw [timerMeasure_a st src n base hA, timerMeasure_a S src n' base hA']
          right; refine ⟨hnf, ?_, rfl⟩
          rw [ht', hsend]
        · have hA' : ¬ S.sched.time < n'.params.duration0 + n'.sent + 1 := by
            rw [ht', hsend]; exact hA
          by_cases hB : src ∈ st.sched.donet ∧
              st.sched.donet.get! src ≥ st.sched.time
          · have hnoins :
                ¬ (src ∉ st.sched.donet ∨ ltime > st.sched.donet.get! src) := by
              rintro (h | h)
              · exact h hB.1
              · have := hB.2; tomega
            rw [ite_eq_right_iff.mpr (fun h => absurd h hnoins)] at hdT
            have hnT : n.time = st.sched.donet.get! src := by
              rw [hnt0, ite_eq_left_iff.mpr (fun h => absurd hB.1 h)]
            have hn't : n'.time = n.time := by
              rw [htm, hnT]; split_ifs with h
              · exact absurd (Or.inr h) hnoins
              · rfl
            rw [timerMeasure_eq st S src n n' base ht' (by rw [hdT])
              (fun _ => by rw [hdT]) hp hsent
              hn't, timerMeasure_b st src n base hA hB]
            right; exact ⟨hnf, rfl, rfl⟩
          · rw [timerMeasure_c st src n base hA hB]
            by_cases hins : src ∉ st.sched.donet ∨
                ltime > st.sched.donet.get! src
            · rw [ite_eq_left_iff.mpr (fun h => absurd hins h)] at hdT
              have hle2 : n'.time ≤ n.params.duration0 + n.sent := by
                have := hnr; tomega
              have hB' : ¬ (src ∈ S.sched.donet ∧ S.sched.donet.get! src ≥
                  S.sched.time) := by
                rintro ⟨_, h⟩
                rw [hdT, Dafny.Map.get!_insert_self, ht'] at h
                tomega
              have hmem : src ∈ S.sched.donet := by rw [hdT]; simp
              rw [timerMeasure_c S src n' base hA' hB']
              left; right; refine ⟨rfl, ?_⟩
              simp only [hmem, ite_true, hsend]
              by_cases hm : src ∈ st.sched.donet
              · have hnT : n.time = st.sched.donet.get! src := by
                  rw [hnt0, ite_eq_left_iff.mpr (fun h => absurd hm h)]
                have hgt : ltime > st.sched.donet.get! src := by
                  rcases hins with h | h
                  · exact absurd hm h
                  · exact h
                simp only [hm, ite_true]
                split_ifs <;> tomega
              · have hnT : n.time = 0 := by
                  rw [hnt0, ite_eq_right_iff.mpr (fun h => absurd h hm)]
                simp only [hm, ite_false]
                split_ifs <;> tomega
            · have hnoins := hins
              rw [ite_eq_right_iff.mpr (fun h => absurd h hnoins)] at hdT
              have hm : src ∈ st.sched.donet := by
                by_contra h; exact hins (Or.inl h)
              have hnT : n.time = st.sched.donet.get! src := by
                rw [hnt0, ite_eq_left_iff.mpr (fun h => absurd hm h)]
              have hn't : n'.time = n.time := by
                rw [htm, hnT]; split_ifs with h
                · exact absurd (Or.inr h) hnoins
                · rfl
              rw [timerMeasure_eq st S src n n' base ht' (by rw [hdT])
                (fun _ => by rw [hdT]) hp hsent
                hn't, timerMeasure_c st src n base hA hB]
              right; refine ⟨?_, rfl, rfl⟩
              simp only [SimpleNetwork.Fair]
              intro h
              have hgt := (h ⟨hsrcl, fun hm' => by
                have :=
                    hdle hm'; by_contra hc; exact hB ⟨hm', by tomega⟩⟩).2.2 hm
              exact hins (Or.inr hgt)
      · have hnd := hdon src (by
          rcases tr with g | ⟨dest, ctx, l⟩
          · simp
          · cases l with
            | timeout ltime =>
              simp only
              rintro ⟨rfl, h⟩
              exact hto ⟨ctx, ltime, rfl, h⟩
            | _ => simp)
        have hn't : n'.time = n.time := by
          rcases tr with g | ⟨dest, ctx, l⟩
          · rw [hnok (fun h => h.1)]
          · by_cases hd : dest = src ∧
                EnumeratedNetwork.TransitionOk st (.local_ dest ctx l : CTransition Nonce)
            · obtain ⟨rfl, htok⟩ := hd
              apply hnt ⟨⟨rfl, htok⟩, ?_⟩
              cases l with
              | timeout ltime => exact absurd ⟨ctx, ltime, rfl, htok.2.2⟩ hto
              | _ => simp
            · rw [hnok hd]
        rw [timerMeasure_eq st S src n n' base ht' hnd.1 hnd.2 hp hsent hn't]
        right; refine ⟨?_, rfl, rfl⟩
        by_cases hA : st.sched.time < n.params.duration0 + n.sent + 1
        · rw [timerMeasure_a st src n base hA]; exact hnf
        · by_cases hB : src ∈ st.sched.donet ∧
              st.sched.donet.get! src ≥ st.sched.time
          · rw [timerMeasure_b st src n base hA hB]; exact hnf
          · rw [timerMeasure_c st src n base hA hB]
            simp only [SimpleNetwork.Fair]
            intro h
            have h' := h ⟨hsrcl, fun hm' => by
                have := hdle hm'; by_contra hc; exact hB ⟨hm', by tomega⟩⟩
            rcases tr with g | ⟨dest, ctx, l⟩
            · exact h'
            · cases l with
              | timeout ltime =>
                obtain ⟨hd, hlt, _⟩ := h'
                subst hd
                exact hto ⟨ctx, ltime, rfl, hlt⟩
              | _ => exact h'
  revert key
  rcases timerMeasure st src st.nodes[src]!.get! base with ⟨amu, ctask⟩
  rcases timerMeasure (nextSt crypto addr codec st tr) src
    (nextSt crypto addr codec st tr).nodes[src]!.get! base with ⟨amu', ctask'⟩
  exact id

def CtxOk {Nonce : Type} (st : CState) (tr : CTransition Nonce) : Prop :=
  match tr with
  | .local_ dest ctx _ =>
    dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true →
      ∀ id, id ∈ castOf st.nodes →
        ctx.checkPayload ((castOf st.nodes).get! id) () = true
  | .global _ => True

theorem deliver_counts {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (cparams : List (Option EpochVoteAPI.Parameters)) (st : CState)
    (tr : CTransition Nonce) (s : NodeID) (d : NodeID)
    (created0 : Nat) (h1 : Codec.Invertible codec)
    (h2 : InvarHelper crypto addr codec cparams st)
    (h3 : s < st.nodes.length ∧ st.nodes[s]!.isSome = true ∧
      st.nodes[s]!.get!.voted.isSome = true)
    (h4 : d < st.nodes.length ∧ st.nodes[d]!.isSome = true)
    (h5 : s ∉ st.nodes[d]!.get!.votes)
    (h6 : voteEvent codec st.nodes[s]!.get!.voted.get! s d created0 ∈
        st.sched.pendingm) (h7 : SimpleNetwork.Fair
      (.messageF (voteEvent codec st.nodes[s]!.get!.voted.get! s d created0)) st
        tr) (h8 : CtxOk st tr) :
    let st' := nextSt crypto addr codec st tr
    d < st'.nodes.length ∧ st'.nodes[d]!.isSome = true ∧
      s ∈ st'.nodes[d]!.get!.votes := by
  intro st'
  obtain ⟨_, hlen, hsome, _⟩ := invar_next crypto (addr := addr) codec cparams st tr h2
  refine ⟨by simp only [st']; rw [hlen]; exact h4.1, by simp only [st']; rw
                                                         [hsome d h4.1]; exact
                                                         h4.2,
    ?_⟩
  have hf := h7 h6
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact hf.elim
  cases l with
  | message created src msg presigs =>
    obtain ⟨hd, _, hs, hm, hps⟩ := hf
    simp only [voteEvent] at hd hs hm hps
    subst dest src msg
    have htok : EnumeratedNetwork.TransitionOk st (.local_ d ctx (.message created s
        (voteMsg codec s st.nodes[s]!.get!.voted.get!) presigs) :
          CTransition Nonce) :=
      ⟨h4.1, h4.2, trivial⟩
    obtain ⟨hst, _⟩ := ok_step crypto (addr := addr) codec st d ctx _ htok h2.1
    simp only [st']
    rw [hst]
    simp only [Option.get!_some]
    have hpl : presigs.length = 1 := by
      have := EnumeratedNetwork.presigsMessages_spec presigs
      rw [hps] at this; simpa using this.symm
    obtain ⟨p, rfl⟩ : ∃ p, presigs = [p] := by
      match presigs, hpl with
      | [p], _ => exact ⟨p, rfl⟩
    have hp1 : p.1 = voteRaw codec st.nodes[s]!.get!.voted.get! := by
      have := congrArg (·[0]?) hps
      simpa [EnumeratedNetwork.presigsMessages, Dafny.Seq.gen] using this
    rw [stepInput_local_of crypto (addr := addr) codec st d ctx _ (h2.1 d h4)]
    simp only [stepOf, EnumeratedNetwork.transitionEvent]
    have hsig : EnumeratedNetwork.signMessages crypto [p] s =
        [crypto.sig (s, p.1, p.2)] := rfl
    have hver : verifier crypto (Private.mk st.nodes st.sched.signed) s
        (voteRaw codec st.nodes[s]!.get!.voted.get!) (crypto.sig (s, p.1, p.2))
          () = true := by
      simp only [verifier, EnumeratedNetwork.nodeVerify_eq_true_iff, EnumeratedNetwork.verify,
        decide_eq_true_eq]
      refine ⟨by simpa [EnumeratedNetwork.honestNodes] using h3.1, ⟨p.2, by rw [hp1]⟩,
        fun _ => ?_⟩
      have := h2.2.2.1.2.2 _ 0 ⟨h6, by simp [voteEvent]⟩
      simpa [voteEvent] using this
    obtain ⟨_, _, hpay, hc1, hc2⟩ :=
      honest_record_authentic crypto codec st s _ _ h2.2.1 h1
      ⟨h3.1, h3.2.1⟩ hver
    have hcp := h8 h4 s hc1
    rw [hc2] at hcp
    have hn : NodeInvar crypto addr codec st st.nodes[d]!.get! d := h2.1 d h4
    have hcount : Counts codec st.nodes[d]!.get!
        { sys := EnumeratedNetwork.nodeProcedures crypto st.nodes[d]!.get!.params.dir
            (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed (stepTime st d),
          env := ∅, ctx := ctx,
          evt :=
            Runtime.Event.message (voteMsg codec s st.nodes[s]!.get!.voted.get!)
            (EnumeratedNetwork.signMessages crypto [p] s) } := by
      simp only [Counts, voteMsg, decodes codec _ h1, hsig, voteRaw]
      refine ⟨h5, by rw [hn.1]; exact h3.1, rfl, ?_⟩
      exact ⟨hver, hcp⟩
    simp only [hcount, ite_true]
    have hv : s ∈ (countNode codec st.nodes[d]!.get!
        { sys := EnumeratedNetwork.nodeProcedures crypto st.nodes[d]!.get!.params.dir
            (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed (stepTime st d),
          env := ∅, ctx := ctx,
          evt :=
            Runtime.Event.message (voteMsg codec s st.nodes[s]!.get!.voted.get!)
            (EnumeratedNetwork.signMessages crypto [p] s) }).votes := by
      simp only [countNode, voteMsg, decodes codec _ h1, Dafny.Map.mem_insert]
      simp
    have key : ∀ (c : Prop) [Decidable c]
        (a b : EpochVoteImplementation.Node × Option Runtime.Message),
        s ∈ a.1.votes → s ∈ b.1.votes → s ∈ (if c then a else b).1.votes := by
      intro c _ a b ha hb; split <;> assumption
    apply key <;> exact hv
  | _ => exact hf.elim

def CertifyCtx {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (cparams : List (Option EpochVoteAPI.Parameters)) (st : CState)
    (tr : CTransition Nonce) : Prop :=
  CtxOk st tr ∧
  Codec.Invertible codec ∧
  InvarHelper crypto addr codec cparams st ∧
  AbstractEpochVote.CertifyEnabled (aState codec cparams st)

theorem certifyCtx_facts {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (cparams : List (Option EpochVoteAPI.Parameters)) (st : CState)
    (tr : CTransition Nonce) (h : CertifyCtx crypto addr codec cparams st tr) :
    CertActive st := by
  obtain ⟨_, _, hI, hce⟩ := h
  obtain ⟨hav, hsc, hst⟩ := (AbstractEpochVote.certifyEnabled_iff _).1 hce
  refine ⟨hst, fun id ⟨hid, hs⟩ => ?_, fun id ⟨hid, hs⟩ => ?_⟩
  · have hl := (a_nodeAt codec cparams st id)
    have := hav id ⟨by rw [hl.1]; exact hid, by rw [hl.2.1 hid]; exact hs⟩
    rw [hl.2.2 ⟨hid, hs⟩] at this
    exact this
  · have hl := (a_nodeAt codec cparams st id)
    cases hc : st.nodes[id]!.get!.cert with
    | none => rfl
    | some c =>
      exfalso; apply hsc
      refine ⟨id, by rw [hl.1]; exact hid, by rw [hl.2.1 hid]; exact hs, ?_⟩
      have hn := hI.1 id ⟨hid, hs⟩
      rw [hl.2.2 ⟨hid, hs⟩, hl.1, interpret_cert codec _ _ hn.2.2.2.2.1.2.1
        hn.2.2.2.2.2.1, hc]; rfl

theorem certify_pending {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (cparams : List (Option EpochVoteAPI.Parameters)) (st : CState)
    (tr : CTransition Nonce) (s : NodeID) (d : NodeID)
    (h1 : Codec.Invertible codec) (h2 : InvarHelper crypto addr codec cparams st)
    (h3 : s < st.nodes.length ∧ st.nodes[s]!.isSome = true ∧
      st.nodes[s]!.get!.voted.isSome = true)
    (h4 : d < st.nodes.length ∧ st.nodes[d]!.isSome = true)
    (h5 : s ∉ st.nodes[d]!.get!.votes) (h6 : CtxOk st tr)
    (h7 : let st' := nextSt crypto addr codec st tr
      d < st'.nodes.length ∧ st'.nodes[d]!.isSome = true ∧
           s ∉ st'.nodes[d]!.get!.votes)
    (h8 : (voteCreated codec st.nodes[s]!.get!.voted.get! s d
        st.sched.pendingm).card > 0) :
    let st' := nextSt crypto addr codec st tr
    let pay := st.nodes[s]!.get!.voted.get!
    let created := voteCreated codec pay s d st.sched.pendingm
    let created' := voteCreated codec pay s d st'.sched.pendingm
    let e := voteEvent codec pay s d (Set_.min_ created)
    created'.card > 0 ∧
    Set_.min_ created' = Set_.min_ created ∧
    ¬ SimpleNetwork.Fair (.messageF e) st tr := by
  intro st' pay created created' e
  obtain ⟨_, _, hkeep, hnew, _, _⟩ := net_step crypto (addr := addr) codec st tr
  obtain ⟨y0, hy0⟩ := Finset.card_pos.mp h8
  have hfirst : Set_.min_ created ∈ created := (min_le created y0 hy0).1
  have he : e ∈ st.sched.pendingm :=
      (voteCreated_in codec pay s d _ _).mp hfirst
  have hnf : ¬ SimpleNetwork.Fair (.messageF e) st tr := by
    intro hf
    have :=
        deliver_counts crypto (addr := addr) codec cparams st tr s d (Set_.min_ created) h1 h2
        h3 h4 h5 he hf h6
    exact h7.2.2 this.2.2
  have he' : e ∈ st'.sched.pendingm := by
    apply hkeep e ⟨he, ?_⟩
    rintro ⟨hm, heq⟩
    apply hnf
    intro _
    rcases tr with g | ⟨dest, ctx, l⟩
    · exact hm.elim
    · cases l with
      | message created src msg presigs =>
        rw [heq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | _ => exact hm.elim
  have hfirst' : Set_.min_ created ∈ created' :=
      (voteCreated_in codec pay s d _ _).mpr he'
  refine ⟨Finset.card_pos.mpr ⟨_, hfirst'⟩, min_eq created' _ hfirst'
      (fun y hy => ?_), hnf⟩
  have hy := (voteCreated_in codec pay s d _ _).mp hy
  by_cases hold : voteEvent codec pay s d y ∈ st.sched.pendingm
  · exact (min_le created y ((voteCreated_in codec pay s d _ _).mpr hold)).2
  · have hc := hnew _ ⟨hy, hold⟩
    have hle := h2.2.2.1.2.1 e he
    simp only [voteEvent, e] at hc hle
    omega

theorem certifyMeasure_off (codec : Codec.Bytes EpochVoteAPI.Message)
    (st : CState) (h : ¬ CertActive st) : certifyMeasure codec st =
      ((0, 0), .stabilizeF) := by
  unfold certifyMeasure
  dsimp only
  rw [ite_eq_left_iff.mpr (fun h' => absurd (not_not.mp h').1 h)]

theorem certifyMeasure_on (codec : Codec.Bytes EpochVoteAPI.Message)
    (st : CState) (hA : CertActive st)
    (hd : target st.nodes < st.nodes.length ∧
        st.nodes[target st.nodes]!.isSome = true)
    (hm : (missing st.nodes (target st.nodes)).card > 0)
    (hs : Set_.min_ (missing st.nodes (target st.nodes)) < st.nodes.length ∧
      st.nodes[Set_.min_ (missing st.nodes (target st.nodes))]!.isSome = true)
    (hv : st.nodes[Set_.min_
        (missing st.nodes (target st.nodes))]!.get!.voted.isSome = true) :
    certifyMeasure codec st = (if (voteCreated codec st.nodes[Set_.min_
            (missing st.nodes (target st.nodes))]!.get!.voted.get!
            (Set_.min_ (missing st.nodes (target st.nodes))) (target st.nodes)
            st.sched.pendingm).card > 0 then
        ((3 * (missing st.nodes (target st.nodes)).card, 0),
          .messageF (voteEvent codec st.nodes[Set_.min_
                (missing st.nodes (target st.nodes))]!.get!.voted.get!
            (Set_.min_ (missing st.nodes (target st.nodes))) (target st.nodes)
            (Set_.min_ (voteCreated codec st.nodes[Set_.min_
                  (missing st.nodes (target st.nodes))]!.get!.voted.get!
              (Set_.min_ (missing st.nodes (target st.nodes))) (target st.nodes)
              st.sched.pendingm))))
      else
        timerMeasure st (Set_.min_ (missing st.nodes (target st.nodes)))
          st.nodes[Set_.min_ (missing st.nodes (target st.nodes))]!.get!
          (3 * (missing st.nodes (target st.nodes)).card)) := by
  unfold certifyMeasure
  dsimp only
  rw [ite_eq_right_iff.mpr (fun h' => absurd ⟨hA, hd⟩ h')]
  rw [ite_eq_right_iff.mpr (fun h' => by
    rcases h' with h' | h'
    · omega
    · exact absurd hs h')]
  simp only [hv, ite_true]

private theorem timerMeasure_fst_bounds (st : CState) (src : NodeID)
    (n : EpochVoteImplementation.Node) (base : Nat) :
    base + 1 ≤ (timerMeasure st src n base).1.1 ∧
      (timerMeasure st src n base).1.1 ≤ base + 2 := by
  have : (timerMeasure st src n base).1.1 =
      if st.sched.time < n.params.duration0 + n.sent +
        1 then base + 2 else base + 1 := by
    unfold timerMeasure
    dsimp only
    split_ifs <;> rfl
  rw [this]
  split <;> omega

theorem certifyMeasure_le (codec : Codec.Bytes EpochVoteAPI.Message)
    (st : CState) : (certifyMeasure codec st).1.1 ≤
      3 * (missing st.nodes (target st.nodes)).card + 2 := by
  unfold certifyMeasure
  dsimp only
  split
  · exact Nat.zero_le _
  split
  · exact Nat.zero_le _
  split <;> split
  all_goals first
      | exact Nat.le_add_right _ _ | exact (timerMeasure_fst_bounds _ _ _ _).2

theorem certify_task {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (cparams : List (Option EpochVoteAPI.Parameters)) (st : CState)
    (tr : CTransition Nonce) (h : CertifyCtx crypto addr codec cparams st tr) :
    let st' := nextSt crypto addr codec st tr
    let (amu, ctask) := certifyMeasure codec st
    let (amu', ctask') := certifyMeasure codec st'
    Orders.NatNat amu' amu ∨
      (¬ SimpleNetwork.Fair ctask st tr ∧ amu = amu' ∧ ctask = ctask') := by
  intro st'
  have hA := certifyCtx_facts crypto (addr := addr) codec cparams st tr h
  obtain ⟨hctx, hcodec, hinv, _⟩ := h
  obtain ⟨hd, hmpos⟩ := missing_nonempty crypto (addr := addr) codec cparams st hinv hA
  obtain ⟨_, hlen, hsome, _, hhon, _, _, hvot, hkeys⟩ :=
      invar_next crypto (addr := addr) codec cparams st tr hinv
  obtain ⟨y0, hy0⟩ := Finset.card_pos.mp hmpos
  have hsM := (min_le _ y0 hy0).1
  have hsl : Set_.min_ (missing st.nodes (target st.nodes)) < st.nodes.length ∧
      st.nodes[Set_.min_ (missing st.nodes (target st.nodes))]!.isSome =
        true := by
    have :=
        hsM; simp only [missing, Finset.mem_filter, Finset.mem_range] at this
    exact ⟨this.1, this.2.1⟩
  have hsv := hA.2.1 _ hsl
  have hT' : target (nextSt crypto addr codec st tr).nodes = target st.nodes := by
    simp only [target, hhon]
  have hlow : (certifyMeasure codec st).1.1 ≥ 3 *
      (missing st.nodes (target st.nodes)).card := by
    rw [certifyMeasure_on codec st hA hd hmpos hsl hsv]
    split_ifs
    · exact le_refl _
    · exact Nat.le_of_succ_le (timerMeasure_fst_bounds _ _ _ _).1
  have key : Orders.NatNat (certifyMeasure codec (nextSt crypto addr codec st tr)).1
      (certifyMeasure codec st).1 ∨
      (¬ SimpleNetwork.Fair (certifyMeasure codec st).2 st tr ∧
        (certifyMeasure codec st).1 =
          (certifyMeasure codec (nextSt crypto addr codec st tr)).1 ∧
        (certifyMeasure codec st).2 =
          (certifyMeasure codec (nextSt crypto addr codec st tr)).2) := by
    by_cases hA' : CertActive (nextSt crypto addr codec st tr)
    · have hsub : missing (nextSt crypto addr codec st tr).nodes (target st.nodes) ⊆
          missing st.nodes (target st.nodes) := by
        intro x hx
        simp only [missing, Finset.mem_filter, Finset.mem_range] at hx ⊢
        rw [hlen] at hx
        rw [hsome x hx.1] at hx
        refine ⟨hx.1, hx.2.1, fun hm => hx.2.2 ?_⟩
        have := hkeys _ hd (by simpa using hm)
        simpa using this
      by_cases heq :
          missing (nextSt crypto addr codec st tr).nodes (target st.nodes) =
          missing st.nodes (target st.nodes)
      · have hd' : target (nextSt crypto addr codec st tr).nodes <
            (nextSt crypto addr codec st tr).nodes.length ∧
            (nextSt crypto addr codec st tr).nodes[target
              (nextSt crypto addr codec st tr).nodes]!.isSome = true := by
          rw [hT', hlen, hsome _ hd.1]; exact hd
        have hm' : (missing (nextSt crypto addr codec st tr).nodes
            (target (nextSt crypto addr codec st tr).nodes)).card > 0 := by
          rw [hT', heq]; exact hmpos
        have hsl' : Set_.min_ (missing (nextSt crypto addr codec st tr).nodes
              (target (nextSt crypto addr codec st tr).nodes)) <
                (nextSt crypto addr codec st tr).nodes.length ∧
            (nextSt crypto addr codec st tr).nodes[Set_.min_
              (missing (nextSt crypto addr codec st tr).nodes
              (target (nextSt crypto addr codec st tr).nodes))]!.isSome = true := by
          rw [hT', heq, hlen, hsome _ hsl.1]; exact hsl
        have hvv : (nextSt crypto addr codec st tr).nodes[Set_.min_ (missing st.nodes
            (target st.nodes))]!.get!.voted =
            st.nodes[Set_.min_
                (missing st.nodes (target st.nodes))]!.get!.voted :=
          hvot _ ⟨hsl.1, hsl.2, hsv⟩
        have hsv' : (nextSt crypto addr codec st tr).nodes[Set_.min_
            (missing (nextSt crypto addr codec st tr).nodes
            (target (nextSt crypto addr codec st tr).nodes))]!.get!.voted.isSome =
              true := by
          rw [hT', heq, hvv]; exact hsv
        rw [certifyMeasure_on codec _ hA' hd' hm' hsl' hsv',
            certifyMeasure_on codec st hA hd hmpos hsl hsv]
        simp only [hT', heq, hvv]
        have hsn : Set_.min_ (missing st.nodes (target st.nodes)) ∉
            st.nodes[target st.nodes]!.get!.votes := by
          have := hsM; simp only [missing, Finset.mem_filter, Finset.mem_range]
              at this
          exact this.2.2
        have hsn' : Set_.min_ (missing st.nodes (target st.nodes)) ∉
            (nextSt crypto addr codec st tr).nodes[target st.nodes]!.get!.votes := by
          have : Set_.min_ (missing st.nodes (target st.nodes)) ∈
              missing (nextSt crypto addr codec st tr).nodes (target st.nodes) := by
            rw [heq]; exact hsM
          simp only [missing, Finset.mem_filter, Finset.mem_range] at this
          exact this.2.2
        have h7 : target st.nodes < (nextSt crypto addr codec st tr).nodes.length ∧
            (nextSt crypto addr codec st tr).nodes[target st.nodes]!.isSome = true ∧
            Set_.min_ (missing st.nodes (target st.nodes)) ∉
              (nextSt crypto addr codec st tr).nodes[target st.nodes]!.get!.votes :=
          ⟨by rw [hlen]; exact hd.1, by rw [hsome _ hd.1]; exact hd.2, hsn'⟩
        by_cases hc : (voteCreated codec st.nodes[Set_.min_
                (missing st.nodes (target st.nodes))]!.get!.voted.get!
            (Set_.min_ (missing st.nodes (target st.nodes))) (target st.nodes)
            st.sched.pendingm).card > 0
        · obtain ⟨hc1, hc2, hnf⟩ :=
            certify_pending crypto (addr := addr) codec cparams st tr _ _ hcodec hinv
            ⟨hsl.1, hsl.2, hsv⟩ hd hsn hctx h7 hc
          simp only [hc, hc1, hc2, ite_true]
          right; exact ⟨hnf, by trivial, by trivial⟩
        · by_cases hc' : (voteCreated codec st.nodes[Set_.min_
                  (missing st.nodes (target st.nodes))]!.get!.voted.get!
              (Set_.min_ (missing st.nodes (target st.nodes))) (target st.nodes)
              (nextSt crypto addr codec st tr).sched.pendingm).card > 0
          · simp only [hc, hc', ite_true, ite_false]
            left; left
            exact (timerMeasure_fst_bounds _ _ _ _).1
          · simp only [hc, hc', ite_false]
            have hss := src_step crypto (addr := addr) codec cparams st tr _ hinv hsl hsv
            have hd1 := hd.1
            have hstab := hA.1
            clear hsub heq hd' hm' hsl' hsv' hc hvv hsn hsn' h7 hlow
                hy0 hsM hA' hctx
            generalize 3 * (missing st.nodes (target st.nodes)).card = base at *
            generalize Set_.min_ (missing st.nodes (target st.nodes)) = s at *
            generalize target st.nodes = d at *
            obtain ⟨l1, l2, hp, hv, hnok, hnt, htm⟩ := hss
            have ht :=
                timer_step crypto (addr := addr) codec cparams st tr s base hinv hsl hsv (by
                refine ⟨l1, l2, hp, hv, ?_, hnok, fun h => (hnt h).1, ?_⟩
                · rcases tr with g | ⟨dest, ctx, l⟩
                  · rw [hnok (fun h => h.1)]
                  · by_cases hok : dest = s ∧ EnumeratedNetwork.TransitionOk st
                        (.local_ dest ctx l : CTransition Nonce)
                    · cases l with
                      | timeout ltime =>
                        obtain ⟨_, hif⟩ := htm hok
                        by_cases hr : st.nodes[s]!.get!.sent +
                            st.nodes[s]!.get!.params.duration0 <
                            (if ltime > st.nodes[s]!.get!.time then
                                ltime else st.nodes[s]!.get!.time)
                        · simp only [hr, ↓reduceIte] at hif
                          exfalso; apply hc'
                          apply Finset.card_pos.mpr
                          exact ⟨_, (voteCreated_in codec _ s d _ _).mpr
                              (hif.2 hstab d hd1)⟩
                        · simp only [hr, ↓reduceIte] at hif
                          exact hif
                      | _ => exact (hnt ⟨hok, by simp⟩).2
                    · rw [hnok hok]
                · rcases tr with g | ⟨dest, ctx, l⟩
                  · trivial
                  · cases l with
                    | timeout ltime =>
                      intro hok
                      obtain ⟨ht1, hif⟩ := htm hok
                      refine ⟨ht1, ?_⟩
                      by_cases hr : st.nodes[s]!.get!.sent +
                          st.nodes[s]!.get!.params.duration0 <
                          (if ltime > st.nodes[s]!.get!.time then
                              ltime else st.nodes[s]!.get!.time)
                      · simp only [hr, ↓reduceIte] at hif
                        exfalso; apply hc'
                        apply Finset.card_pos.mpr
                        exact ⟨_, (voteCreated_in codec _ s d _ _).mpr
                            (hif.2 hstab d hd1)⟩
                      · rw [ht1]; exact hr
                    | _ => trivial)
            dsimp only at ht
            revert ht
            rcases timerMeasure st s st.nodes[s]!.get! base with ⟨a, b⟩
            rcases timerMeasure (nextSt crypto addr codec st tr) s
              (nextSt crypto addr codec st tr).nodes[s]!.get! base with ⟨a', b'⟩
            exact id
      · have hlt :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, heq⟩)
        have hle := certifyMeasure_le codec (nextSt crypto addr codec st tr)
        rw [hT'] at hle
        left; left; omega
    · rw [certifyMeasure_off codec _ hA']
      left; left; show 0 < _; omega
  revert key
  rcases certifyMeasure codec st with ⟨amu, ctask⟩
  rcases certifyMeasure codec (nextSt crypto addr codec st tr) with ⟨amu', ctask'⟩
  exact id

theorem task_ok {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (cparams : List (Option EpochVoteAPI.Parameters))
    (atask : AbstractEpochVote.Task) (st : CState) (tr : CTransition Nonce)
    (h : Codec.Invertible codec) :
    ProofBuilder.ReducedConditionsTaskAt crypto addr codec cparams
      Orders.NatNat interpretExtra
      interpretNode (fun _ => interpretTransition crypto addr) measure_ (Invar crypto addr)
        EpochVoteImplementation.program
      (AbstractEpochVote.Fair (privateCall crypto codec) crypto codec)
      AbstractEpochVote.ContextStep atask st tr := by
  intro ⟨hinv, hcs⟩
  have hinv' : InvarHelper crypto addr codec cparams st := hinv
  have hctx : CtxOk st tr := by
    rcases tr with g | ⟨dest, ctx, l⟩
    · trivial
    · intro hd id hid
      have hb : NetworkAbstraction.filterTransition st
          (.local_ dest ctx l : CTransition Nonce) = .local_ dest ctx l := by
        simp [NetworkAbstraction.filterTransition]
      have := hcs
      simp only [AbstractEpochVote.ContextStep, hb] at this
      erw [castOf_aState] at this
      have hl := a_nodeAt codec cparams st dest
      exact this ⟨_,
        honestNode_of_guard (nodes := (aState codec cparams st).nodes)
        ⟨by rw [hl.1]; exact hd.1, by rw [hl.2.1 hd.1]; exact hd.2⟩⟩ id hid
  by_cases hen : AbstractEpochVote.CertifyEnabled (aState codec cparams st)
  · right
    exact certify_task crypto (addr := addr) codec cparams st tr ⟨hctx, h, hinv', hen⟩
  · left
    intro hen'
    exact (hen hen').elim

theorem reachable {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes EpochVoteAPI.Message)
    (cparams : List (Option EpochVoteAPI.Parameters)) (h1 : ParamsFull cparams)
    (hD : ProofBuilder.Params.DirectoryAt EpochVoteAPI.Parameters.dir
      (crypto.directory addr) cparams) (h2 : Codec.Invertible codec) :
    ProofBuilder.ReducedConditions crypto addr codec cparams (refinement crypto addr)
      (ProofBuilder.networkProgram EpochVoteImplementation.leaf)
        EpochVoteImplementation.interface
      AbstractEpochVote.spec (privateCall crypto)
        AbstractEpochVote.contextStep := by
  refine ⟨Orders.natNat_spec, queryEquivalence_relation,
    query_compatible crypto codec, programHandleValid crypto codec, fun st =>
      state_ok crypto (addr := addr) codec cparams st h1 hD,
    fun st id evt => query_init crypto (addr := addr) codec cparams st id evt h1 hD h2,
    fun st tr ⟨hinv, _⟩ => ⟨(invar_next crypto (addr := addr) codec cparams st tr hinv).1,
      extra_next crypto (addr := addr) codec cparams st tr hinv, nodes_next crypto (addr := addr) codec
        cparams st tr hinv⟩,
    fun st tr id evt => query_next crypto (addr := addr) codec cparams st tr id evt h2,
    fun atask st tr => task_ok crypto (addr := addr) codec cparams atask st tr h2⟩

noncomputable def proof {Nonce : Type} :
    ProofBuilder.Leaf EpochVoteImplementation.Node Nonce (Nat × Nat)
          (AbstractEpochVote.sig (Codec.Bytes EpochVoteAPI.Message →
          AbstractEpochVote.PrivateCall Private) Private
            EpochVoteAPI.Message) :=
  { prog := EpochVoteImplementation.leaf,
    spec := AbstractEpochVote.proofSpec,
    priv := privateCall,
    rte := refinement,
    ImplParamsOk := EpochVoteImplementation.implParamsOkAt,
    ContextStep := AbstractEpochVote.contextStep }

theorem proof_ok {Nonce : Type} :
    ProofBuilder.LeafOk (proof (Nonce := Nonce)) := by
  refine ⟨codec_invertible, ?_, ?_, fun crypto addr codec params hI ⟨hok, hc⟩ =>
    reachable crypto (addr := addr) codec params (ParamsFull.of_agree hok hI.1) hI.2 hc⟩
  · intro codec params input he
    simp only [ProofBuilder.networkProgram, proof, EpochVoteImplementation.leaf,
      EpochVoteImplementation.handle, EpochVoteImplementation.handleHelper,
      Runtime.Input.atNodes]
    match h : input.evt, he with
    | .timeout t, _ => simp [EpochVoteImplementation.init]
  · intro params node h
    simpa [ProofBuilder.networkProgram, proof, EpochVoteImplementation.leaf,
      EpochVoteImplementation.empty] using h

theorem proof_from {Nonce : Type} :
    ProofBuilderImplementation.LeafFrom ProofBuilder.Params.UI
      (proof (Nonce := Nonce)) :=
  ⟨proof_ok, fun _ _ h => EpochVoteImplementation.implParamsOk_of_ui h⟩

end EpochVoteRemoveNetwork
