import Lib4.Pbft3.ParamsQuorum
import Lib4.Pbft3.EpochMultiviewAPI
import Framework.Link.Spec

open Runtime (NodeID Event Signature)
open ProtocolDefinitions (ViewProof)
open EnumeratedNetwork (Cryptosystem)

open Classical

namespace AbstractEpochs

variable {Private T Message Nonce : Type}

abbrev Parameters := EpochMultiviewAPI.PublicParameters

structure Node where
  voted : Set Nat
  counted : Set (Nat × Runtime.Message)
  deriving Inhabited

structure ExtraState (Private : Type) where
  params : Parameters
  priv : Private
  certs : Set Nat
  cast : Nat → Dafny.Map NodeID Runtime.Message

abbrev State (Private : Type) :=
    ProofBuilder.AbstractState (ExtraState Private) Node

structure ExtraTransition (Private : Type) where
  priv : Private

abbrev Transition (Private Nonce : Type) :=
  AbstractNetwork.Transition EpochMultiviewAPI.Context Nonce
    (ExtraTransition Private)

inductive Task where
  | certifyF (epoch : Nat)
  deriving DecidableEq, Inhabited

def Task.epoch : Task → Nat
  | .certifyF epoch => epoch

abbrev sig (PC Private M : Type) :
    ProofBuilder.Sig EpochMultiviewAPI.Parameters PC M where
  ExtraState := ExtraState Private
  ExtraTransition := ExtraTransition Private
  Node := Node
  Context := EpochMultiviewAPI.Context
  Query := EpochMultiviewAPI.Query
  Task := Task
  Pub := Parameters
  toPublic := EpochMultiviewAPI.Parameters.toPublicParameters
  paramsOf := (·.params)

abbrev Vertex (PC Private Message Nonce : Type) :=
  ProofBuilder.Vertex (sig PC Private Message) Nonce

abbrev Records := List (NodeID × Runtime.Message)

structure PrivateCall (Private : Type) where
  records : Private → Nat → ViewProof → Option Records
  Check : Private → EpochMultiviewAPI.CheckPayloadAtQ → Nat → ViewProof → Prop
  certificate : Private → EpochMultiviewAPI.CheckPayloadAtQ → NodeID →
    Runtime.Message → List Signature → Option (Nat × ViewProof)
  amplifies : Private → EpochMultiviewAPI.CheckPayloadAtQ → NodeID →
    Runtime.Message → List Signature → Option Nat
  instance_ : Runtime.Message → Option Nat
  counts : Private → NodeID → Runtime.Message → List Signature →
    Option (Nat × Runtime.Message)

def at_ (checkPayload : EpochMultiviewAPI.CheckPayloadAtQ) (epoch : Nat) :
    EpochMultiviewAPI.CheckPayloadQ :=
  fun (pay : Runtime.Message) => checkPayload epoch pay

def ContextStep (st : State Private) (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx _ =>
    (∃ node : Node, HonestNode st.nodes dest node) →
      ∀ e id, id ∈ st.extra.cast e →
        ctx.checkPayload e ((st.extra.cast e).get! id) () = true
  | .global _ => True

def contextStep : (sig (Codec.Bytes Message → PrivateCall Private) Private
      Message).ContextStep Nonce :=
  some fun _ _ _ => ContextStep

def initNode : Node :=
  { voted := ∅, counted := ∅ }

def InitNodes (nodes : List (Option Node)) : Prop :=
  ∀ id node, HonestNode nodes id node → node = initNode

abbrev seqHonest (nodes : List (Option T)) : Partition.T :=
  EnumeratedNetwork.honestNodes nodes

def Init (st : State Private) : Prop :=
  InitNodes st.nodes ∧
  st.extra.certs = {0} ∧
  (∀ e : Nat, st.extra.cast e = Dafny.Map.empty)

def InterruptWakeOk (node : Node) (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ _ ctx .interrupt =>
    (ctx.wake ()).isSome = true ∧
    (ctx.wake ()).get! ∉ node.voted
  | _ => False

noncomputable def nextVoted (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (priv : Private) (node : Node) (tr : Transition Private Nonce) : Set Nat :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  match tr.base with
  | .local_ dest ctx _ =>
    if InterruptWakeOk node tr then
      node.voted ∪ {(ctx.wake ()).get!}
    else
      match evt with
      | .message msg sigs =>
        if (codec.dec msg).isSome = true then
          let a := pcall.amplifies priv ctx.checkPayload dest msg sigs
          if a.isSome = true then node.voted ∪ {a.get!} else node.voted
        else
          node.voted
      | _ => node.voted
  | .global _ => node.voted

def nextCounted (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (priv : Private) (node : Node)
    (tr : Transition Private Nonce) : Set (Nat × Runtime.Message) :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  match tr.base with
  | .local_ dest ctx _ =>
    match evt with
    | .message msg sigs =>
      let c := pcall.counts priv dest msg sigs
      if c.isSome = true ∧ ctx.checkPayload c.get!.1 c.get!.2 () = true then
        node.counted ∪ {c.get!}
      else
        node.counted
    | _ => node.counted
  | .global _ => node.counted

noncomputable def nextNodeLocal (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) (node : Node) : Node :=
  { voted := nextVoted pcall crypto codec st.extra.priv node tr,
    counted := nextCounted pcall crypto st.extra.priv node tr }

noncomputable def nextNode (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) (id : NodeID)
    (node : Node) : Node :=
  match tr.base with
  | .local_ dest _ _ =>
    if id = dest then
      nextNodeLocal pcall crypto codec st tr node
    else
      node
  | .global _ => node

def certificateAt (pcall : PrivateCall Private) (priv : Private)
    (checkPayload : EpochMultiviewAPI.CheckPayloadAtQ) (id : NodeID)
    (evt : Event) : Option (Nat × ViewProof) :=
  match evt with
  | .message msg sigs => pcall.certificate priv checkPayload id msg sigs
  | _ => none

noncomputable def nextCerts (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private)
    (tr : Transition Private Nonce) : Set Nat :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  match tr.base with
  | .local_ dest ctx _ =>
    let c := certificateAt pcall st.extra.priv ctx.checkPayload dest evt
    if c.isSome = true then st.extra.certs ∪ {c.get!.1} else st.extra.certs
  | .global _ => st.extra.certs

noncomputable def nextCast (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) :
    Nat → Dafny.Map NodeID Runtime.Message :=
  match tr.base with
  | .local_ dest ctx _ =>
    ifHonest st.nodes dest (fun node =>
      let voted := nextVoted pcall crypto codec st.extra.priv node tr
      fun (e : Nat) =>
        if e ∈ voted ∧ e ∉ node.voted then
          (st.extra.cast e).insert dest (ctx.summary e)
        else st.extra.cast e) st.extra.cast
  | .global _ => st.extra.cast

def CheckMonotonic (pcall : PrivateCall Private) (priv priv' : Private) :
    Prop :=
  (∀ (cp : EpochMultiviewAPI.CheckPayloadAtQ) (e : Nat) (pf : ViewProof),
    pcall.Check priv cp e pf → pcall.Check priv' cp e pf) ∧
  (∀ (e : Nat) (pf : ViewProof), (pcall.records priv e pf).isSome = true →
      pcall.records priv' e pf = pcall.records priv e pf)

noncomputable def nextExtra (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) : ExtraState Private :=
  { st.extra with
    priv :=
        if CheckMonotonic pcall st.extra.priv
        tr.abs.priv then tr.abs.priv else st.extra.priv,
    certs := nextCerts pcall crypto st tr,
    cast := nextCast pcall crypto codec st tr }

noncomputable def nextBase (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) : ExtraState Private :=
  match tr.base with
  | .global _ => st.extra
  | .local_ dest _ _ =>
    ifHonest st.nodes dest (fun _ => nextExtra pcall crypto codec st tr)
        st.extra

def AllVoted (nodes : List (Option Node)) (epoch : Nat) : Prop :=
  ∀ id node, HonestNode nodes id node → epoch ∈ node.voted

def CertifyEnabled (st : State Private) (epoch : Nat) : Prop :=
  AllVoted st.nodes epoch ∧
  (epoch + 1) ∉ st.extra.certs ∧
  st.stable = true

def FairHelper (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (task : Task) (st : State Private) (tr : Transition Private Nonce) : Prop :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  CertifyEnabled st task.epoch →
  match tr.base with
  | .local_ dest ctx (.message _ _ _ _) =>
    (∃ node : Node, HonestNode st.nodes dest node) ∧
    (let c := certificateAt pcall st.extra.priv ctx.checkPayload dest evt
     c.isSome = true ∧
     c.get!.1 = task.epoch + 1)
  | _ => False

def Fair (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (task : Task) (st : State Private)
    (tr : Transition Private Nonce) : Prop :=
  FairHelper pcall crypto codec task st tr

def voters (recs : Records) : Finset NodeID :=
  Dafny.Set.ofFn recs.length (fun i => recs[i]!.1)

def RecordsAuthentic (st : State Private) (epoch : Nat) (recs : Records) :
    Prop :=
  ∀ i : Nat, i < recs.length ∧
    (∃ node : Node, HonestNode st.nodes recs[i]!.1 node) →
    recs[i]!.1 ∈ st.extra.cast epoch ∧
    (st.extra.cast epoch).get! recs[i]!.1 = recs[i]!.2

def CheckMonotonicInPayload (pcall : PrivateCall Private) (priv : Private) :
    Prop :=
  ∀ (cp cp' : EpochMultiviewAPI.CheckPayloadAtQ) (e : Nat)
    (pf : ViewProof), pcall.Check priv cp e pf ∧
      (∀ (e0 : Nat) pay, cp e0 pay () = true → cp' e0 pay () = true) →
    pcall.Check priv cp' e pf

def CheckEpochZero (pcall : PrivateCall Private) (priv : Private) : Prop :=
  ∀ cp : EpochMultiviewAPI.CheckPayloadAtQ, pcall.Check priv cp 0
    ByteArray.empty

def CheckSecure (pcall : PrivateCall Private) (st : State Private) : Prop :=
  ∀ (checkPayload : EpochMultiviewAPI.CheckPayloadAtQ) (e : Nat)
    (pf : ViewProof),
    pcall.Check st.extra.priv checkPayload e pf →
      if e = 0 then
        pf = ByteArray.empty
      else
        let recs := pcall.records st.extra.priv e pf
        recs.isSome = true ∧
        Quorum.supermajority st.nodes.length (voters recs.get!).card = true ∧
        (∀ i : Nat, i < recs.get!.length → recs.get![i]!.1 < st.nodes.length ∧
            checkPayload (e - 1) recs.get![i]!.2 () = true) ∧
        RecordsAuthentic st (e - 1) recs.get!

def decodeSummaries (recs : Records) : Option (List SummaryCodec.Summary) :=
  if h : recs.length = 0 then
    some []
  else
    let os := SummaryCodec.decode (recs[0]'(by omega)).2
    let rest := decodeSummaries (recs.drop 1)
    if os.isNone || rest.isNone then none else some ([os.get!] ++ rest.get!)
termination_by recs.length
decreasing_by simp; omega

noncomputable def mergeOf (pcall : PrivateCall Private) (priv : Private)
    (e : Nat) (pf : ViewProof) : Option SummaryCodec.Merged :=
  if e = 0 then
    if pf =
        ByteArray.empty then some
                 { m := Dafny.Map.empty, hi := 0, low := 0, lowcert :=
                    ByteArray.empty, limit := 0 }
    else none
  else
    let recs := pcall.records priv e pf
    if recs.isNone = true then
      none
    else
      let oss := decodeSummaries recs.get!
      if oss.isNone = true then none else some (SummaryCodec.merge oss.get!)

def CountedAccepted (node : Node)
    (checkPayload : EpochMultiviewAPI.CheckPayloadAtQ) (e : Nat) : Prop :=
  ∀ pay, (e, pay) ∈ node.counted → checkPayload e pay () = true

def NowCertificateOkAt (codec : Codec.Bytes Message)
    (pcall : PrivateCall Private) (st : State Private) (id : NodeID)
    (evt : Event) (node : Node)
    (checkPayload : EpochMultiviewAPI.CheckPayloadAtQ)
    (nowCertificate : Option (Nat × ViewProof)) : Prop :=
  nowCertificate = certificateAt pcall st.extra.priv checkPayload id evt ∧
  (nowCertificate.isSome = true →
    match evt with
    | .message msg _ =>
      (codec.dec msg).isSome = true ∧
      nowCertificate.get!.1 ≥ 1 ∧
      pcall.instance_ msg = some (nowCertificate.get!.1 - 1)
    | _ => False) ∧
  (nowCertificate.isSome = true ∧ nowCertificate.get!.1 ≥ 1 ∧
      CountedAccepted node checkPayload (nowCertificate.get!.1 - 1) →
    pcall.Check st.extra.priv checkPayload nowCertificate.get!.1
      nowCertificate.get!.2)

def HonestCastAt (st : State Private) (e : Nat) : Prop :=
  ∃ (h : NodeID) (node : Node), HonestNode st.nodes h node ∧
    h ∈ st.extra.cast e

def AmplifiesAuthentic (pcall : PrivateCall Private) (st : State Private)
    (id : NodeID) : Prop :=
  ∀ (cp : EpochMultiviewAPI.CheckPayloadAtQ) (msg : Runtime.Message)
    (sigs : List Signature),
    (pcall.amplifies st.extra.priv cp id msg sigs).isSome = true →
      HonestCastAt st (pcall.amplifies st.extra.priv cp id msg sigs).get!

noncomputable def maxVotedOf (node : Node) (bound : Nat) : Option Nat :=
  if bound ∈ node.voted then some bound
  else if h : bound = 0 then none
  else maxVotedOf node (bound - 1)
termination_by bound
decreasing_by omega

def QueryValid (pcall : PrivateCall Private) (codec : Codec.Bytes Message)
    (st : State Private) (id : NodeID) (evt : Event)
    (query : EpochMultiviewAPI.Query) : Prop :=
  ifHonest st.nodes id (fun node =>
    (∀ e : Nat, (query.voted e = true ↔ e ∈ node.voted)) ∧
    (∀ bound : Nat, query.maxVoted bound = maxVotedOf node bound) ∧
    (∀ (cp : EpochMultiviewAPI.CheckPayloadAtQ) (e : Nat) (pf : ViewProof),
      (query.checkEpoch cp e pf () = true ↔
          pcall.Check st.extra.priv cp e pf)) ∧
    (∀ (e : Nat) (pf : ViewProof),
      query.merge e pf = mergeOf pcall st.extra.priv e pf) ∧
    CheckMonotonicInPayload pcall st.extra.priv ∧
    CheckEpochZero pcall st.extra.priv ∧
    AmplifiesAuthentic pcall st id ∧
    (∀ cp : EpochMultiviewAPI.CheckPayloadAtQ, query.nowVote cp =
        (match evt with
         | .message msg sigs =>
           if (codec.dec msg).isSome = true then
             pcall.amplifies st.extra.priv cp id msg sigs
           else
             none
         | _ => none)) ∧
    CheckSecure pcall st ∧
    (∀ cp : EpochMultiviewAPI.CheckPayloadAtQ,
      NowCertificateOkAt codec pcall st id evt node cp
        (query.nowCertificate cp))) True

def CheckPayloadEquivalent (cp cp' : EpochMultiviewAPI.CheckPayloadAtQ) :
    Prop :=
  ∀ (e : Nat) pay, cp e pay () = cp' e pay ()

def QueryEquivalence (qy qy' : EpochMultiviewAPI.Query) : Prop :=
  (∀ cp cp' : EpochMultiviewAPI.CheckPayloadAtQ, CheckPayloadEquivalent cp cp' →
    qy.nowCertificate cp = qy'.nowCertificate cp') ∧
  (∀ (cp cp' : EpochMultiviewAPI.CheckPayloadAtQ) (e : Nat)
    (pf : ViewProof), CheckPayloadEquivalent cp cp' →
      qy.checkEpoch cp e pf () = qy'.checkEpoch cp' e pf ()) ∧
  (∀ (e : Nat) (pf : ViewProof), qy.merge e pf = qy'.merge e pf) ∧
  (∀ cp cp' : EpochMultiviewAPI.CheckPayloadAtQ, CheckPayloadEquivalent cp cp' →
    qy.nowVote cp = qy'.nowVote cp') ∧
  (∀ e : Nat, qy.voted e = qy'.voted e) ∧
  (∀ bound : Nat, qy.maxVoted bound = qy'.maxVoted bound)

noncomputable def spec :
    Vertex (Codec.Bytes Message → PrivateCall Private) Private Message Nonce :=
  ProofBuilder.Vertex.build
    { Eqvqy := QueryEquivalence,
      Init := fun _ _ => Init,
      Qyp := fun _ codec pcall0 => QueryValid (pcall0 codec) codec,
      extra' := fun crypto codec pcall0 => nextBase (pcall0 codec) crypto codec,
      node' := fun crypto codec pcall0 => nextNode (pcall0 codec) crypto codec,
      Fair := fun crypto codec pcall0 => Fair (pcall0 codec) crypto codec }

noncomputable def proofSpec : ProofBuilder.Spec
      (sig (Codec.Bytes Message → PrivateCall Private) Private Message) Nonce :=
  ProofBuilder.Spec.build { vx := spec }

end AbstractEpochs
