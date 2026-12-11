import Mathlib.Data.Finset.Prod
import Lib4.Frontend.FrontendNetwork
import Lib4.Frontend.Spec
import Framework.Netaux.NodeDirectory

noncomputable section

open Runtime (NodeID Time Signature)
open NodeRuntime (Verifier)
open ProtocolDefinitions (SeqNum ViewProof)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace FrontendRemoveNetwork

abbrev Key := FrontendAPI.Key

def interpretParams (nodes : List (Option FrontendImplementation.Node)) :
    AbstractFrontend.Parameters :=
  let honest := EnumeratedNetwork.honestNodes nodes
  let id := SeqUtil.find honest
  if id < nodes.length ∧ nodes[id]!.isSome = true then
    let node := nodes[id]!.get!
    { duration := node.params.duration, allotment := node.params.allotment,
      replicas := node.params.replicas }
  else
    { duration := 0, allotment := 0, replicas := [] }

structure Private where
  nodes : List (Option FrontendImplementation.Node)
  signed : Finset EnumeratedNetwork.Envelope

noncomputable def verifier {Nonce : Type} (crypto : Cryptosystem Nonce)
    (priv : Private) : Verifier :=
  EnumeratedNetwork.nodeVerify crypto (EnumeratedNetwork.honestNodes priv.nodes)
    priv.signed

noncomputable def validateRequest {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes FrontendAPI.Message) (priv : Private)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature) :
    Option (Key × ProtocolDefinitions.Value × ViewProof) :=
  match sigs with
  | [sig] =>
    match codec.dec msg with
    | some (.request src raw) =>
      match codec.dec raw with
      | some (.rawRequest cnt pay) =>
        if src ≥ priv.nodes.length then
          none
        else if verifier crypto priv src raw sig () = true then
          let val :=
              ClientValueCodec.encode { src := src, cnt := cnt, pay := pay }
          some ((src, cnt), val, RuntimeLibrary.packPair msg sig)
        else
          none
      | _ => none
    | _ => none
  | _ => none

noncomputable def unseal_ {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes FrontendAPI.Message) (priv : Private)
    (vproof : ViewProof) : Option ProtocolDefinitions.Value :=
  if ClientValueCodec.isBatch vproof then none else
  let res := RuntimeLibrary.unpackPair vproof
  match res with
  | none => none
  | some (m, sig) =>
    let om := codec.dec m
    match om with
    | some (.request src raw) =>
      let oraw := codec.dec raw
      match oraw with
      | some (.rawRequest cnt pay) =>
        if src ≥ priv.nodes.length then
          none
        else if verifier crypto priv src raw sig () = true then
          some (ClientValueCodec.encode { src := src, cnt := cnt, pay := pay })
        else
          none
      | _ => none
    | _ => none

noncomputable def validateReply {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes FrontendAPI.Message) (priv : Private)
    (msg : Runtime.Message) (sigs : List Signature) :
    Option FrontendAPI.ReplyReading :=
  FrontendImplementation.readReply codec priv.nodes.length (verifier crypto priv)
    msg sigs

noncomputable def privateCall {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes FrontendAPI.Message) :
    AbstractFrontend.PrivateCall Private :=
  { request := validateRequest crypto codec,
    unseal_ := unseal_ crypto codec,
    reply := validateReply crypto codec }

def HonestAt (nodes : List (Option FrontendImplementation.Node))
    (id : NodeID) : Prop :=
  id < nodes.length ∧ nodes[id]!.isSome = true

noncomputable def clocksOf (st : FrontendNetwork.State) :
    Dafny.Map NodeID Time :=
  st.sched.donet.filter (fun id => decide (HonestAt st.nodes id))

def reqKeyOf (codec : Codec.Bytes FrontendAPI.Message)
    (msg : Runtime.Message) : Option Key :=
  let om := codec.dec msg
  match om with
  | some (.request src raw) =>
    let oraw := codec.dec raw
    match oraw with
    | some (.rawRequest cnt _) => some (src, cnt)
    | _ => none
  | _ => none

noncomputable def reachCreated
    (codec : Codec.Bytes FrontendAPI.Message)
    (pendingm : Finset EnumeratedNetwork.MessageEvent) (k : Key) (d : NodeID) :
      Finset Nat :=
  (pendingm.filter (fun e =>
    e.dest = d ∧ e.src = k.1 ∧
        reqKeyOf codec e.msg = some k)).image (fun e => e.created)

noncomputable def deadlineOf (created : Finset Nat) (delay : Time) : Time :=
  Set_.min_ created + delay

noncomputable def reachOf
    (codec : Codec.Bytes FrontendAPI.Message)
    (st : FrontendNetwork.State) : Key × NodeID → Option Time :=
  Dafny.IMap.ofPred (fun kd : Key × NodeID =>
      HonestAt st.nodes kd.2 ∧
          (reachCreated codec st.sched.pendingm kd.1 kd.2).card > 0)
    (fun kd => deadlineOf (reachCreated codec st.sched.pendingm kd.1 kd.2)
        st.sched.delay)

def repKeyOf (codec : Codec.Bytes FrontendAPI.Message)
    (msg : Runtime.Message) : Option (NodeID × NodeID × FrontendAPI.Counter) :=
  match codec.dec msg with
  | some (.reply h raw) =>
    match codec.dec raw with
    | some (.rawReply i c _ _) => some (h, i, c)
    | _ => none
  | _ => none

noncomputable def replyCreated
    (codec : Codec.Bytes FrontendAPI.Message)
    (pendingm : Finset EnumeratedNetwork.MessageEvent)
    (k : NodeID × NodeID × FrontendAPI.Counter) : Finset Nat :=
  (pendingm.filter (fun e =>
    e.dest = k.2.1 ∧ e.src = k.1 ∧ repKeyOf codec e.msg = some k)).image
    (fun e => e.created)

noncomputable def replyReachOf
    (codec : Codec.Bytes FrontendAPI.Message)
    (st : FrontendNetwork.State) :
    NodeID × NodeID × FrontendAPI.Counter → Option Time :=
  Dafny.IMap.ofPred (fun k : NodeID × NodeID × FrontendAPI.Counter =>
      HonestAt st.nodes k.2.1 ∧
          (replyCreated codec st.sched.pendingm k).card > 0)
    (fun k => deadlineOf (replyCreated codec st.sched.pendingm k)
        st.sched.delay)

def repliedOf (codec : Codec.Bytes FrontendAPI.Message)
    (st : FrontendNetwork.State) :
    Set (NodeID × NodeID × FrontendAPI.Counter × Runtime.Message) :=
  {x | HonestAt st.nodes x.1 ∧ ∃ ep,
    EnumeratedNetwork.Envelope.mk x.1
      (codec.enc (.rawReply x.2.1 x.2.2.1 ep x.2.2.2)) ∈ st.sched.signed}

noncomputable def interpretExtra
    (codec : Codec.Bytes FrontendAPI.Message)
    (params : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) : AbstractFrontend.ExtraState Private :=
  { params := interpretParams st.nodes,
    priv := Private.mk st.nodes st.sched.signed,
    clocks := clocksOf st,
    reach := reachOf codec st,
    replied := repliedOf codec st,
    replyreach := replyReachOf codec st }

def issuedAt (issued : Dafny.Map FrontendAPI.Counter Runtime.Message)
    (cnt : FrontendAPI.Counter) : Runtime.Message :=
  if cnt ∈ issued then issued.get! cnt else ByteArray.empty

def interpretIssuedOf
    (issued : Dafny.Map FrontendAPI.Counter Runtime.Message)
    (n : FrontendAPI.Counter) : List Runtime.Message :=
  Dafny.Seq.gen n (fun i : Fin n => issuedAt issued i.val)

def interpretIssued (node : FrontendImplementation.Node) :
    List Runtime.Message :=
  interpretIssuedOf node.issued node.nextCounter

def interpretNodeHelper (node : FrontendImplementation.Node) :
    AbstractFrontend.Node :=
  { issued := interpretIssued node,
    submitted := node.submitted,
    time := node.time,
    sent := node.sent,
    low := node.low,
    notified := node.notified,
    replies := node.replies,
    kept := node.kept }

def interpretNode (codec : Codec.Bytes FrontendAPI.Message)
    (params : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (id : NodeID)
    (node : FrontendImplementation.Node) : AbstractFrontend.Node :=
  interpretNodeHelper node

noncomputable def nextSt {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes FrontendAPI.Message)
    (st : FrontendNetwork.State)
    (tr : FrontendNetwork.Transition Nonce) : FrontendNetwork.State :=
  EnumeratedNetwork.nextState crypto addr ((FrontendImplementation.program
      (Env := Buffer) (LazySig := LazySignature)).handle codec) st tr

def primaryOf {Nonce : Type} (st : FrontendNetwork.State)
    (tr : FrontendNetwork.Transition Nonce) : NodeID :=
  match tr with
  | .local_ dest _ _ => FrontendImplementation.primary st.nodes[dest]!.get!
  | .global _ => 0

noncomputable def interpretTransition {Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (tr : FrontendNetwork.Transition Nonce) :
    AbstractFrontend.ExtraTransition Private :=
  let st' := nextSt crypto addr codec st tr
  { priv := Private.mk st'.nodes st'.sched.signed,
    reach := reachOf codec st',
    replyreach := replyReachOf codec st',
    primary := primaryOf st tr }

def reqRawP (codec : Codec.Bytes FrontendAPI.Message)
    (cnt : FrontendAPI.Counter) (pay : Runtime.Message) : Runtime.Message :=
  codec.enc (.rawRequest (cnt := cnt) (pay := pay))

def reqMsgP (codec : Codec.Bytes FrontendAPI.Message)
    (src : NodeID)
    (cnt : FrontendAPI.Counter) (pay : Runtime.Message) : Runtime.Message :=
  codec.enc (.request (src := src) (raw := reqRawP codec cnt pay))

def reqRaw (codec : Codec.Bytes FrontendAPI.Message)
    (issued : Dafny.Map FrontendAPI.Counter Runtime.Message)
    (cnt : FrontendAPI.Counter) : Runtime.Message :=
  reqRawP codec cnt (issuedAt issued cnt)

def reqMsg (codec : Codec.Bytes FrontendAPI.Message)
    (issued : Dafny.Map FrontendAPI.Counter Runtime.Message)
    (src : NodeID) (cnt : FrontendAPI.Counter) : Runtime.Message :=
  reqMsgP codec src cnt (issuedAt issued cnt)

def reqEvent (codec : Codec.Bytes FrontendAPI.Message)
    (pay : Runtime.Message) (src : NodeID)
    (cnt : FrontendAPI.Counter) (dest : NodeID) (created : Nat) :
    EnumeratedNetwork.MessageEvent :=
  { created := created, dest := dest, src := src, msg :=
      reqMsgP codec src cnt pay,
    sigs := [reqRawP codec cnt pay] }

noncomputable def reqCreated
    (codec : Codec.Bytes FrontendAPI.Message)
    (pay : Runtime.Message) (src : NodeID)
    (cnt : FrontendAPI.Counter) (dest : NodeID)
    (pendingm : Finset EnumeratedNetwork.MessageEvent) : Finset Nat :=
  (pendingm.filter
    (fun e => e = reqEvent codec pay src cnt dest e.created)).image
    (fun e => e.created)

structure Tx where
  dest : NodeID
  msg : Runtime.Message
  sigs : List LazySignature
  deriving DecidableEq, Repr, Inhabited

abbrev TxBuf := Finset Tx

def lift (d : Runtime.Directory.Indexed) (S : TxBuf) : EnumeratedNetwork.Buffer :=
  (S.filter (fun t => t.dest < d.size)).image
    (fun t => ({ dest := d.address! t.dest, msg := t.msg, sigs := t.sigs } :
      EnumeratedNetwork.Transmission))

def ownTx (codec : Codec.Bytes FrontendAPI.Message)
    (issued : Dafny.Map FrontendAPI.Counter Runtime.Message)
    (id : NodeID) (cnt : FrontendAPI.Counter) (d : NodeID) :
      Tx :=
  { dest := d, msg := reqMsg codec issued id cnt, sigs :=
      [reqRaw codec issued cnt] }

def ownTxs (codec : Codec.Bytes FrontendAPI.Message)
    (issued : Dafny.Map FrontendAPI.Counter Runtime.Message) (id : NodeID)
    (reps : List NodeID) (lo : Nat) (hi : Nat) : TxBuf :=
  (((Finset.range hi).filter (fun c => lo ≤ c ∧ c ∈ issued)) ×ˢ
    reps.toFinset).image (fun cd => ownTx codec issued id cd.1 cd.2)

def ownTxsAt (codec : Codec.Bytes FrontendAPI.Message)
    (issued : Dafny.Map FrontendAPI.Counter Runtime.Message) (id : NodeID)
    (reps : List NodeID) (c : Nat) : TxBuf :=
  if c ∈ issued then reps.toFinset.image
                      (fun d => ownTx codec issued id c d) else ∅

def ownTxsTo (codec : Codec.Bytes FrontendAPI.Message)
    (issued : Dafny.Map FrontendAPI.Counter Runtime.Message) (id : NodeID)
    (lo : Nat) (hi : Nat) (d : NodeID) : TxBuf :=
  ((Finset.range hi).filter (fun c => lo ≤ c ∧ c ∈ issued)).image
    (fun c => ownTx codec issued id c d)

def ownTxAtTo (codec : Codec.Bytes FrontendAPI.Message)
    (issued : Dafny.Map FrontendAPI.Counter Runtime.Message) (id : NodeID)
    (c : Nat) (d : NodeID) : TxBuf :=
  if c ∈ issued then {ownTx codec issued id c d} else ∅

def Active (st : FrontendNetwork.State) (src : NodeID)
    (cnt : FrontendAPI.Counter) (dest : NodeID) : Prop :=
  st.sched.stable = true ∧
  src < st.nodes.length ∧
  st.nodes[src]!.isSome = true ∧
  dest < st.nodes.length ∧
  st.nodes[dest]!.isSome = true ∧
  cnt < st.nodes[src]!.get!.submitted ∧
  dest ∈ st.nodes[src]!.get!.params.replicas

def budget (node : FrontendImplementation.Node)
    (cnt : FrontendAPI.Counter) : Nat :=
  let cap := cnt + node.params.allotment
  if node.submitted < cap then cap - node.submitted else 0

def stepTime (st : FrontendNetwork.State) (dest : Nat) : Time :=
  if dest ∈ st.sched.donet then st.sched.donet.get! dest else 0

def timerMeasure (st : FrontendNetwork.State) (src : NodeID)
    (snode : FrontendImplementation.Node) (base : Nat) : (Nat × Nat) ×
      EnumeratedNetwork.Task :=
  let send := snode.params.duration + snode.sent
  if st.sched.time < send + 1 then
    ((base + 2, send + 1 - st.sched.time), .tickF)
  else if src ∈ st.sched.donet ∧ st.sched.donet.get! src ≥ st.sched.time then
    ((base + 1, 2), .tickF)
  else
    let bit := if src ∈ st.sched.donet then 0 else 1
    let d := stepTime st src
    let left := if d < bit + send then bit + send - d else 0
    ((base + 1, left + 1), .timeoutF src)

noncomputable def requestMeasure
    (codec : Codec.Bytes FrontendAPI.Message)
    (st : FrontendNetwork.State) (src : NodeID)
    (cnt : FrontendAPI.Counter)
    (dest : NodeID) : (Nat × Nat) × EnumeratedNetwork.Task :=
  if ¬ (Active st src cnt dest ∧ st.nodes[src]!.get!.notified ≤ cnt) then
    ((0, 0), .stabilizeF)
  else
    let snode := st.nodes[src]!.get!
    let b := budget snode cnt
    let pay := issuedAt snode.issued cnt
    let created := reqCreated codec pay src cnt dest st.sched.pendingm
    if created.card > 0 then
      ((3 * b + 1, 0),
          .messageF (reqEvent codec pay src cnt dest (Set_.min_ created)))
    else
      timerMeasure st src snode (3 * b + 1)

def ReplyActive (codec : Codec.Bytes FrontendAPI.Message)
    (st : FrontendNetwork.State) (k : NodeID × NodeID × FrontendAPI.Counter) :
    Prop :=
  st.sched.stable = true ∧
  HonestAt st.nodes k.2.1 ∧
  (replyCreated codec st.sched.pendingm k).card > 0

def replyAt (codec : Codec.Bytes FrontendAPI.Message)
    (pendingm : Finset EnumeratedNetwork.MessageEvent)
    (k : NodeID × NodeID × FrontendAPI.Counter) (created : Nat) :
    Finset EnumeratedNetwork.MessageEvent :=
  pendingm.filter (fun e => e.dest = k.2.1 ∧ e.src = k.1 ∧
    repKeyOf codec e.msg = some k ∧ e.created = created)

noncomputable def replyMeasure
    (codec : Codec.Bytes FrontendAPI.Message)
    (st : FrontendNetwork.State) (k : NodeID × NodeID × FrontendAPI.Counter) :
    (Nat × Nat) × EnumeratedNetwork.Task :=
  if ¬ ReplyActive codec st k then
    ((0, 0), .stabilizeF)
  else
    let first := Set_.min_ (replyCreated codec st.sched.pendingm k)
    if first < st.sched.time then
      let e := Set_.pick (replyAt codec st.sched.pendingm k first)
      ((0, 0), if e.isSome = true then .messageF e.get! else .tickF)
    else
      ((0, 1), .tickF)

noncomputable def measure_ {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes FrontendAPI.Message)
    (params : List (Option FrontendAPI.Parameters))
    (task : AbstractFrontend.Task) (st : FrontendNetwork.State) :
    (Nat × Nat) × FrontendNetwork.Task :=
  match task with
  | .requestF src cnt dest => requestMeasure codec st src cnt dest
  | .replyF replier issuer cnt => replyMeasure codec st (replier, issuer, cnt)

def NodeInvar (st : FrontendNetwork.State)
    (node : FrontendImplementation.Node) (id : Nat) : Prop :=
  let params := interpretParams st.nodes
  node.params.size = st.nodes.length ∧
  node.params.id = id ∧
  node.params.duration = params.duration ∧
  node.params.allotment = params.allotment ∧
  (∀ c : Nat, c ∈ node.issued ↔ c < node.nextCounter) ∧
  node.submitted ≤ node.nextCounter ∧
  node.low ≤ node.submitted ∧
  node.time ≤ stepTime st id ∧
  (node.submitted > 0 → node.time = stepTime st id) ∧
  node.params.replicas = params.replicas

def NodesInvar (st : FrontendNetwork.State) : Prop :=
  ∀ id : Nat, id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
    NodeInvar st st.nodes[id]!.get! id

def NetInvar (st : FrontendNetwork.State) : Prop :=
  (∀ id, id ∈ st.sched.donet → st.sched.donet.get! id ≤ st.sched.time) ∧
  (∀ e, e ∈ st.sched.pendingm → e.created ≤ st.sched.time) ∧
  (∀ e (i : Nat), e ∈ st.sched.pendingm ∧ i < e.sigs.length →
    EnumeratedNetwork.Envelope.mk e.src e.sigs[i]! ∈ st.sched.signed)

def SignedInvar (codec : Codec.Bytes FrontendAPI.Message)
    (st : FrontendNetwork.State) : Prop :=
  ∀ env, env ∈ st.sched.signed ∧ env.src < st.nodes.length ∧
      st.nodes[env.src]!.isSome = true →
    (∃ c, c ∈ st.nodes[env.src]!.get!.issued ∧
      c < st.nodes[env.src]!.get!.submitted ∧
      env.msg = reqRaw codec st.nodes[env.src]!.get!.issued c) ∨
    ∃ i c ep r, env.msg = codec.enc (.rawReply i c ep r)

def ReplyInvar (codec : Codec.Bytes FrontendAPI.Message)
    (st : FrontendNetwork.State) : Prop :=
  (∀ id, HonestAt st.nodes id → ∀ c h r,
    ((st.nodes[id]!.get!.replies.getD c Dafny.Map.empty).get? h = some r) →
    HonestAt st.nodes h → ∃ ep,
    EnumeratedNetwork.Envelope.mk h (codec.enc (.rawReply id c ep r)) ∈
      st.sched.signed) ∧
  (∀ id, HonestAt st.nodes id → ∀ i c r,
    ((st.nodes[id]!.get!.kept.getD i Dafny.Map.empty).get? c = some r) →
    i < st.nodes.length → ∃ ep,
    EnumeratedNetwork.Envelope.mk id (codec.enc (.rawReply i c ep r)) ∈
      st.sched.signed) ∧
  (∀ e, e ∈ st.sched.pendingm → ∀ k, repKeyOf codec e.msg = some k →
    k.1 = e.src ∧ ∃ ep r,
      e.msg = codec.enc (.reply k.1 (codec.enc (.rawReply k.2.1 k.2.2 ep r))) ∧
      e.sigs = [codec.enc (.rawReply k.2.1 k.2.2 ep r)])

def PendInvar (codec : Codec.Bytes FrontendAPI.Message)
    (st : FrontendNetwork.State) : Prop :=
  (∀ e, e ∈ st.sched.pendingm ∧ e.dest < st.nodes.length →
    st.sched.time ≤ e.created + st.sched.delay + 1) ∧
  (∀ e, e ∈ st.sched.pendingm → HonestAt st.nodes e.src) ∧
  (∀ e, e ∈ st.sched.pendingm ∧ (reqKeyOf codec e.msg).isSome = true →
    (reqKeyOf codec e.msg).get!.1 = e.src ∧
    match codec.dec e.msg with
    | some (.request _ raw) => e.sigs = [raw]
    | _ => False)

abbrev NodesAtDir {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (st : FrontendNetwork.State) : Prop :=
  EnumeratedNetwork.NodesAtDirectory
    (fun n : FrontendImplementation.Node => n.params.dir) crypto addr st

def Invar {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (codec : Codec.Bytes FrontendAPI.Message)
    (params : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) : Prop :=
  NodesInvar st ∧
  NetInvar st ∧
  SignedInvar codec st ∧
  NodesAtDir crypto addr st ∧
  (Codec.Invertible codec → PendInvar codec st) ∧
  (Codec.Invertible codec → ReplyInvar codec st)

abbrev Route (Nonce : Type) := ProofBuilder.Route
  FrontendAPI.Parameters FrontendImplementation.Node
  (AbstractFrontend.ExtraState Private)
    (AbstractFrontend.ExtraTransition Private)
  AbstractFrontend.Node FrontendAPI.Message
    FrontendAPI.Context Nonce
  AbstractFrontend.Task (Nat × Nat)

noncomputable def refinement {Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members) : Route Nonce :=
  { pfx0 := (0, 0),
    Less := Orders.NatNat,
    refst := interpretExtra,
    refn := interpretNode,
    reftr := fun _ => interpretTransition crypto addr,
    measure := measure_,
    Invar := Invar crypto addr }

end FrontendRemoveNetwork
