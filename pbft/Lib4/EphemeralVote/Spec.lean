import Lib4.Pbft3.ParamsQuorum
import Lib4.Pbft3.EphemeralBroadcastAPI
import Framework.Pbftaux.Spec.SpecLibrary
import Framework.Link.Spec

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractEphemeralVote

variable {Private T CNode Message Nonce Prefix : Type}

abbrev Parameters := EphemeralVoteAPI.PublicParameters

structure Node where
  vproof : Option (ViewProof × ViewValue × Option ValueCertificate)
  send : Option ViewValue
  recv : Option (ValueCertificate × ViewValue)
  retired : Bool
  deriving DecidableEq, Repr, Inhabited

structure ExtraState (Private : Type) where
  params : Parameters
  priv : Private
  pstable : Bool
  deadline : Option Time

abbrev State (Private : Type) :=
    ProofBuilder.AbstractState (ExtraState Private) Node

def TickOkHelper (deadline : Option Time) (time : Time) : Prop :=
  deadline.isSome = true → time ≤ deadline.get!

def TickOk (st : State Private) : Prop :=
  TickOkHelper st.extra.deadline st.time

def InitNodes (nodes : List (Option Node)) : Prop :=
  ∀ (id : Nat) (node : Node), HonestNode nodes id node →
    node.recv.isNone = true ∧
    node.send.isNone = true ∧
    node.vproof.isNone = true ∧
    node.retired = false

def ExistsHonest (nodes : List (Option Node)) : Prop :=
  ∃ (id : Nat) (node : Node), HonestNode nodes id node

abbrev seqHonest (nodes : List (Option T)) : Partition.T :=
  EnumeratedNetwork.honestNodes nodes

def Init (st : State Private) : Prop :=
  InitNodes st.nodes ∧
  st.extra.pstable = true ∧
  st.extra.deadline.isNone = true

structure ExtraTransition (Private : Type) where
  priv : Private
  deadline : Option Time
  pstable : Bool

abbrev Transition (Private Nonce : Type) :=
  AbstractNetwork.Transition EphemeralVoteAPI.Context Nonce
    (ExtraTransition Private)

structure Vote where
  src : NodeID
  val : ViewValue
  raw : Runtime.Message
  proof : Option ViewProof
  deriving DecidableEq, Repr, Inhabited

structure PrivateCall (Private : Type) where
  Accept : EphemeralVoteAPI.CheckViewProofQ → Private → NodeID →
    Runtime.Message → List Signature → Prop

  decode : Runtime.Message → List Signature → Option Vote

  newCertificate : Private → NodeID → NodeID → Runtime.Message →
    List Signature → List (NodeID × Signature)

  certx : Private → ValueCertificate → Option ViewValue

def ValidContextAt (node : Node) (ctx : EphemeralVoteAPI.Context) : Prop :=
  node.vproof.isSome = true → (ctx.unseal_ node.vproof.get!.1 ()).isSome = true

def ValidContext (nodes : List (Option Node)) (ctx : EphemeralVoteAPI.Context) :
    Prop :=
  ∀ (id : NodeID) (node : Node), HonestNode nodes id node →
    ValidContextAt node ctx

def InterruptWakeOk
    (node : Node) (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ _ ctx l =>
    (match l with | .interrupt => True | _ => False) ∧
    node.vproof.isNone = true ∧
    (match ctx.interrupt () with | .wake .. => True | _ => False)
  | .global _ => False

def InterruptSendOk
    (node : Node) (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ _ ctx l =>
    (match l with | .interrupt => True | _ => False) ∧
    node.send.isNone = true ∧
    (match ctx.interrupt () with | .send .. => True | _ => False)
  | .global _ => False

def nodesSends (nodes : List (Option Node)) : List (Option ViewValue) :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    if nodes[i].isSome then nodes[i].get!.send else none)

noncomputable def computeSend (nodes : List (Option Node)) : Option ViewValue :=
  let honest := Partition.count (seqHonest nodes)
  let id :=
    SeqUtil.find (SpecLibrary.honestMajorities honest (nodesSends nodes))
  ifHonest nodes id (·.send) none

def AcceptVoteHelper (codec : Codec.Bytes Message)
    (pfcheck : EphemeralVoteAPI.CheckViewProofQ) (vv : PrivateCall Private)
    (priv : Private)
    (size : NodeID)
    (node : Node)
    (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature)
    : Prop :=
  (codec.dec msg).isSome = true ∧
  vv.Accept pfcheck priv id msg sigs ∧
  (vv.decode msg sigs).isSome = true ∧
  (let vote := (vv.decode msg sigs).get!;
    vote.src < size ∧
    (node.vproof.isNone = true → vote.proof.isSome = true ∧
      pfcheck vote.proof.get! () = true))

def MessageVoteDormantOk (vv : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (ex : ExtraState Private)
    (size : NodeID)
    (node : Node)
    (tr : Transition Private Nonce) : Prop :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  match tr.base with
  | .local_ dest ctx _ =>
    match evt with
    | .message msg sigs =>
      AcceptVoteHelper codec (EphemeralBroadcastAPI.checkViewProof ctx.unseal_)
        vv ex.priv size node dest msg sigs
    | _ => False
  | .global _ => False

def AcceptCertificateHelper (codec : Codec.Bytes Message)
    (pfcheck : EphemeralVoteAPI.CheckViewProofQ) (vv : PrivateCall Private)
    (priv : Private)
    (send : Option ViewValue)
    (size : NodeID)
    (node : Node)
    (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature)
    : Prop :=
  send.isSome = true ∧
  AcceptVoteHelper codec pfcheck vv priv size node id msg sigs ∧
  node.vproof.isSome = true ∧
  node.recv.isNone = true ∧
  (let vote := (vv.decode msg sigs).get!;
    (vv.newCertificate priv id vote.src vote.raw sigs).length > 0 ∧
    vote.val = send.get!)

def MessageVoteReceiveOk (vv : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (send : Option ViewValue)
    (ex : ExtraState Private)
    (size : NodeID)
    (node : Node)
    (tr : Transition Private Nonce) : Prop :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  match tr.base with
  | .local_ dest ctx _ =>
    match evt with
    | .message msg sigs =>
      AcceptCertificateHelper codec
        (EphemeralBroadcastAPI.checkViewProof ctx.unseal_) vv ex.priv
        send size node dest msg sigs
    | _ => False
  | .global _ => False

def AcceptVote (codec : Codec.Bytes Message)
    (pfcheck : EphemeralVoteAPI.CheckViewProofQ) (vv : PrivateCall Private)
    (st : State Private) (id : NodeID) (evt : Event) : Prop :=
  match evt with
  | .message msg sigs =>
    ∃ node, HonestNode st.nodes id node ∧
      AcceptVoteHelper codec pfcheck vv st.extra.priv st.nodes.length
        node id msg sigs
  | _ => False

def AllDelivered (nodes : List (Option Node)) : Prop :=
  ∀ (id : Nat) (node : Node), HonestNode nodes id node → node.recv.isSome = true

def ValidAcquireDeadline (time : Time) (delay : Time)
    (tr : ExtraTransition Private) : Prop :=
  tr.deadline.isSome = true ∧
  time ≤ tr.deadline.get! ∧
  tr.deadline.get! ≤ time + delay + delay + 2

noncomputable def nextDeadline (pstable' : Bool) (time : Time)
    (delay : Time) (deadline : Option Time)
    (send : Option ViewValue) (newsend : Bool)
    (delivered' : Bool) (tr : ExtraTransition Private) : Option Time :=
  if delivered' then
    none
  else if send.isSome && deadline.isSome && pstable' then
    let deadline' :=
      if tr.deadline.isSome = true ∧ time ≤ tr.deadline.get! ∧
        tr.deadline.get! ≤ deadline.get! then
        tr.deadline.get!
      else deadline.get!
    some deadline'
  else if pstable' &&
        newsend then
    let time' :=
        if ValidAcquireDeadline time delay tr then tr.deadline.get! else time
    some time'
  else if tr.deadline.isSome then
    let time0 :=
        if ValidAcquireDeadline time delay tr then tr.deadline.get! else time
    let time' := if deadline.isSome = true ∧
        deadline.get! < time0 then deadline else some time0
    time'
  else
    tr.deadline

def UnanimousSend (nodes : List (Option Node))
    (val : Option ViewValue) : Prop :=
  ∀ (id : Nat) (node : Node), HonestNode nodes id node → node.send = val

def ValidSendContext (hash : Runtime.Hasher) (ctx : EphemeralVoteAPI.Context) :
    Prop :=
  match ctx.interrupt () with
  | .send _ proof => (ctx.unseal_ proof ()).isSome = true ∧
      EphemeralVoteAPI.DigestHintOk hash ctx.dhint
  | _ => True

def Retiring (time : Time) (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ _ ctx l =>
    ctx.retire () = true ∧ (match l with | .timeout t => t ≤ time | _ => True)
  | .global _ => False

def RetireOk (node : Node) (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ _ ctx _ => node.retired = true → ctx.retire () = true
  | .global _ => True

def ContextStepOk (hash : Runtime.Hasher) (node : Node)
    (tr : Transition Private Nonce) : Prop :=
  (match tr.base with
    | .local_ _ ctx l =>
      (match l with | .interrupt => True | _ => False) ∧
        ¬ ctx.retire () = true → ValidSendContext hash ctx
    | .global _ => True) ∧
  RetireOk node tr

def ContextStep (hash : Runtime.Hasher) (st : State Private)
    (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx _ =>
    ∀ node : Node, HonestNode st.nodes dest node → ContextStepOk hash node tr ∧
      ValidContext st.nodes ctx
  | .global _ => True

def CheckCertificateMonotonicAt (certx : Private → ValueCertificate →
        Option ViewValue) (priv priv' : Private) (cert : ValueCertificate) :
      Prop :=
  (certx priv cert).isSome = true → certx priv cert = certx priv' cert

def CheckCertificateMonotonic (certx : Private → ValueCertificate →
        Option ViewValue) (priv priv' : Private) : Prop :=
  ∀ cert, CheckCertificateMonotonicAt certx priv priv' cert

noncomputable def nextExtra (certx : Private → ValueCertificate →
        Option ViewValue) (stable : Bool) (time : Time) (delay : Time)
    (ex : ExtraState Private) (perturb : Bool)
    (send : Option ViewValue) (send' : Option ViewValue) (delivered' : Bool)
    (retiring : Bool) (tr : ExtraTransition Private) : ExtraState Private :=
  let newsend := send.isNone && send'.isSome

  let pstable' :=
    if !retiring then ((ex.pstable && stable) ||
                                (ex.pstable && !perturb) || tr.pstable)
    else tr.pstable
  let deadline0 :=
      nextDeadline pstable' time delay ex.deadline send newsend delivered' tr
  let deadline' :=
    if retiring then (if tr.deadline = ex.deadline then tr.deadline else none)
    else if send'.isNone then none
    else deadline0

  let priv :=
      if CheckCertificateMonotonic certx ex.priv
      tr.priv then tr.priv else ex.priv

  { ex with
    priv := priv,
    deadline := deadline',
    pstable := pstable' }

noncomputable def nextNodeActive (vv : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (send : Option ViewValue) (ex : ExtraState Private)
    (size : NodeID) (time : Time)
    (tr : Transition Private Nonce) (node : Node) : Node :=
  if Retiring time tr then
    { node with vproof := none, recv := none, retired := node.retired ||
                 node.send.isSome }
  else if InterruptWakeOk node tr then
    match tr.base with
    | .local_ _ ctx _ =>
      let ctrl := ctx.interrupt ()
      match ctrl with
      | .wake proof val ocert =>
        { node with vproof := some (proof, val, ocert) }
      | _ => node
    | .global _ => node
  else if InterruptSendOk node tr then
    match tr.base with
    | .local_ _ ctx _ =>
      let ctrl := ctx.interrupt ()
      match ctrl with
      | .send val proof =>
        let ores := ctx.unseal_ proof ()
        let vproof :=
          if node.vproof.isSome then node.vproof
          else if ores.isSome then some (proof, ores.get!.1, ores.get!.2)
          else node.vproof
        { node with
          vproof := vproof,
          send := some val }
      | _ => node
    | .global _ => node
  else if MessageVoteDormantOk vv crypto codec ex size node tr then
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    match tr.base, evt with
    | .local_ dest ctx (.message _ _ lmsg _), .message _ sigs =>
      let vote := (vv.decode lmsg sigs).get!
      let ores :=
          if vote.proof.isSome then ctx.unseal_ vote.proof.get! () else none
      let vproof :=
        if node.vproof.isSome then node.vproof
        else if vote.proof.isSome && ores.isSome then
          some (vote.proof.get!, ores.get!.1, ores.get!.2)
        else node.vproof
      let cert : ValueCertificate :=
        { view := ex.params.view, votedata := vote.raw,
          voters := vv.newCertificate ex.priv dest vote.src vote.raw sigs }
      let recv :=
        if MessageVoteReceiveOk vv crypto codec send ex size node tr ∧
            vv.certx ex.priv cert = some vote.val then
          some (cert, vote.val)
        else node.recv
      { node with
        recv := recv,
        vproof := vproof }
    | _, _ => node
  else
    node

noncomputable def nextNodeLocal (vv : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (send : Option ViewValue)
    (ex : ExtraState Private)
    (size : NodeID)
    (time : Time)
    (tr : Transition Private Nonce) (node : Node) : Node :=
  nextNodeActive vv crypto codec send ex size time tr node

noncomputable def nextNodeHelper (vv : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) (id : NodeID)
    (node : Node) : Node :=
  match tr.base with
  | .local_ dest _ _ =>
    if dest = id then
      nextNodeLocal vv crypto codec (computeSend st.nodes) st.extra
        st.nodes.length st.time tr node
    else node
  | .global _ => node

noncomputable def nextNodes (vv : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) : List (Option Node) :=
  match tr.base with
  | .local_ dest _ _ =>
    ifHonest st.nodes dest (fun n => st.nodes.set dest
          (some (nextNodeHelper vv crypto codec st tr dest n)))
      st.nodes
  | .global _ => st.nodes

def PerturbProtocolStable (st : State Private)
    (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx l =>
    (∃ n, HonestNode st.nodes dest n) ∧
    ((match l with
        | .message _ src _ _ =>
          ∃ n, HonestNode st.nodes src n ∧ n.send.isSome = true
        | _ => False) ∨
      ((match l with | .interrupt => True | _ => False) ∧
        (match ctx.interrupt () with | .send .. => True | _ => False)))
  | .global _ => False

noncomputable def nextBaseHelper (vv : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) : ExtraState Private :=
  match tr.base with
  | .global _ => st.extra
  | .local_ dest _ _ =>
    ifHonest st.nodes dest (fun _ =>
      let nodes := nextNodes vv crypto codec st tr
      let send0 := computeSend st.nodes
      let send0' := computeSend nodes
      let send := if UnanimousSend st.nodes send0 then send0 else none
      let send' := if UnanimousSend nodes send0' then send0' else none
      let delivered' := decide (AllDelivered nodes)
      nextExtra vv.certx st.stable st.time st.delay st.extra
        (decide (PerturbProtocolStable st tr))
        send send' delivered' (decide (Retiring st.time tr)) tr.abs) st.extra

structure Task where
  dest : NodeID
  deriving DecidableEq, Repr, Inhabited

abbrev sig (PC Private M : Type) :
    ProofBuilder.Sig EphemeralVoteAPI.Parameters PC M where
  ExtraState := ExtraState Private
  ExtraTransition := ExtraTransition Private
  Node := Node
  Context := EphemeralVoteAPI.Context
  Query := EphemeralVoteAPI.Query
  Task := Task
  Pub := Parameters
  toPublic := (·.toPublicParameters)
  paramsOf := (·.params)

abbrev Vertex (PC Private Message Nonce : Type) :=
  ProofBuilder.Vertex (sig PC Private Message) Nonce

noncomputable def nextBase (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) : ExtraState Private :=
  nextBaseHelper pcall crypto codec st tr

noncomputable def nextNode (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) (id : NodeID)
    (node : Node) : Node :=
  nextNodeHelper pcall crypto codec st tr id node

def FairHelper (vv : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (task : Task) (st : State Private)
    (tr : Transition Private Nonce) : Prop :=
  let send := computeSend st.nodes
  let _evt := EnumeratedNetwork.transitionEvent crypto tr.base
  ((∃ node, HonestNode st.nodes task.dest node ∧
      node.recv.isNone = true ∧ node.retired = false) ∧
    send.isSome = true ∧
    UnanimousSend st.nodes send ∧
    st.extra.deadline.isSome = true ∧
    st.extra.pstable = true ∧
    (match tr.base with
      | .local_ dest ctx _ => dest = task.dest → ¬ ctx.retire () = true
      | .global _ => True))
  →

  match tr.base with
  | .local_ dest _ l =>
    (match l with | .message .. => True | _ => False) ∧
    (match l with | .message _ _ _ presigs => presigs.length = 1 | _ => False) ∧
    dest = task.dest ∧
    ∀ node, HonestNode st.nodes task.dest node →
      MessageVoteReceiveOk vv crypto codec send st.extra st.nodes.length node tr
  | .global _ => False

noncomputable def Fair (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (task : Task) (st : State Private) (tr : Transition Private Nonce) : Prop :=
  FairHelper pcall crypto codec task st tr

noncomputable def NowSendableMessageOkAt (pcall : PrivateCall Private)
    (codec : Codec.Bytes Message) (nodes : List (Option Node)) (priv : Private)
    (id : NodeID)
    (evt : Event) (nowSendableMessage : Option (ViewValue × ViewProof ×
      ValueCertificate)) (pfcheck : EphemeralVoteAPI.CheckViewProofQ) : Prop :=
  let send := computeSend nodes
  (nowSendableMessage.isSome = true ↔
    ∃ node, HonestNode nodes id node ∧
      (match evt with
        | .message msg sigs =>
          AcceptCertificateHelper codec pfcheck pcall priv send nodes.length
              node id msg sigs
        | _ => False)) ∧
  (nowSendableMessage.isSome = true → ∀ node, HonestNode nodes id node →
    let vproof :=
      if node.vproof.isSome then node.vproof.get!.1
      else
        match evt with
        | .message msg sigs => (pcall.decode msg sigs).get!.proof.get!
        | _ => default
    nowSendableMessage.get!.1 = send.get! ∧
    nowSendableMessage.get!.2.1 = vproof)

noncomputable def NowSendableMessageOk (vv : PrivateCall Private)
    (codec : Codec.Bytes Message) (nodes : List (Option Node)) (priv : Private)
    (id : NodeID) (evt : Event)
    (check : EphemeralVoteAPI.CheckViewProofQ → Option (ViewValue ×
      ViewProof × ValueCertificate)) : Prop :=
  ∀ pfcheck, NowSendableMessageOkAt vv codec nodes priv id evt
    (check pfcheck) pfcheck

def NowEnterViewOkAt (vv : PrivateCall Private) (codec : Codec.Bytes Message)
    (nodes : List (Option Node)) (priv : Private) (id : NodeID)
    (evt : Event) (nowEnterView : Option (ViewProof × ViewValue ×
      Option ValueCertificate)) (unseal_ : PreprepareAPI.UnsealQ) : Prop :=
  let pfcheck := EphemeralBroadcastAPI.checkViewProof unseal_
  (nowEnterView.isSome = true ↔
    ∃ node, HonestNode nodes id node ∧ node.vproof.isNone = true ∧
      (match evt with
        | .message msg sigs =>
          AcceptVoteHelper codec pfcheck vv priv nodes.length node id msg sigs
        | _ => False)) ∧
  (nowEnterView.isSome = true →
    let pf :=
      match evt with
      | .message msg sigs => (vv.decode msg sigs).get!.proof.get!
      | _ => default
    nowEnterView.get!.1 = pf ∧
    (unseal_ pf ()).isSome = true ∧
    nowEnterView.get!.2.1 = (unseal_ pf ()).get!.1 ∧
    nowEnterView.get!.2.2 = (unseal_ pf ()).get!.2)

def NowEnterViewOk (vv : PrivateCall Private) (codec : Codec.Bytes Message)
    (nodes : List (Option Node)) (priv : Private) (id : NodeID)
    (evt : Event) (check : PreprepareAPI.UnsealQ → Option (ViewProof ×
      ViewValue × Option ValueCertificate)) : Prop :=
  ∀ unseal_, NowEnterViewOkAt vv codec nodes priv id evt (check unseal_) unseal_

def CheckCertificateSecure (ex : ExtraState Private)
    (check : EphemeralVoteAPI.CheckCertificateQ)
    (send : Option ViewValue) : Prop :=
  ∀ cert, (check cert ()).isSome = true →
    cert.view = ex.params.view ∧ check cert () = send

def CheckCertificateCorrect (certx : Private → ValueCertificate →
        Option ViewValue) (st : State Private) : Prop :=
  ∀ (id : NodeID) (node : Node), HonestNode st.nodes id node →
    node.recv.isSome = true → certx st.extra.priv node.recv.get!.1 =
      some node.recv.get!.2

def CheckCertificateLocalizes (priv : Private)
    (check : EphemeralVoteAPI.CheckCertificateQ)
    (certx : Private → ValueCertificate → Option ViewValue) : Prop :=
  ∀ cert, check cert () = certx priv cert

def NewCertificateValidAt (codec : Codec.Bytes Message)
    (vv : PrivateCall Private) (view : View)
    (priv : Private) (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature) : Prop :=
  (vv.decode msg sigs).isSome = true →
    let vote := (vv.decode msg sigs).get!
    let voters := vv.newCertificate priv id vote.src vote.raw sigs
    voters.length > 0 →
      vv.certx priv { view := view, votedata := vote.raw, voters := voters } =
        some vote.val

def NewCertificateValid (codec : Codec.Bytes Message) (vv : PrivateCall Private)
    (view : View) (priv : Private) : Prop :=
  ∀ id msg sigs, NewCertificateValidAt codec vv view priv id msg sigs

def CheckViewProofEquivalenceAt
    (check check' : EphemeralVoteAPI.CheckViewProofQ) (pf : ViewProof) : Prop :=
  check pf () = check' pf ()

def CheckViewProofEquivalence
    (check check' : EphemeralVoteAPI.CheckViewProofQ) : Prop :=
  ∀ pf, CheckViewProofEquivalenceAt check check' pf

def AcceptEquivalenceAt
    (accept : EphemeralVoteAPI.CheckViewProofQ → Private → NodeID →
      Runtime.Message → List Signature → Prop)
    (check check' : EphemeralVoteAPI.CheckViewProofQ) (priv : Private)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature) : Prop :=
  CheckViewProofEquivalence check check' →
    (accept check priv id msg sigs ↔ accept check' priv id msg sigs)

def AcceptEquivalence
    (accept : EphemeralVoteAPI.CheckViewProofQ → Private → NodeID →
      Runtime.Message → List Signature → Prop) : Prop :=
  ∀ check check' priv id msg sigs,
    AcceptEquivalenceAt accept check check' priv id msg sigs

def CheckCertificateDecodes (certx : Private → ValueCertificate →
        Option ViewValue)
    (priv : Private) (codec : Codec.Bytes Message) : Prop :=
  ∀ cert, (certx priv cert).isSome = true →
    (codec.dec cert.votedata).isSome = true

noncomputable def QueryValidHelper (vv : PrivateCall Private)
    (codec : Codec.Bytes Message) (st : State Private) (id : NodeID)
    (evt : Event) (query : EphemeralVoteAPI.Query) : Prop :=
  let send := computeSend st.nodes
  (¬ (∃ node, HonestNode st.nodes id node ∧ node.retired = true) →
    NowSendableMessageOk vv codec st.nodes st.extra.priv id evt
      query.nowSendableMessage) ∧
  NowEnterViewOk vv codec st.nodes st.extra.priv id evt query.nowEnterView ∧
  (¬ (∃ node, HonestNode st.nodes id node) →
    (query.getCertificate ()).isNone = true ∧
    (query.getViewProof ()).isNone = true) ∧
  (∀ node, HonestNode st.nodes id node → query.getCertificate () = node.recv ∧
    query.getViewProof () =
      (if node.vproof.isSome then some node.vproof.get!.1 else none)) ∧
  query.hasCertificate () = (query.getCertificate ()).isSome ∧
  CheckCertificateSecure st.extra query.checkCertificate send ∧
  CheckCertificateCorrect vv.certx st ∧
  CheckCertificateLocalizes st.extra.priv query.checkCertificate vv.certx ∧
  AcceptEquivalence vv.Accept ∧
  NewCertificateValid codec vv st.extra.params.view st.extra.priv ∧
  CheckCertificateDecodes vv.certx st.extra.priv codec

noncomputable def QueryValid (pcall : PrivateCall Private)
    (codec : Codec.Bytes Message) (hash : Runtime.Hasher) (st : State Private)
    (id : NodeID) (evt : Event) (query : EphemeralVoteAPI.Query) : Prop :=
  QueryValidHelper pcall codec st id evt query ∧
    EphemeralVoteAPI.DigestHintOk hash query.sendDigest

def UnsealEquivalenceAt (unseal_ unseal' : PreprepareAPI.UnsealQ)
    (pay : ViewProof) : Prop :=
  unseal_ pay () = unseal' pay ()

def UnsealEquivalence (unseal_ unseal' : PreprepareAPI.UnsealQ) : Prop :=
  ∀ pay, UnsealEquivalenceAt unseal_ unseal' pay

def NowEnterViewEquivalence (qy qy' : EphemeralVoteAPI.Query) : Prop :=
  ∀ unseal_ unseal', UnsealEquivalence unseal_ unseal' →
    qy.nowEnterView unseal_ = qy'.nowEnterView unseal'

def QueryEquivalence (qy qy' : EphemeralVoteAPI.Query) : Prop :=
  qy.getCertificate () = qy'.getCertificate () ∧
  qy.getViewProof () = qy'.getViewProof () ∧
  (∀ cert, qy.checkCertificate cert () = qy'.checkCertificate cert ()) ∧
  (∀ check check', CheckViewProofEquivalence check check' →
    qy.nowSendableMessage check = qy'.nowSendableMessage check') ∧
  NowEnterViewEquivalence qy qy' ∧
  qy.sendDigest () = qy'.sendDigest () ∧
  qy.hasCertificate () = qy'.hasCertificate ()

noncomputable def spec :
    Vertex (Codec.Bytes Message → PrivateCall Private) Private Message Nonce :=
  ProofBuilder.Vertex.build
    { Eqvqy := QueryEquivalence,
      Init := fun _ _ => Init,
      Tickp := TickOk,
      Qyp := fun crypto codec pcall0 =>
        QueryValid (pcall0 codec) codec crypto.hash,
      extra' := fun crypto codec pcall0 => nextBase (pcall0 codec) crypto codec,
      node' := fun crypto codec pcall0 => nextNode (pcall0 codec) crypto codec,
      Fair := fun crypto codec pcall0 => Fair (pcall0 codec) crypto codec }

abbrev Route (Private Params CNode Message Nonce Prefix : Type) :=
  ProofBuilder.Route Params CNode (ExtraState Private)
    (ExtraTransition Private) Node Message
    EphemeralVoteAPI.Context Nonce Task Prefix

def contextStep : (sig (Codec.Bytes Message → PrivateCall Private) Private
      Message).ContextStep Nonce :=
  some fun crypto _ _ => ContextStep crypto.hash

def Reachable (vv : Codec.Bytes Message → PrivateCall Private)
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members) (codec : Codec.Bytes Message)
    (params : List (Option EphemeralVoteAPI.Parameters))
    (rte : Route Private EphemeralVoteAPI.Parameters CNode Message Nonce Prefix)
    (prog : NetworkAbstraction.Program EphemeralVoteAPI.Parameters CNode Message
      EphemeralVoteAPI.Context)
    (iface : ProofBuilder.Interface CNode Message EphemeralVoteAPI.Query) :
      Prop :=
  ProofBuilder.ReducedConditions crypto addr codec params rte prog iface spec vv
    contextStep

noncomputable def proofSpec : ProofBuilder.Spec
      (sig (Codec.Bytes Message → PrivateCall Private) Private Message) Nonce :=
  ProofBuilder.Spec.build { vx := spec }

end AbstractEphemeralVote
