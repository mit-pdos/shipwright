import Lib4.Pbft3.ParamsQuorum
import Lib4H.HotStuff.RelayedVoteAPI
import Framework.Pbftaux.Spec.SpecLibrary
import Framework.Link.Spec

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractRelayedVote

variable {Private T CNode Message Nonce Prefix : Type}

abbrev Parameters := RelayedVoteAPI.PublicParameters

def leaderOf (params : Parameters) (size : NodeID) : NodeID :=
  ProtocolDefinitions.leader params.leader0 size params.view

def IsLeader (params : Parameters) (size : NodeID) (id : NodeID) : Prop :=
  id = leaderOf params size

structure Node where
  vproof : Option (ViewProof × ViewValue × Option ValueCertificate)
  send : Option ViewValue
  recv : Option (ValueCertificate × ViewValue)
  retired : Bool
  deriving DecidableEq, Repr, Inhabited

structure ExtraState (Private : Type) where
  params : Parameters
  priv : Private
  ctxok : Bool
  pstable : Bool
  deadline : Option Time
  broken : Bool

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

def LeaderHonest (st : State Private) : Prop :=
  ∃ lnode, HonestNode st.nodes (leaderOf st.extra.params st.nodes.length) lnode

abbrev seqHonest (nodes : List (Option T)) : Partition.T :=
  EnumeratedNetwork.honestNodes nodes

theorem seqHonest_spec (nodes : List (Option T)) :
    nodes.length = (seqHonest nodes).length :=
  EnumeratedNetwork.honestNodes_spec nodes

structure ExtraTransition (Private : Type) where
  priv : Private
  deadline : Option Time
  ctxok : Bool
  recv : Option (ValueCertificate × ViewValue)
  pstable : Bool
  send : Option ViewValue
  retired : Bool
  broken : Bool

abbrev Transition (Private Nonce : Type) :=
  AbstractNetwork.Transition RelayedVoteAPI.Context Nonce
    (ExtraTransition Private)

structure Vote where
  src : NodeID
  val : ViewValue
  raw : Runtime.Message
  proof : Option ViewProof
  deriving DecidableEq, Repr, Inhabited

structure PrivateCall (Private : Type) where
  Accept : RelayedVoteAPI.CheckViewProofQ → Private → NodeID →
    Runtime.Message → List Signature → Prop

  decode : Runtime.Message → List Signature → Option Vote

  decodeCert : Runtime.Message → List Signature →
    Option (Runtime.Message × List (NodeID × Signature) × Option ViewProof)

  newCertificate : Private → NodeID → NodeID → Runtime.Message →
    List Signature → List (NodeID × Signature)

  certx : Private → ValueCertificate → Option ViewValue

  fromLeader : Private → NodeID → Runtime.Message → List Signature → Prop

def InitCheckDecodes (pcall : Codec.Bytes Message → PrivateCall Private) :
    Prop :=
  ∀ codec priv cert, ((pcall codec).certx priv cert).isSome = true →
    (codec.dec cert.votedata).isSome = true

def Init (pcall : Codec.Bytes Message → PrivateCall Private)
    (st : State Private) : Prop :=
  InitNodes st.nodes ∧
  st.extra.ctxok = true ∧
  st.extra.pstable = true ∧
  st.extra.deadline.isNone = true ∧
  st.extra.broken = false ∧
  InitCheckDecodes pcall

def ValidContextAt (node : Node) (ctx : RelayedVoteAPI.Context) : Prop :=
  node.vproof.isSome = true → (ctx.unseal_ node.vproof.get!.1 ()).isSome = true

def ValidContext (nodes : List (Option Node)) (ctx : RelayedVoteAPI.Context) :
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

theorem nodesSends_spec (nodes : List (Option Node)) :
    nodes.length = (nodesSends nodes).length := by
  simp [nodesSends, Dafny.Seq.length_gen]

noncomputable def computeSend (nodes : List (Option Node)) : Option ViewValue :=
  let honest := Partition.count (seqHonest nodes)
  let id :=
    SeqUtil.find (SpecLibrary.honestMajorities honest (nodesSends nodes))
  ifHonest nodes id (·.send) none

def AcceptVoteHelper (codec : Codec.Bytes Message)
    (pfcheck : RelayedVoteAPI.CheckViewProofQ) (vv : PrivateCall Private)
    (params : Parameters)
    (priv : Private)
    (size : NodeID)
    (node : Node)
    (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature)
    : Prop :=
  IsLeader params size id ∧
  (codec.dec msg).isSome = true ∧
  vv.Accept pfcheck priv id msg sigs ∧
  (vv.decode msg sigs).isSome = true ∧
  (let vote := (vv.decode msg sigs).get!;
    vote.src < size ∧
    node.vproof.isSome = true)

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
      AcceptVoteHelper codec (RelayedVoteAPI.checkViewProof ctx.unseal_)
        vv ex.params ex.priv size node dest msg sigs
    | _ => False
  | .global _ => False

def AcceptCertificateHelper (codec : Codec.Bytes Message)
    (pfcheck : RelayedVoteAPI.CheckViewProofQ) (vv : PrivateCall Private)
    (params : Parameters)
    (priv : Private)
    (send : Option ViewValue)
    (size : NodeID)
    (node : Node)
    (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature)
    : Prop :=
  send.isSome = true ∧
  AcceptVoteHelper codec pfcheck vv params priv size node id msg sigs ∧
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
        (RelayedVoteAPI.checkViewProof ctx.unseal_) vv ex.params ex.priv
        send size node dest msg sigs
    | _ => False
  | .global _ => False

def AcceptCertificateMessageHelper (codec : Codec.Bytes Message)
    (pfcheck : RelayedVoteAPI.CheckViewProofQ) (vv : PrivateCall Private)
    (params : Parameters)
    (priv : Private)
    (size : NodeID)
    (node : Node)
    (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature)
    : Prop :=
  (codec.dec msg).isSome = true ∧
  (vv.decodeCert msg sigs).isSome = true ∧
  (IsLeader params size id ∨
    vv.fromLeader priv (leaderOf params size) msg sigs) ∧
  (IsLeader params size id → node.vproof.isSome = true) ∧
  (let dc := (vv.decodeCert msg sigs).get!;
    let cert : ValueCertificate :=
      { view := params.view, votedata := dc.1, voters := dc.2.1 }
    (node.vproof.isSome = true ∨
      (dc.2.2.isSome = true ∧ pfcheck dc.2.2.get! () = true)) ∧
    (vv.certx priv cert).isSome = true)

def MessageCertificateDormantOk (vv : PrivateCall Private)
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
      AcceptCertificateMessageHelper codec
        (RelayedVoteAPI.checkViewProof ctx.unseal_) vv ex.params ex.priv size
        node dest msg sigs
    | _ => False
  | .global _ => False

def AcceptRelayedCertificateHelper (codec : Codec.Bytes Message)
    (pfcheck : RelayedVoteAPI.CheckViewProofQ) (vv : PrivateCall Private)
    (params : Parameters)
    (priv : Private)
    (send : Option ViewValue)
    (size : NodeID)
    (node : Node)
    (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature)
    : Prop :=
  send.isSome = true ∧
  AcceptCertificateMessageHelper codec pfcheck vv params priv size node id msg
    sigs ∧
  node.recv.isNone = true ∧
  (let dc := (vv.decodeCert msg sigs).get!;
    vv.certx priv { view := params.view, votedata := dc.1, voters := dc.2.1 } =
      some send.get!)

def MessageCertificateReceiveOk (vv : PrivateCall Private)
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
      AcceptRelayedCertificateHelper codec
        (RelayedVoteAPI.checkViewProof ctx.unseal_) vv ex.params ex.priv
        send size node dest msg sigs
    | _ => False
  | .global _ => False

def AcceptVote (codec : Codec.Bytes Message)
    (pfcheck : RelayedVoteAPI.CheckViewProofQ) (vv : PrivateCall Private)
    (st : State Private) (id : NodeID) (evt : Event) : Prop :=
  match evt with
  | .message msg sigs =>
    ∃ node, HonestNode st.nodes id node ∧
      AcceptVoteHelper codec pfcheck vv st.extra.params st.extra.priv
        st.nodes.length node id msg sigs
  | _ => False

noncomputable def AcceptCertificate (codec : Codec.Bytes Message)
    (pfcheck : RelayedVoteAPI.CheckViewProofQ) (vv : PrivateCall Private)
    (st : State Private) (id : NodeID) (evt : Event) : Prop :=
  let send := computeSend st.nodes
  match evt with
  | .message msg sigs =>
    ∃ node, HonestNode st.nodes id node ∧
      AcceptCertificateHelper codec pfcheck vv st.extra.params st.extra.priv
        send st.nodes.length node id msg sigs
  | _ => False

def AcceptCertificateMessage (codec : Codec.Bytes Message)
    (pfcheck : RelayedVoteAPI.CheckViewProofQ) (vv : PrivateCall Private)
    (st : State Private) (id : NodeID) (evt : Event) : Prop :=
  match evt with
  | .message msg sigs =>
    ∃ node, HonestNode st.nodes id node ∧
      AcceptCertificateMessageHelper codec pfcheck vv st.extra.params
        st.extra.priv st.nodes.length node id msg sigs
  | _ => False

noncomputable def AcceptRelayedCertificate (codec : Codec.Bytes Message)
    (pfcheck : RelayedVoteAPI.CheckViewProofQ) (vv : PrivateCall Private)
    (st : State Private) (id : NodeID) (evt : Event) : Prop :=
  let send := computeSend st.nodes
  match evt with
  | .message msg sigs =>
    ∃ node, HonestNode st.nodes id node ∧
      AcceptRelayedCertificateHelper codec pfcheck vv st.extra.params
        st.extra.priv send st.nodes.length node id msg sigs
  | _ => False

def messageProof (vv : PrivateCall Private) (msg : Runtime.Message)
    (sigs : List Signature) : ViewProof :=
  if (vv.decode msg sigs).isSome then (vv.decode msg sigs).get!.proof.get!
  else (vv.decodeCert msg sigs).get!.2.2.get!

def AllDelivered (nodes : List (Option Node)) : Prop :=
  ∀ (id : Nat) (node : Node), HonestNode nodes id node → node.recv.isSome = true

def ValidAcquireDeadline (time : Time) (delay : Time)
    (tr : ExtraTransition Private) : Prop :=
  tr.deadline.isSome = true ∧
  time ≤ tr.deadline.get! ∧
  tr.deadline.get! ≤ time + 3 * delay + 3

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

def LeaderHolds (params : Parameters) (nodes : List (Option Node)) : Prop :=
  (∃ lnode, HonestNode nodes (leaderOf params nodes.length) lnode ∧
    lnode.recv.isSome = true) ∧
  ∀ (id : Nat) (node : Node), HonestNode nodes id node →
    node.vproof.isSome = true

def Ready (params : Parameters) (nodes : List (Option Node))
    (val : Option ViewValue) : Prop :=
  UnanimousSend nodes val ∨ LeaderHolds params nodes

def ValidSendContext (ctx : RelayedVoteAPI.Context) : Prop :=
  match ctx.interrupt () with
  | .send _ proof => (ctx.unseal_ proof ()).isSome = true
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

def Broken (ex : ExtraState Private) (node : Node)
    (tr : Transition Private Nonce) : Prop :=
  ex.broken = true ∨
    ((match tr.base with | .local_ .. => True | .global _ => False) ∧
    ¬ RetireOk node tr)

def ContextStepOk (node : Node) (tr : Transition Private Nonce) : Prop :=
  (match tr.base with
    | .local_ _ ctx l =>
      (match l with | .interrupt => True | _ => False) ∧
        ¬ ctx.retire () = true → ValidSendContext ctx
    | .global _ => True) ∧
  RetireOk node tr

def CheckCertificateMonotonicAt (certx : Private → ValueCertificate →
        Option ViewValue) (priv priv' : Private) (cert : ValueCertificate) :
      Prop :=
  (certx priv cert).isSome = true → certx priv cert = certx priv' cert

def CheckCertificateMonotonic (certx : Private → ValueCertificate →
        Option ViewValue) (priv priv' : Private) : Prop :=
  ∀ cert, CheckCertificateMonotonicAt certx priv priv' cert

noncomputable def nextExtra (certx : Private → ValueCertificate →
        Option ViewValue) (stable : Bool) (time : Time) (delay : Time)
    (ex : ExtraState Private) (validContext : Bool)
    (ctxstep : Bool) (perturb : Bool)
    (send : Option ViewValue) (send' : Option ViewValue) (delivered' : Bool)
    (retiring : Bool)
    (latchbreak : Bool)
    (leaderHonest : Bool)
    (certok : Bool) (tr : ExtraTransition Private) : ExtraState Private :=
  let newsend := send.isNone && send'.isSome && leaderHonest

  let ctxok' := (ex.ctxok && ctxstep) || tr.ctxok
  let ctxok := ex.ctxok && ctxok'

  let pstable' :=
    (if ctxok && !retiring then ((ex.pstable && stable && validContext) ||
                                (ex.pstable && !perturb) || tr.pstable)
    else tr.pstable) && certok
  let deadline0 :=
      nextDeadline pstable' time delay ex.deadline send newsend delivered' tr
  let deadline' :=
    if !ctxok' then none
    else if retiring then none
    else if !ex.ctxok then tr.deadline
    else if send'.isNone then none
    else deadline0

  let priv :=
      if CheckCertificateMonotonic certx ex.priv
      tr.priv then tr.priv else ex.priv

  { ex with
    priv := priv,
    deadline := deadline',
    ctxok := ctxok',
    pstable := pstable',
    broken := (ex.broken || latchbreak) && tr.broken }

noncomputable def nextNodeActive (vv : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (send : Option ViewValue) (ex : ExtraState Private)
    (size : NodeID) (time : Time)
    (tr : Transition Private Nonce) (node : Node) (ctxok : Bool) : Node :=
  if Retiring time tr then
    { node with vproof := none, recv := none, retired := node.retired ||
                 node.send.isSome }
  else if InterruptWakeOk node tr then
    match tr.base with
    | .local_ _ ctx _ =>
      let ctrl := ctx.interrupt ()
      match ctrl with
      | .wake proof val ocert =>
        { node with
          vproof := some (proof, val, ocert),
          recv := if ctxok then node.recv else tr.abs.recv }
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
          send := some val,
          recv := if ctxok then node.recv else tr.abs.recv }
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
        recv := if ctxok then recv else tr.abs.recv,
        vproof := vproof }
    | _, _ => node
  else if MessageCertificateDormantOk vv crypto codec ex size node tr then
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    match tr.base, evt with
    | .local_ _ ctx (.message _ _ lmsg _), .message _ sigs =>
      let dc := (vv.decodeCert lmsg sigs).get!
      let cert : ValueCertificate :=
        { view := ex.params.view, votedata := dc.1, voters := dc.2.1 }
      let ores := ctx.unseal_ dc.2.2.get! ()
      let vproof :=
        if node.vproof.isSome then node.vproof
        else some (dc.2.2.get!, ores.get!.1, ores.get!.2)
      let recv :=
        if MessageCertificateReceiveOk vv crypto codec send ex size node tr then
          some (cert, send.get!)
        else node.recv
      { node with
        recv := if ctxok then recv else tr.abs.recv,
        vproof := vproof }
    | _, _ => node
  else
    { node with recv := if ctxok then node.recv else tr.abs.recv }

noncomputable def nextNodeLocal (vv : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (send : Option ViewValue)
    (ex : ExtraState Private)
    (size : NodeID)
    (time : Time)
    (tr : Transition Private Nonce) (node : Node) : Node :=
  let ctxok' := (ex.ctxok && decide (ContextStepOk node tr)) || tr.abs.ctxok
  let ctxok := ex.ctxok && ctxok'
  let keep := !decide (Broken ex node tr)
  let node0 := if RetireOk node tr then node else { node with send := none }
  let node1 := nextNodeActive vv crypto codec send ex size time tr node0 ctxok
  { node1 with
    send := if keep then node1.send else tr.abs.send,
    retired := if keep then node1.retired else tr.abs.retired }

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

def PerturbProtocolStable (vv : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx l =>
    (∃ n, HonestNode st.nodes dest n) ∧
    ((match l with
        | .message _ src _ _ =>
          ∃ n, HonestNode st.nodes src n ∧
            (n.send.isSome = true ∨ n.recv.isSome = true)
        | _ => False) ∨
      ((match l with | .interrupt => True | _ => False) ∧
        (match ctx.interrupt () with | .send .. => True | _ => False)) ∨
      ((match l with | .message .. => True | _ => False) ∧
        dest = leaderOf st.extra.params st.nodes.length ∧
        ∀ n, HonestNode (nextNodes vv crypto codec st tr) dest n →
          n.recv.isSome = true))
  | .global _ => False

def CertAtLeader (params : Parameters) (nodes : List (Option Node)) : Prop :=
  ∀ lnode, HonestNode nodes (leaderOf params nodes.length) lnode →
    ∀ id node, HonestNode nodes id node → node.recv.isSome = true →
      lnode.recv.isSome = true

noncomputable def nextBaseHelper (vv : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) : ExtraState Private :=
  match tr.base with
  | .global _ => st.extra
  | .local_ dest ctx _ =>
    ifHonest st.nodes dest (fun dnode =>
      let nodes := nextNodes vv crypto codec st tr
      let send0 := computeSend st.nodes
      let send0' := computeSend nodes
      let send := if Ready st.extra.params st.nodes send0 then send0 else none
      let send' := if Ready st.extra.params nodes send0' then send0' else none
      let delivered' := decide (AllDelivered nodes)
      nextExtra vv.certx st.stable st.time st.delay st.extra
        (decide (∀ n, HonestNode st.nodes dest n → ValidContext st.nodes ctx))
        (decide (ContextStepOk dnode tr)) (decide (PerturbProtocolStable vv crypto codec st tr))
        send send' delivered' (decide (Retiring st.time tr))
        (decide (¬ RetireOk dnode tr)) (decide (LeaderHonest st))
        (decide (CertAtLeader st.extra.params nodes)) tr.abs)
      st.extra

structure Task where
  dest : NodeID
  deriving DecidableEq, Repr, Inhabited

abbrev sig (PC Private M : Type) :
    ProofBuilder.Sig RelayedVoteAPI.Parameters PC M where
  ExtraState := ExtraState Private
  ExtraTransition := ExtraTransition Private
  Node := Node
  Context := RelayedVoteAPI.Context
  Query := RelayedVoteAPI.Query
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
    Ready st.extra.params st.nodes send ∧
    st.extra.deadline.isSome = true ∧
    st.extra.pstable = true ∧
    LeaderHonest st ∧
    (match tr.base with
      | .local_ dest ctx _ => dest = task.dest → ¬ ctx.retire () = true
      | .global _ => True))
  →

  match tr.base with
  | .local_ dest _ l =>
    (match l with | .message .. => True | _ => False) ∧
    dest = task.dest ∧
    ∀ node, HonestNode st.nodes task.dest node →
      ((match l with
          | .message _ _ _ presigs => presigs.length = 1
          | _ => False) ∧
        MessageVoteReceiveOk vv crypto codec send st.extra st.nodes.length
          node tr) ∨
      MessageCertificateReceiveOk vv crypto codec send st.extra
        st.nodes.length node tr
  | .global _ => False

noncomputable def Fair (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (task : Task) (st : State Private) (tr : Transition Private Nonce) : Prop :=
  FairHelper pcall crypto codec task st tr

noncomputable def NowSendableMessageOkAt (pcall : PrivateCall Private)
    (codec : Codec.Bytes Message) (nodes : List (Option Node))
    (params : Parameters) (priv : Private) (id : NodeID)
    (evt : Event) (nowSendableMessage : Option (ViewValue × ViewProof ×
      ValueCertificate)) (pfcheck : RelayedVoteAPI.CheckViewProofQ) : Prop :=
  let send := computeSend nodes
  (nowSendableMessage.isSome = true ↔
    ∃ node, HonestNode nodes id node ∧
      (match evt with
        | .message msg sigs =>
          AcceptCertificateHelper codec pfcheck pcall params priv send
              nodes.length node id msg sigs ∨
            AcceptRelayedCertificateHelper codec pfcheck pcall params priv send
              nodes.length node id msg sigs
        | _ => False)) ∧
  (nowSendableMessage.isSome = true → ∀ node, HonestNode nodes id node →
    let vproof :=
      if node.vproof.isSome then node.vproof.get!.1
      else
        match evt with
        | .message msg sigs => messageProof pcall msg sigs
        | _ => default
    nowSendableMessage.get!.1 = send.get! ∧
    nowSendableMessage.get!.2.1 = vproof ∧
    nowSendableMessage.get!.2.2.view = params.view ∧
    pcall.certx priv nowSendableMessage.get!.2.2 = some send.get!)

noncomputable def NowSendableMessageOk (vv : PrivateCall Private)
    (codec : Codec.Bytes Message) (nodes : List (Option Node))
    (params : Parameters) (priv : Private)
    (id : NodeID) (evt : Event)
    (check : RelayedVoteAPI.CheckViewProofQ → Option (ViewValue ×
      ViewProof × ValueCertificate)) : Prop :=
  ∀ pfcheck, NowSendableMessageOkAt vv codec nodes params priv id evt
    (check pfcheck) pfcheck

def NowEnterViewOkAt (vv : PrivateCall Private) (codec : Codec.Bytes Message)
    (nodes : List (Option Node)) (params : Parameters) (priv : Private)
    (id : NodeID)
    (evt : Event) (nowEnterView : Option (ViewProof × ViewValue ×
      Option ValueCertificate)) (unseal_ : PreprepareAPI.UnsealQ) : Prop :=
  let pfcheck := RelayedVoteAPI.checkViewProof unseal_
  (nowEnterView.isSome = true ↔
    ∃ node, HonestNode nodes id node ∧ node.vproof.isNone = true ∧
      (match evt with
        | .message msg sigs =>
          AcceptVoteHelper codec pfcheck vv params priv nodes.length node id
              msg sigs ∨
            AcceptCertificateMessageHelper codec pfcheck vv params priv
              nodes.length node id msg sigs
        | _ => False)) ∧
  (nowEnterView.isSome = true →
    let pf :=
      match evt with
      | .message msg sigs => messageProof vv msg sigs
      | _ => default
    nowEnterView.get!.1 = pf ∧
    (unseal_ pf ()).isSome = true ∧
    nowEnterView.get!.2.1 = (unseal_ pf ()).get!.1 ∧
    nowEnterView.get!.2.2 = (unseal_ pf ()).get!.2)

def NowEnterViewOk (vv : PrivateCall Private) (codec : Codec.Bytes Message)
    (nodes : List (Option Node)) (params : Parameters) (priv : Private)
    (id : NodeID)
    (evt : Event) (check : PreprepareAPI.UnsealQ → Option (ViewProof ×
      ViewValue × Option ValueCertificate)) : Prop :=
  ∀ unseal_, NowEnterViewOkAt vv codec nodes params priv id evt (check unseal_)
    unseal_

def CheckCertificateSecure (ex : ExtraState Private)
    (check : RelayedVoteAPI.CheckCertificateQ)
    (send : Option ViewValue) : Prop :=
  ∀ cert, (check cert ()).isSome = true →
    cert.view = ex.params.view ∧ (ex.ctxok = true → check cert () = send)

def CheckCertificateCorrect (certx : Private → ValueCertificate →
        Option ViewValue) (st : State Private) : Prop :=
  ∀ (id : NodeID) (node : Node), HonestNode st.nodes id node →
    node.recv.isSome = true → certx st.extra.priv node.recv.get!.1 =
      some node.recv.get!.2

def CheckCertificateLocalizes (priv : Private)
    (check : RelayedVoteAPI.CheckCertificateQ)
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

theorem newCertificateValidAt_ok (codec : Codec.Bytes Message)
    (vv : PrivateCall Private) (view : View)
    (priv : Private) (id : NodeID) (msg : Runtime.Message)
    (sigs : List Signature) (h : NewCertificateValid codec vv view priv) :
    NewCertificateValidAt codec vv view priv id msg sigs :=
  h id msg sigs

def CheckViewProofEquivalenceAt
    (check check' : RelayedVoteAPI.CheckViewProofQ) (pf : ViewProof) : Prop :=
  check pf () = check' pf ()

def CheckViewProofEquivalence
    (check check' : RelayedVoteAPI.CheckViewProofQ) : Prop :=
  ∀ pf, CheckViewProofEquivalenceAt check check' pf

def AcceptEquivalenceAt
    (accept : RelayedVoteAPI.CheckViewProofQ → Private → NodeID →
      Runtime.Message → List Signature → Prop)
    (check check' : RelayedVoteAPI.CheckViewProofQ) (priv : Private)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature) : Prop :=
  CheckViewProofEquivalence check check' →
    (accept check priv id msg sigs ↔ accept check' priv id msg sigs)

def AcceptEquivalence
    (accept : RelayedVoteAPI.CheckViewProofQ → Private → NodeID →
      Runtime.Message → List Signature → Prop) : Prop :=
  ∀ check check' priv id msg sigs,
    AcceptEquivalenceAt accept check check' priv id msg sigs

def CheckCertificateDecodes (certx : Private → ValueCertificate →
        Option ViewValue)
    (priv : Private) (codec : Codec.Bytes Message) : Prop :=
  ∀ cert, (certx priv cert).isSome = true →
    (codec.dec cert.votedata).isSome = true

def DecodeExclusive (vv : PrivateCall Private) : Prop :=
  ∀ msg sigs, (vv.decode msg sigs).isSome = true →
    (vv.decodeCert msg sigs).isNone = true

def FromLeaderHeld (vv : PrivateCall Private) (st : State Private) : Prop :=
  st.extra.pstable = true →
  ∀ (node : Node) (msg : Runtime.Message) (sigs : List Signature),
    HonestNode st.nodes (leaderOf st.extra.params st.nodes.length) node →
    (vv.decodeCert msg sigs).isSome = true →
    vv.fromLeader st.extra.priv (leaderOf st.extra.params st.nodes.length)
      msg sigs →
    node.recv.isSome = true

noncomputable def QueryValidHelper (vv : PrivateCall Private)
    (codec : Codec.Bytes Message) (st : State Private) (id : NodeID)
    (evt : Event) (query : RelayedVoteAPI.Query) : Prop :=
  let send := computeSend st.nodes
  (st.extra.ctxok = true ∧
      ¬ (∃ node, HonestNode st.nodes id node ∧ node.retired = true) →
    NowSendableMessageOk vv codec st.nodes st.extra.params st.extra.priv id evt
      query.nowSendableMessage) ∧
  NowEnterViewOk vv codec st.nodes st.extra.params st.extra.priv id evt
    query.nowEnterView ∧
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
  CheckCertificateDecodes vv.certx st.extra.priv codec ∧
  DecodeExclusive vv ∧
  FromLeaderHeld vv st

noncomputable def QueryValid (pcall : PrivateCall Private)
    (codec : Codec.Bytes Message) (st : State Private) (id : NodeID)
    (evt : Event) (query : RelayedVoteAPI.Query) : Prop :=
  QueryValidHelper pcall codec st id evt query

def UnsealEquivalenceAt (unseal_ unseal' : PreprepareAPI.UnsealQ)
    (pay : ViewProof) : Prop :=
  unseal_ pay () = unseal' pay ()

def UnsealEquivalence (unseal_ unseal' : PreprepareAPI.UnsealQ) : Prop :=
  ∀ pay, UnsealEquivalenceAt unseal_ unseal' pay

def NowEnterViewEquivalence (qy qy' : RelayedVoteAPI.Query) : Prop :=
  ∀ unseal_ unseal', UnsealEquivalence unseal_ unseal' →
    qy.nowEnterView unseal_ = qy'.nowEnterView unseal'

def QueryEquivalence (qy qy' : RelayedVoteAPI.Query) : Prop :=
  qy.getCertificate () = qy'.getCertificate () ∧
  qy.getViewProof () = qy'.getViewProof () ∧
  (∀ cert, qy.checkCertificate cert () = qy'.checkCertificate cert ()) ∧
  (∀ check check', CheckViewProofEquivalence check check' →
    qy.nowSendableMessage check = qy'.nowSendableMessage check') ∧
  NowEnterViewEquivalence qy qy' ∧
  qy.hasCertificate () = qy'.hasCertificate ()

noncomputable def spec :
    Vertex (Codec.Bytes Message → PrivateCall Private) Private Message Nonce :=
  ProofBuilder.Vertex.build
    { Eqvqy := QueryEquivalence,
      Init := fun pcall0 _ => Init pcall0,
      Tickp := TickOk,
      Qyp := fun _ codec pcall0 => QueryValid (pcall0 codec) codec,
      extra' := fun crypto codec pcall0 => nextBase (pcall0 codec) crypto codec,
      node' := fun crypto codec pcall0 => nextNode (pcall0 codec) crypto codec,
      Fair := fun crypto codec pcall0 => Fair (pcall0 codec) crypto codec }

abbrev Route (Private Params CNode Message Nonce Prefix : Type) :=
  ProofBuilder.Route Params CNode (ExtraState Private)
    (ExtraTransition Private) Node Message
    RelayedVoteAPI.Context Nonce Task Prefix

def Reachable (vv : Codec.Bytes Message → PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members) (codec : Codec.Bytes Message)
    (params : List (Option RelayedVoteAPI.Parameters))
    (rte : Route Private RelayedVoteAPI.Parameters CNode Message Nonce Prefix)
    (prog : NetworkAbstraction.Program RelayedVoteAPI.Parameters CNode Message
      RelayedVoteAPI.Context)
    (iface : ProofBuilder.Interface CNode Message RelayedVoteAPI.Query) :
      Prop :=
  ProofBuilder.ReducedConditions crypto addr codec params rte prog iface spec vv
    none

noncomputable def proofSpec : ProofBuilder.Spec
      (sig (Codec.Bytes Message → PrivateCall Private) Private Message) Nonce :=
  ProofBuilder.Spec.build { vx := spec }

end AbstractRelayedVote
