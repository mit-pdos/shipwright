import Lib4.Pbft3.ParamsQuorum
import Lib4.Pbft3.EpochProofCodec
import Lib4.Pbft3.SlotMultiviewAPI
import Framework.Link.Spec

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)

open Classical

namespace AbstractSlotMultiview

variable {Private T Message Nonce : Type}

abbrev Parameters := SlotMultiviewAPI.PublicParameters

def leader (params : Parameters) (size : NodeID) (epoch : Nat) : NodeID :=
  ProtocolDefinitions.leader params.leader0 size epoch

structure Node where
  vproof : Option (Nat × ViewProof)
  ccert : Option ViewValue
  flags : Set (Nat × ViewValue)
  entered : Set Nat
  retired : Bool
  deriving Inhabited

structure ExtraState (Private : Type) where
  params : Parameters
  priv : Private
  decided : Option ViewValue
  pfs : Set (Nat × ViewProof × ViewValue)
  sent : Nat → Option ViewValue
  unstable : Set Nat
  deadlines : Nat → Option Time
  props : Set (Nat × ViewValue)

def propVals (props : Set (Nat × ViewValue)) : Set ProtocolDefinitions.Value :=
  {v | ∃ e, (e, some v) ∈ props}

abbrev ExtraState.vals (x : ExtraState Private) : Set ProtocolDefinitions.Value :=
  propVals x.props

abbrev State (Private : Type) :=
    ProofBuilder.AbstractState (ExtraState Private) Node

structure ExtraTransition (Private : Type) where
  priv : Private
  pfs : Set (Nat × ViewProof × ViewValue)
  flags : Set (Nat × ViewValue)
  vproof : Option (Nat × ViewProof)
  ccertReset : Bool
  entered : Set Nat
  unstable : Set Nat
  deadlines : Nat → Option Time
  retired : Bool
  sent : Nat → Option ViewValue
  props : Set (Nat × ViewValue)

abbrev Transition (Private Nonce : Type) :=
  AbstractNetwork.Transition SlotMultiviewAPI.Context Nonce
    (ExtraTransition Private)

inductive Task where
  | idle
  deriving DecidableEq, Inhabited

abbrev sig (PC Private M : Type) :
    ProofBuilder.Sig SlotMultiviewAPI.Parameters PC M where
  ExtraState := ExtraState Private
  ExtraTransition := ExtraTransition Private
  Node := Node
  Context := SlotMultiviewAPI.Context
  Query := SlotMultiviewAPI.Query
  Task := Task
  Pub := Parameters
  toPublic := SlotMultiviewAPI.Parameters.toPublicParameters
  paramsOf := (·.params)

abbrev Vertex (PC Private Message Nonce : Type) :=
  ProofBuilder.Vertex (sig PC Private Message) Nonce

structure PrivateCall (Private : Type) where
  unseal_ : Private → SlotMultiviewAPI.Checks → Nat → ViewProof → SlotMultiviewAPI.Unsealed
  commit : SlotMultiviewAPI.Checks → Private → NodeID → Runtime.Message →
    List Signature → Option ViewValue
  vproof : SlotMultiviewAPI.Checks → Private → NodeID → Runtime.Message →
    List Signature → Option (Nat × ViewProof)
  certified : Private → Nat → Option ViewValue
  certx : Private → Nat → Nat → ValueCertificate → Option ViewValue
  entered : SlotMultiviewAPI.Checks → Private → NodeID → Runtime.Message →
    List Signature → Option (Nat × ViewProof)

def Retiring (time : Time) (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ _ ctx l =>
    ctx.retire = true ∧
    (match l with
     | .timeout t => t ≤ time
     | _ => True)
  | .global _ => False

def RetireOk (st : State Private) (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx _ =>
    ∀ node, HonestNode st.nodes dest node → node.retired = true →
      ctx.retire = true
  | .global _ => True

def NoneRetired (st : State Private) : Prop :=
  ∀ h node, HonestNode st.nodes h node → ¬ node.retired = true

def LeaderRetired (st : State Private) (e : Nat) : Prop :=
  let l := AbstractSlotMultiview.leader st.extra.params st.nodes.length e
  ∃ node : Node, HonestNode st.nodes l node ∧ node.retired = true

def ValidContextPfAt (pcall : PrivateCall Private) (priv : Private)
    (p : Nat × ViewProof × ViewValue)
    (checks : SlotMultiviewAPI.Checks) : Prop :=
  let u := pcall.unseal_ priv checks p.1 p.2.1
  u.isSome = true ∧ u.get!.1 = p.2.2

def ValidContextPfs (pcall : PrivateCall Private) (priv : Private)
    (extra : ExtraState Private) (checks : SlotMultiviewAPI.Checks) : Prop :=
  ∀ p, p ∈ extra.pfs → ValidContextPfAt pcall priv p checks

def PropAdmitted (pcall : PrivateCall Private) (priv : Private)
    (p : Nat × ViewValue) (checks : SlotMultiviewAPI.Checks) : Prop :=
  ∃ pf : ViewProof, ValidContextPfAt pcall priv (p.1, pf, p.2) checks

def ValidContextProps (pcall : PrivateCall Private) (priv : Private)
    (extra : ExtraState Private) (checks : SlotMultiviewAPI.Checks) : Prop :=
  ∀ p, p ∈ extra.props → PropAdmitted pcall priv p checks

def ValidContextInterrupt (pcall : PrivateCall Private) (priv : Private)
    (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ _ ctx _ =>
    match ctx.interrupt () with
    | .propose val pay =>
      let u := pcall.unseal_ priv ctx.checks ctx.epoch pay
      u.isSome = true ∧ u.get!.1 = val
    | .noop => True
  | .global _ => True

def nextFlags (tr : Transition Private Nonce) (id : NodeID)
    (node : Node) : Set (Nat × ViewValue) :=
  match tr.base with
  | .local_ dest ctx (.message _ _ _ _) =>
    if id = dest then
      node.flags ∪ {p | p ∈ tr.abs.flags ∧ ¬ ctx.stop p.1 = true}
    else
      node.flags
  | _ => node.flags

noncomputable def flaggedAfter (st : State Private)
    (tr : Transition Private Nonce) (w : Nat) (x : ViewValue) : Partition.T :=
  Dafny.Seq.gen st.nodes.length (fun i : Fin st.nodes.length =>
    st.nodes[i].isSome && decide ((w, x) ∈ nextFlags tr i.val st.nodes[i].get!))

abbrev seqHonest (nodes : List (Option T)) : Partition.T :=
  EnumeratedNetwork.honestNodes nodes

def ValidContextMerge (pcall : PrivateCall Private) (st : State Private)
    (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ _ ctx _ =>
    ∀ (w e : Nat) (x : ViewValue) (pf : ViewProof),
      w < e →
        let u := pcall.unseal_ st.extra.priv ctx.checks e pf
        Quorum.majority (Partition.count (seqHonest st.nodes))
            (Partition.count (flaggedAfter st tr w x)) = true ∧
              u.isSome = true →
          u.get!.1 = x
  | .global _ => True

def ContextStep (pcall : PrivateCall Private) (st : State Private)
    (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ _ ctx _ =>
    ValidContextPfs pcall st.extra.priv st.extra ctx.checks ∧
    ValidContextProps pcall st.extra.priv st.extra ctx.checks ∧
    ValidContextInterrupt pcall st.extra.priv tr ∧
    ValidContextMerge pcall st tr ∧
    RetireOk st tr
  | .global _ => True

def HonestContextStep (pcall : PrivateCall Private) (st : State Private)
    (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ dest _ _ =>
    (∃ node : Node, HonestNode st.nodes dest node) → ContextStep pcall st tr
  | .global _ => True

def initNode : Node :=
  { vproof := none, ccert := none, flags := ∅, entered := ∅, retired := false }

def InitNodes (nodes : List (Option Node)) : Prop :=
  ∀ id node, HonestNode nodes id node → node = initNode

def Init (st : State Private) : Prop :=
  InitNodes st.nodes ∧
  0 < Partition.count (seqHonest st.nodes) ∧
  st.extra.decided.isNone = true ∧
  st.extra.pfs = ∅ ∧
  st.extra.sent = (fun _ => none) ∧
  st.extra.unstable = ∅ ∧
  st.extra.deadlines = (fun _ => none) ∧
  st.extra.props = ∅

def TickOk (st : State Private) : Prop :=
  ∀ e, (st.extra.deadlines e).isSome = true →
    st.time ≤ (st.extra.deadlines e).get!

def nextNodeViewProof (pcall : PrivateCall Private) (priv : Private)
    (node : Node) (tr : Transition Private Nonce) (evt : Event) :
    Option (Nat × ViewProof) :=
  let cand : Option (Nat × ViewProof) :=
    match tr.base with
    | .global _ => none
    | .local_ dest ctx l =>
      match l with
      | .timeout _ => none
      | .interrupt =>
        match ctx.interrupt () with
        | .propose _ pay => some (ctx.epoch, pay)
        | .noop => none
      | .message _ _ _ _ =>
        match evt with
        | .message msg sigs =>
          if tr.abs.vproof.isSome = true ∧
              (pcall.unseal_ priv ctx.checks tr.abs.vproof.get!.1
                tr.abs.vproof.get!.2).isSome = true ∧
              (pcall.entered ctx.checks priv dest msg sigs).isSome = true then
            tr.abs.vproof
          else
            none
        | _ => none
  if cand.isSome = true ∧
      (node.vproof.isNone = true ∨ cand.get!.1 < node.vproof.get!.1) then
    cand
  else
    node.vproof

def ProposeAt (tr : Transition Private Nonce) (e : Nat) : Prop :=
  match tr.base with
  | .local_ _ ctx .interrupt =>
    (match ctx.interrupt () with | .propose _ _ => True | .noop => False) ∧
    ctx.epoch = e
  | _ => False

def nextEntered (pcall : PrivateCall Private) (priv : Private)
    (node : Node) (tr : Transition Private Nonce) (evt : Event) : Set Nat :=
  match tr.base with
  | .local_ dest ctx _ =>
    node.entered ∪ {e | e ∈ tr.abs.entered ∧
      (ProposeAt tr e ∨
       (match evt with
        | .message msg sigs =>
          (pcall.entered ctx.checks priv dest msg sigs).isSome = true ∧
          (pcall.entered ctx.checks priv dest msg sigs).get!.1 = e
        | _ => False))}
  | .global _ => node.entered

def CheckViewProof (pcall : PrivateCall Private)
    (checks : SlotMultiviewAPI.Checks) (priv : Private) (id : NodeID)
    (evt : Event) : Prop :=
  match evt with
  | .message msg sigs =>
    let vproof := pcall.vproof checks priv id msg sigs
    vproof.isSome = true →
        (pcall.unseal_ priv checks vproof.get!.1 vproof.get!.2).isSome = true
  | _ => False

def CommitReceiveTransitionOk (codec : Codec.Bytes Message)
    (pcall : PrivateCall Private) (priv : Private) (id : NodeID)
    (evt : Event) (checks : SlotMultiviewAPI.Checks) : Prop :=
  match evt with
  | .message msg sigs =>
    (codec.dec msg).isSome = true ∧
    (pcall.commit checks priv id msg sigs).isSome = true ∧
    CheckViewProof pcall checks priv id evt
  | _ => False

noncomputable def nextNodeRule (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) (node : Node) : Node :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  match tr.base with
  | .local_ dest ctx l =>
    let vproof := nextNodeViewProof pcall st.extra.priv node tr evt
    let flags := nextFlags tr dest node
    let entered := nextEntered pcall st.extra.priv node tr evt
    if Retiring st.time tr then
      let all : Bool := match l with | .timeout _ => true | _ => false
      let entered' : Set Nat := if all then ∅ else node.entered ∩ tr.abs.entered
      let vproof' :=
        if all then none
        else if tr.abs.vproof = node.vproof ∨
                (tr.abs.vproof.isSome = true ∧ node.vproof.isSome = true ∧
                 tr.abs.vproof.get!.1 > node.vproof.get!.1 ∧
                 tr.abs.vproof.get!.1 ∈ entered')
        then tr.abs.vproof
        else none
      { node with
        vproof := vproof',
        ccert :=
            if all ∨ tr.abs.ccertReset then none else node.ccert,
        flags := flags,
        entered := entered',
        retired :=
            node.retired || (all && decide (node.flags ≠ ∅)) || tr.abs.retired }
    else if node.ccert.isNone = true ∧
        CommitReceiveTransitionOk codec pcall st.extra.priv dest evt
          ctx.checks then
      let cval :=
        (match evt with
         | .message msg sigs =>
             pcall.commit ctx.checks st.extra.priv dest msg sigs
         | _ => none).get!
      { node with vproof := vproof, ccert := some cval, flags := flags,
                   entered := entered }
    else
      { node with vproof := vproof, flags := flags, entered := entered }
  | .global _ => node

noncomputable def nextNodeLocal (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) (node : Node) : Node :=
  nextNodeRule pcall crypto codec st tr node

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

def CertxMonotonic (pcall : PrivateCall Private) (priv priv' : Private) :
    Prop :=
  ∀ (e kind : Nat) (cert : ValueCertificate),
    (pcall.certx priv e kind cert).isSome = true →
      pcall.certx priv' e kind cert = pcall.certx priv e kind cert

noncomputable def nextPriv (pcall : PrivateCall Private)
    (st : State Private) (tr : Transition Private Nonce) : Private :=
  if CertxMonotonic pcall st.extra.priv
    tr.abs.priv then tr.abs.priv else st.extra.priv

noncomputable def nextPfs (pcall : PrivateCall Private)
    (st : State Private) (tr : Transition Private Nonce) :
    Set (Nat × ViewProof × ViewValue) :=
  match tr.base with
  | .local_ _ ctx _ =>
    let kept := if Retiring st.time tr then
        {p | p ∈ st.extra.pfs ∧ p ∈ tr.abs.pfs}
      else st.extra.pfs
    kept ∪
      {p | p ∈ tr.abs.pfs ∧ ValidContextPfAt pcall st.extra.priv p ctx.checks}
  | .global _ => st.extra.pfs

noncomputable def nextProps (pcall : PrivateCall Private)
    (st : State Private) (tr : Transition Private Nonce) :
    Set (Nat × ViewValue) :=
  match tr.base with
  | .local_ _ ctx _ =>
    let kept := if Retiring st.time tr then
        {p | p ∈ st.extra.props ∧ p ∈ tr.abs.props}
      else st.extra.props
    kept ∪
      {p | p ∈ tr.abs.props ∧ PropAdmitted pcall st.extra.priv p ctx.checks}
  | .global _ => st.extra.props

noncomputable def nextDecided (pcall : PrivateCall Private) (st : State Private)
    (tr : Transition Private Nonce) : Option ViewValue :=
  if st.extra.decided.isSome = true then
    st.extra.decided
  else if h : (match tr.base with | .local_ _ _ (.message _ _ _ _) =>
                                   True | _ => False) ∧
      ∃ v : ViewValue, (∃ w : Nat, pcall.certified (nextPriv pcall st tr) w =
        some v) ∧
      (v.isSome = true → v.get! ∈ propVals (nextProps pcall st tr)) then
    some (Classical.choose h.2)
  else
    none

def LeaderHonest (st : State Private) (e : Nat) : Prop :=
  let l := leader st.extra.params st.nodes.length e
  ∃ node : Node, HonestNode st.nodes l node

def HonestProposeAt (st : State Private) (tr : Transition Private Nonce)
    (e : Nat) : Prop :=
  ProposeAt tr e ∧
  (match tr.base with
   | .local_ dest _ _ => dest = AbstractSlotMultiview.leader st.extra.params
       st.nodes.length e
   | .global _ => False) ∧
  LeaderHonest st e

def PerturbAt (st : State Private) (tr : Transition Private Nonce)
    (e : Nat) : Prop :=
  match tr.base with
  | .local_ _ ctx l =>
    ¬ LeaderHonest st e ∨
    ProposeAt tr e ∨
    ((match l with | .message _ _ _ _ => True | _ => False) ∧
     (st.extra.sent e).isSome = true) ∨
    ctx.retire = true ∨
    LeaderRetired st e
  | .global _ => False

def KeepsStable (st : State Private) (tr : Transition Private Nonce)
    (e : Nat) : Prop :=
  (match tr.base with
   | .local_ _ ctx _ => ¬ ctx.stop e = true
   | .global _ => False) ∧
  (match tr.base with
   | .local_ _ ctx _ => ¬ ctx.retire = true
   | .global _ => False) ∧
  (st.stable = true ∨ ¬ PerturbAt st tr e)

noncomputable def nextSent (st : State Private)
    (tr : Transition Private Nonce) (e : Nat) : Option ViewValue :=
  if ((st.extra.sent e).isSome = true ∧ (¬ (Retiring st.time tr ∧
            (match tr.base with
             | .local_ dest _ _ => dest =
                 leader st.extra.params st.nodes.length e
             | .global _ => False)) ∨
         (tr.abs.sent e).isSome = true)) ∨
      (HonestProposeAt st tr e ∧ ¬ Retiring st.time tr) then
    some
      (if (st.extra.sent e).isSome = true then
        (st.extra.sent e).get!
      else
        match tr.base with
        | .local_ _ ctx _ =>
          match ctx.interrupt () with
          | .propose val _ => val
          | .noop => default
        | .global _ => default)
  else
    none

def nextUnstable (st : State Private) (tr : Transition Private Nonce) :
    Set Nat :=
  {e | (e ∈ st.extra.unstable ∨ ¬ KeepsStable st tr e) ∧ e ∈ tr.abs.unstable}

def ValidAcquire (d time delay : Time) : Prop :=
  time ≤ d + 1 ∧
  d ≤ time + delay + delay + delay + delay + delay + 6

noncomputable def ccertAfter
    (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) (id : NodeID)
    (node : Node) : Option ViewValue :=
  match tr.base with
  | .local_ dest _ _ =>
    if id = dest then (nextNodeLocal pcall crypto codec st tr node).ccert
    else node.ccert
  | .global _ => node.ccert

def AllCommittedAfter
    (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) : Prop :=
  ∀ id node, HonestNode st.nodes id node →
    (ccertAfter pcall crypto codec st tr id node).isSome = true

noncomputable def nextDeadlineAt
    (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce)
    (e : Nat) : Option Time :=
  let w := if (tr.abs.deadlines e).isSome = true then some (tr.abs.deadlines e).get! else none
  if Retiring st.time tr then
    (if w.isSome = true ∧ (if (st.extra.deadlines e).isSome = true
         then (w.get! = (st.extra.deadlines e).get! ∨
               (st.time ≤ w.get! ∧ w.get! ≤ (st.extra.deadlines e).get!))
         else ValidAcquire w.get! st.time st.delay)
     then w else none)
  else if AllCommittedAfter pcall crypto codec st tr ∨
      e ∈ nextUnstable st tr then
    w
  else if (st.extra.deadlines e).isSome = true ∧
        (st.extra.sent e).isSome = true then
    let d := (st.extra.deadlines e).get!
    some (if w.isSome = true ∧ st.time ≤ w.get! ∧ w.get! ≤ d then w.get! else d)
  else if HonestProposeAt st tr e ∧ ¬ (st.extra.sent e).isSome = true ∧
        st.stable = true then
    some (if w.isSome = true ∧ ValidAcquire w.get! st.time
        st.delay then w.get! else st.time)
  else if ¬ (st.extra.sent e).isSome = true ∧ ¬ HonestProposeAt st tr e then
    (if w.isSome = true ∧ (st.extra.deadlines e).isSome = true ∧
        w.get! = (st.extra.deadlines e).get! then w else none)
  else
    w

noncomputable def nextDeadlines
    (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce)
    (e : Nat) : Option Time :=
  if (nextDeadlineAt pcall crypto codec st tr e).isSome = true then
    some (nextDeadlineAt pcall crypto codec st tr e).get!
  else
    none

noncomputable def nextExtra (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) : ExtraState Private :=
  { st.extra with
    sent := nextSent st tr,
    unstable := nextUnstable st tr,
    deadlines := nextDeadlines pcall crypto codec st tr,
    priv := nextPriv pcall st tr,
    decided := nextDecided pcall st tr,
    pfs := nextPfs pcall st tr,
    props := nextProps pcall st tr }

noncomputable def nextBase (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) : ExtraState Private :=
  match tr.base with
  | .global _ => st.extra
  | .local_ dest _ _ =>
    ifHonest st.nodes dest (fun _ => nextExtra pcall crypto codec st tr)
        st.extra

def FairHelper (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (task : Task) (st : State Private) (tr : Transition Private Nonce) : Prop :=
  True

def Fair (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (task : Task) (st : State Private)
    (tr : Transition Private Nonce) : Prop :=
  FairHelper pcall crypto codec task st tr

def NowCommitOkAt (codec : Codec.Bytes Message) (pcall : PrivateCall Private)
    (st : State Private) (id : NodeID) (evt : Event)
    (nowCommit : Option ViewValue) (checks : SlotMultiviewAPI.Checks) : Prop :=
  (nowCommit.isSome = true →
    match evt with
    | .message msg sigs =>
      pcall.commit checks st.extra.priv id msg sigs = some nowCommit.get! ∧
      CheckViewProof pcall checks st.extra.priv id evt
    | _ => False) ∧
  (nowCommit.isSome = true ∧ nowCommit.get!.isSome = true →
    nowCommit.get!.get! ∈ st.extra.vals) ∧
  (nowCommit.isSome = true → st.extra.decided = some nowCommit.get!) ∧
  (∀ node, HonestNode st.nodes id node → node.ccert.isNone = true ∧
      CommitReceiveTransitionOk codec pcall st.extra.priv id evt checks
    →
    nowCommit.isSome = true)

def CertificateIsDecision (st : State Private) (id : NodeID) : Prop :=
  ∀ node, HonestNode st.nodes id node → node.ccert.isSome = true →
    st.extra.decided.isSome = true ∧
    node.ccert.get! = st.extra.decided.get!

def DecisionIsRequest (st : State Private) : Prop :=
  st.extra.decided.isSome = true ∧ st.extra.decided.get!.isSome = true →
    st.extra.decided.get!.get! ∈ st.extra.vals

def CertifiedIsDecision (pcall : PrivateCall Private) (st : State Private) :
    Prop :=
  ∀ (w : Nat) (v : ViewValue), pcall.certified st.extra.priv w = some v →
    st.extra.decided.isSome = true ∧ v = st.extra.decided.get! ∧
    (v.isSome = true → v.get! ∈ st.extra.vals)

def CheckCertSecure (pcall : PrivateCall Private) (st : State Private)
    (checkCert : Nat → Nat → ValueCertificate →
      RuntimeLibrary.FutureOption ViewValue) : Prop :=
  ∀ (e kind : Nat) (cert : ValueCertificate),
    (checkCert e kind cert ()).isSome = true →
      let v := (checkCert e kind cert ()).get!
      (kind = 1 → pcall.certified st.extra.priv e = some v) ∧
      (v.isSome = true → v.get! ∈ st.extra.vals) ∧
      (∀ (h : NodeID) (node : Node) (y : ViewValue),
        HonestNode st.nodes h node → (e, y) ∈ node.flags → y = v) ∧
      (NoneRetired st → ∃ pf : ViewProof, (e, pf, v) ∈ st.extra.pfs) ∧
      (e, v) ∈ st.extra.props

def FlagsProposed (st : State Private) : Prop :=
  ∀ (h : NodeID) (node : Node) (f : Nat × ViewValue),
    HonestNode st.nodes h node → f ∈ node.flags → f ∈ st.extra.props

noncomputable def flagPartition (nodes : List (Option Node)) (w : Nat)
    (v : ViewValue) : Partition.T :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    nodes[i].isSome && decide ((w, v) ∈ nodes[i].get!.flags))

def DecidedFlagged (st : State Private) : Prop :=
  st.extra.decided.isSome = true →
    ∃ w : Nat, Quorum.majority (Partition.count (seqHonest st.nodes))
      (Partition.count (flagPartition st.nodes w st.extra.decided.get!)) = true

def FlagsSent (st : State Private) : Prop :=
  ∀ (h : NodeID) (node : Node) (f : Nat × ViewValue),
    HonestNode st.nodes h node → f ∈ node.flags ∧
        LeaderHonest st f.1 ∧ ¬ LeaderRetired st f.1 →
      (st.extra.sent f.1).isSome = true ∧ (st.extra.sent f.1).get! = f.2

def FlagsHeld (st : State Private) : Prop :=
  NoneRetired st →
  ∀ (h : NodeID) (node : Node) (f : Nat × ViewValue),
    HonestNode st.nodes h node → f ∈ node.flags →
      ∃ pf : ViewProof, (f.1, pf, f.2) ∈ st.extra.pfs

def CertifiedIsMajority (pcall : PrivateCall Private) (st : State Private) :
    Prop :=
  ∀ (w : Nat) (v : ViewValue), pcall.certified st.extra.priv w = some v →
      Quorum.majority (Partition.count (seqHonest st.nodes))
        (Partition.count (flagPartition st.nodes w v)) = true

def HighestCoversFlags (pcall : PrivateCall Private) (st : State Private)
    (node : Node) (highest : Nat →
        Option (Nat × Nat × ValueCertificate)) : Prop :=
  ∀ (p : Nat × ViewValue) (bound : Nat),
    p ∈ node.flags ∧ p.1 ≤ bound → (highest bound).isSome = true ∧
      (p.1 ≤ (highest bound).get!.1 ∧ (highest bound).get!.1 ≤ bound) ∧
      (pcall.certx st.extra.priv (highest bound).get!.1 (highest bound).get!.2.1
        (highest bound).get!.2.2).isSome = true

def HighestChecks (pcall : PrivateCall Private) (st : State Private)
    (highest : Nat → Option (Nat × Nat × ValueCertificate)) : Prop :=
  ∀ b : Nat, (highest b).isSome = true → (highest b).get!.1 ≤ b ∧
    (pcall.certx st.extra.priv (highest b).get!.1 (highest b).get!.2.1
      (highest b).get!.2.2).isSome = true

def CommitCertMonotone (commitCert : Nat → Option (Nat × ValueCertificate)) :
      Prop :=
  ∀ b b' : Nat, b ≤ b' ∧ (commitCert b).isSome = true →
    (commitCert b').isSome = true

def CommitCertChecks (pcall : PrivateCall Private) (st : State Private)
    (commitCert : Nat → Option (Nat × ValueCertificate)) : Prop :=
  ∀ b : Nat, (commitCert b).isSome = true → (commitCert b).get!.1 ≤ b ∧
    (pcall.certx st.extra.priv (commitCert b).get!.1 1
        (commitCert b).get!.2).isSome = true

def SentIsCertified (pcall : PrivateCall Private) (st : State Private) : Prop :=
  ∀ e, (st.extra.sent e).isSome = true ∧
    (pcall.certified st.extra.priv e).isSome = true →
    pcall.certified st.extra.priv e = some (st.extra.sent e).get!

def CommitCertHeld (node : Node)
    (commitCert : Nat → Option (Nat × ValueCertificate)) : Prop :=
  node.ccert.isSome = true → ∃ w : Nat, w ∈ node.entered ∧
    (commitCert w).isSome = true

def HighestEntered (node : Node)
    (highest : Nat → Option (Nat × Nat × ValueCertificate)) : Prop :=
  ∀ b : Nat, (highest b).isSome = true → (highest b).get!.1 ∈ node.entered

def ChecksEquivalent (c c' : SlotMultiviewAPI.Checks) : Prop :=
  (∀ pf, c.unseal_ pf () = c'.unseal_ pf ()) ∧
  (∀ (e : Nat) pf, c.checkEpoch e pf () = c'.checkEpoch e pf ()) ∧
  (∀ (e : Nat) pf, c.merge e pf = c'.merge e pf) ∧
  c.num = c'.num

def CommitCongruent (pcall : PrivateCall Private) (priv : Private)
    (id : NodeID) : Prop :=
  ∀ (checks checks' : SlotMultiviewAPI.Checks) (msg : Runtime.Message)
    (sigs : List Signature),
    ChecksEquivalent checks checks' → pcall.commit checks priv id msg sigs =
        pcall.commit checks' priv id msg sigs ∧
      pcall.vproof checks priv id msg sigs =
        pcall.vproof checks' priv id msg sigs

def PrivateCallPinned (pcall : PrivateCall Private) (st : State Private)
    (id : NodeID) (evt : Event) (query : SlotMultiviewAPI.Query) : Prop :=
  CommitCongruent pcall st.extra.priv id ∧
  (∀ (e kind : Nat) (cert : ValueCertificate),
    query.checkCert e kind cert () = pcall.certx st.extra.priv e kind cert) ∧
  (∀ (checks : SlotMultiviewAPI.Checks) (e : Nat) (pf : ViewProof),
    pcall.unseal_ st.extra.priv checks e pf = SlotMultiviewAPI.epochUnseal
        (fun (e0 : Nat) (k : Nat) (c : ValueCertificate) =>
          pcall.certx st.extra.priv e0 k c)
        checks e pf) ∧
  (∀ checks : SlotMultiviewAPI.Checks, query.nowEntered checks =
      (match evt with
       | .message msg sigs => pcall.entered checks st.extra.priv id msg sigs
       | _ => none)) ∧
  (∀ (checks : SlotMultiviewAPI.Checks) (msg : Runtime.Message)
    (sigs : List Signature),
    (pcall.entered checks st.extra.priv id msg sigs).isSome = true →
      (pcall.unseal_ st.extra.priv checks
        (pcall.entered checks st.extra.priv id msg sigs).get!.1
        (pcall.entered checks st.extra.priv id msg sigs).get!.2).isSome = true)

def QueryValid (pcall : PrivateCall Private) (codec : Codec.Bytes Message)
    (st : State Private) (id : NodeID) (evt : Event)
    (query : SlotMultiviewAPI.Query) : Prop :=
  ifHonest st.nodes id (fun node =>
    PrivateCallPinned pcall st id evt query ∧
    CertifiedIsMajority pcall st ∧
    (¬ node.retired = true ∧ node.flags ≠ ∅ → node.vproof.isSome = true) ∧
    (¬ node.retired = true → HighestCoversFlags pcall st node query.highest) ∧
    HighestChecks pcall st query.highest ∧
    CommitCertMonotone query.commitCert ∧
    CommitCertChecks pcall st query.commitCert ∧
    (CommitCertHeld node query.commitCert ∧ HighestEntered node query.highest ∧
      SentIsCertified pcall st) ∧
    (CertificateIsDecision st id ∧ DecisionIsRequest st ∧
      CertifiedIsDecision pcall st ∧
      DecidedFlagged st ∧
      FlagsSent st ∧
      FlagsHeld st ∧
      FlagsProposed st ∧
      (∀ (h : NodeID) (n : Node), HonestNode st.nodes h n →
            ¬ n.retired = true ∧ n.flags ≠ ∅ →
          n.vproof.isSome = true) ∧
      CheckCertSecure pcall st query.checkCert ∧
      (¬ node.retired = true → ∀ checks : SlotMultiviewAPI.Checks,
        NowCommitOkAt codec pcall st id evt
          (query.nowCommit checks) checks))) True

def QueryEquivalence (qy qy' : SlotMultiviewAPI.Query) : Prop :=
  (∀ c c' : SlotMultiviewAPI.Checks, ChecksEquivalent c c' →
    qy.nowCommit c = qy'.nowCommit c') ∧
  (∀ bound : Nat, qy.highest bound = qy'.highest bound) ∧
  (∀ bound : Nat, qy.commitCert bound = qy'.commitCert bound) ∧
  (∀ (e kind : Nat) cert, qy.checkCert e kind cert () = qy'.checkCert e
      kind cert ()) ∧
  (∀ c c' : SlotMultiviewAPI.Checks, ChecksEquivalent c c' →
    qy.nowEntered c = qy'.nowEntered c')

noncomputable def spec :
    Vertex (Codec.Bytes Message → PrivateCall Private) Private Message Nonce :=
  ProofBuilder.Vertex.build
    { Eqvqy := QueryEquivalence,
      Init := fun _ _ => Init,
      Tickp := TickOk,
      Qyp := fun _ codec pcall0 => QueryValid (pcall0 codec) codec,
      extra' := fun crypto codec pcall0 => nextBase (pcall0 codec) crypto codec,
      node' := fun crypto codec pcall0 => nextNode (pcall0 codec) crypto codec,
      Fair := fun crypto codec pcall0 => Fair (pcall0 codec) crypto codec }

def contextStep : (sig (Codec.Bytes Message → PrivateCall Private) Private
      Message).ContextStep Nonce :=
  some fun _ codec pcall0 => HonestContextStep (pcall0 codec)

noncomputable def proofSpec : ProofBuilder.Spec
      (sig (Codec.Bytes Message → PrivateCall Private) Private Message) Nonce :=
  ProofBuilder.Spec.build { vx := spec }

end AbstractSlotMultiview
