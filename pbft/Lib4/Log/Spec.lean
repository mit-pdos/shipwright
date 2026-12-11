import Lib4.Pbft3.ParamsQuorum
import Lib4.Pbft3.LogAPI
import Framework.Link.Spec

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractLog

variable {Private M T Message Nonce : Type}

abbrev Parameters := SlotMultiviewAPI.PublicParameters

structure Node where
  done : Set SeqNum
  active : Set SeqNum
  flags : Set (SeqNum × Nat × ViewValue)
  entered : Set (SeqNum × Nat)
  retired : Set SeqNum
  deriving Inhabited

structure ExtraState (Private : Type) where
  params : Parameters
  priv : Private
  log : SeqNum → Option ViewValue
  pfs : Set (SeqNum × Nat × ViewProof × ViewValue)
  sent : SeqNum × Nat → Option ViewValue
  unstable : Set (SeqNum × Nat)
  deadlines : SeqNum × Nat → Option Time
  props : Set (SeqNum × Nat × ViewValue)

def propVals (props : Set (SeqNum × Nat × ViewValue)) :
    Set ProtocolDefinitions.Value :=
  {v | ∃ num e, (num, e, some v) ∈ props}

abbrev ExtraState.vals (x : ExtraState Private) : Set ProtocolDefinitions.Value :=
  propVals x.props

abbrev State (Private : Type) :=
    ProofBuilder.AbstractState (ExtraState Private) Node

structure ExtraTransition (Private : Type) where
  priv : Private
  pfs : Set (SeqNum × Nat × ViewProof × ViewValue)
  flags : Set (SeqNum × Nat × ViewValue)
  started : Option SeqNum
  decision : Option (SeqNum × Nat × ViewValue)
  entered : Set (SeqNum × Nat)
  unstable : Set (SeqNum × Nat)
  deadlines : SeqNum × Nat → Option Time
  retired : Set SeqNum
  kdone : Set SeqNum
  kactive : Set SeqNum
  kentered : Set (SeqNum × Nat)
  sent : SeqNum × Nat → Option ViewValue
  props : Set (SeqNum × Nat × ViewValue)

abbrev Transition (Private Nonce : Type) :=
  AbstractNetwork.Transition LogAPI.Context Nonce (ExtraTransition Private)

inductive Task where
  | idle
  deriving DecidableEq, Inhabited

abbrev sig (PC Private M : Type) : ProofBuilder.Sig LogAPI.Parameters PC M where
  ExtraState := ExtraState Private
  ExtraTransition := ExtraTransition Private
  Node := Node
  Context := LogAPI.Context
  Query := LogAPI.Query
  Task := Task
  Pub := Parameters
  toPublic := SlotMultiviewAPI.Parameters.toPublicParameters
  paramsOf := (·.params)

abbrev Vertex (PC Private Message Nonce : Type) :=
  ProofBuilder.Vertex (sig PC Private Message) Nonce

abbrev Unsealed :=
  Option (ViewValue × Option ValueCertificate)

structure PrivateCall (Private : Type) where
  unseal_ : Private → LogAPI.UnsealQ → LogAPI.CheckEpochQ → LogAPI.MergeQ →
    SeqNum → Nat → ViewProof → Unsealed
  commit : LogAPI.UnsealQ → LogAPI.CheckEpochQ → LogAPI.MergeQ → Private →
    NodeID → Runtime.Message → List Signature →
    Option (SeqNum × ViewValue)
  slotx : Runtime.Message → Option SeqNum
  certified : Private → SeqNum → Nat → Option ViewValue
  certx : Private → SeqNum → Nat → Nat → ValueCertificate → Option ViewValue
  entered : LogAPI.UnsealQ → LogAPI.CheckEpochQ → LogAPI.MergeQ → Private →
    NodeID → Runtime.Message → List Signature →
    Option (SeqNum × Nat × ViewProof)

def epochUnseal (certx : SeqNum → Nat → Nat → ValueCertificate →
      Option ViewValue)
    (u : LogAPI.UnsealQ) (c : LogAPI.CheckEpochQ) (m : LogAPI.MergeQ)
    (num : SeqNum) (epoch : Nat) (pf : ViewProof) : Unsealed :=
  SlotMultiviewAPI.epochUnseal
    (fun (e : Nat) (k : Nat) (cert : ValueCertificate) => certx num e k cert)
    { unseal_ := u, checkEpoch := c, merge := m, num := num } epoch pf

def slotOf (codec : Codec.Bytes (SeqNum × M))
    (msg : Runtime.Message) : Option SeqNum :=
  let om := codec.dec msg
  match om with
  | some v => some v.1
  | none => none

def slotsOf (props : List LogAPI.Proposal) : Set SeqNum :=
  {n | ∃ i : Nat, i < props.length ∧ props[i]!.1 = n}

def DistinctSlots (props : List LogAPI.Proposal) : Prop :=
  ∀ i j : Nat, i < j ∧ j < props.length → props[i]!.1 ≠ props[j]!.1

noncomputable def proposed (pcall : PrivateCall Private)
    (tr : Transition Private Nonce) : Set SeqNum :=
  match tr.base with
  | .local_ _ ctx l =>
    if (match l with | .timeout _ => True | _ => False) ∨
        ¬ DistinctSlots (ctx.proposals ()) then
      ∅
    else
      {n | n ∈ slotsOf (ctx.proposals ()) ∧
        (match l with
         | .message _ _ msg _ => pcall.slotx msg ≠ some n
         | _ => True)}
  | .global _ => ∅

def Retires (pcall : PrivateCall Private) (time : Time)
    (tr : Transition Private Nonce) (num : SeqNum) : Prop :=
  match tr.base with
  | .local_ _ ctx l =>
    num < ctx.low ∧
    ((match l with | .timeout t => t ≤ time | _ => False) ∨
     (match l with | .message _ _ msg _ => pcall.slotx msg =
                    some num | _ => False) ∨
     ((match l with | .timeout _ => False | _ => True) ∧
      DistinctSlots (ctx.proposals ()) ∧ num ∈ slotsOf (ctx.proposals ())))
  | .global _ => False

def retired (pcall : PrivateCall Private) (time : Time)
    (tr : Transition Private Nonce) : Set SeqNum :=
  {num | Retires pcall time tr num}

def RetireOk (st : State Private) (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx _ =>
    ∀ node, HonestNode st.nodes dest node →
      ∀ num, num ∈ node.retired → num < ctx.low
  | .global _ => True

def NoneRetired (st : State Private) (num : SeqNum) : Prop :=
  ∀ h node, HonestNode st.nodes h node → num ∉ node.retired

def leaderOf (st : State Private) (e : Nat) : NodeID :=
  ProtocolDefinitions.leader st.extra.params.leader0 st.nodes.length e

def LeaderHonest (st : State Private) (e : Nat) : Prop :=
  ∃ node : Node, HonestNode st.nodes (leaderOf st e) node

def LeaderRetired (st : State Private) (num : SeqNum) (e : Nat) : Prop :=
  ∃ node : Node, HonestNode st.nodes (leaderOf st e) node ∧ num ∈ node.retired

def unsealCtx (pcall : PrivateCall Private) (priv : Private)
    (tr : Transition Private Nonce) (num : SeqNum)
    (epoch : Nat) (pf : ViewProof) : Unsealed :=
  match tr.base with
  | .local_ _ ctx _ =>
    pcall.unseal_ priv ctx.unseal_ ctx.checkEpoch ctx.merge num epoch pf
  | .global _ => none

def ValidContextProposals (pcall : PrivateCall Private) (priv : Private)
    (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ _ ctx _ =>
    let props := ctx.proposals ()
    ∀ i : Nat, i < props.length →
      let u := unsealCtx pcall priv tr props[i]!.1 ctx.epoch props[i]!.2.2
      u.isSome = true ∧ u.get!.1 = props[i]!.2.1
  | .global _ => True

def nextFlags (tr : Transition Private Nonce) (id : NodeID) (node : Node) :
      Set (SeqNum × Nat × ViewValue) :=
  match tr.base with
  | .local_ dest ctx (.message _ _ _ _) =>
    if id = dest then
      node.flags ∪ {f | f ∈ tr.abs.flags ∧ ¬ ctx.stop f.2.1 = true}
    else
      node.flags
  | _ => node.flags

noncomputable def flaggedAfter (st : State Private)
    (tr : Transition Private Nonce) (num : SeqNum) (w : Nat)
    (x : ViewValue) : Partition.T :=
  Dafny.Seq.gen st.nodes.length (fun i : Fin st.nodes.length =>
    st.nodes[i].isSome &&
        decide ((num, w, x) ∈ nextFlags tr i.val st.nodes[i].get!))

abbrev seqHonest (nodes : List (Option T)) : Partition.T :=
  EnumeratedNetwork.honestNodes nodes

def ValidContextMerge (pcall : PrivateCall Private) (st : State Private)
    (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ _ _ _ =>
    ∀ (num : SeqNum) (w e : Nat) (x : ViewValue) (pf : ViewProof),
      w < e →
        let u := unsealCtx pcall st.extra.priv tr num e pf
        Quorum.majority (Partition.count (seqHonest st.nodes))
            (Partition.count (flaggedAfter st tr num w x)) = true ∧
              u.isSome = true →
          u.get!.1 = x
  | .global _ => True

def ValidContextPfAt (pcall : PrivateCall Private) (priv : Private)
    (tr : Transition Private Nonce) (p : SeqNum × Nat × ViewProof ×
      ViewValue) : Prop :=
  let u := unsealCtx pcall priv tr p.1 p.2.1 p.2.2.1
  u.isSome = true ∧ u.get!.1 = p.2.2.2

def ValidContextPfs (pcall : PrivateCall Private) (st : State Private)
    (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ _ _ _ => ∀ p, p ∈ st.extra.pfs →
      ValidContextPfAt pcall st.extra.priv tr p
  | .global _ => True

def PropAdmitted (pcall : PrivateCall Private) (priv : Private)
    (tr : Transition Private Nonce) (p : SeqNum × Nat × ViewValue) : Prop :=
  ∃ pf : ViewProof, ValidContextPfAt pcall priv tr (p.1, p.2.1, pf, p.2.2)

def ValidContextProps (pcall : PrivateCall Private) (st : State Private)
    (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ _ _ _ => ∀ p, p ∈ st.extra.props →
      PropAdmitted pcall st.extra.priv tr p
  | .global _ => True

def ContextStep (pcall : PrivateCall Private) (st : State Private)
    (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ _ _ _ =>
    ValidContextProposals pcall st.extra.priv tr ∧
    ValidContextMerge pcall st tr ∧
    ValidContextPfs pcall st tr ∧
    ValidContextProps pcall st tr ∧
    RetireOk st tr
  | .global _ => True

def HonestContextStep (pcall : PrivateCall Private) (st : State Private)
    (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ dest _ _ =>
    (∃ node : Node, HonestNode st.nodes dest node) → ContextStep pcall st tr
  | .global _ => True

def InitNodes (nodes : List (Option Node)) : Prop :=
  ∀ id node, HonestNode nodes id node →
    node = { done := ∅, active := ∅, flags := ∅, entered := ∅, retired := ∅ }

def Init (st : State Private) : Prop :=
  InitNodes st.nodes ∧
  0 < Partition.count (seqHonest st.nodes) ∧
  st.extra.log = (fun _ => none) ∧
  st.extra.pfs = ∅ ∧
  st.extra.sent = (fun _ => none) ∧
  st.extra.unstable = ∅ ∧
  st.extra.deadlines = (fun _ => none) ∧
  st.extra.props = ∅

def TickOk (st : State Private) : Prop :=
  ∀ k, (st.extra.deadlines k).isSome = true →
    st.time ≤ (st.extra.deadlines k).get!

def commitAt (pcall : PrivateCall Private) (priv : Private)
    (id : NodeID) (evt : Event) (unseal_ : LogAPI.UnsealQ)
    (checkEpoch : LogAPI.CheckEpochQ) (merge : LogAPI.MergeQ) :
    Option (SeqNum × ViewValue) :=
  match evt with
  | .message msg sigs => pcall.commit unseal_ checkEpoch merge priv id msg sigs
  | _ => none

def commitCtx (pcall : PrivateCall Private) (priv : Private)
    (evt : Event) (tr : Transition Private Nonce) :
    Option (SeqNum × ViewValue) :=
  match tr.base with
  | .local_ dest ctx _ =>
    commitAt pcall priv dest evt ctx.unseal_ ctx.checkEpoch ctx.merge
  | .global _ => none

noncomputable def nextNodeLocal (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) (node : Node) : Node :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  match tr.base with
  | .local_ dest ctx l =>
    let res := commitCtx pcall st.extra.priv evt tr
    let done :=
      if res.isSome = true then node.done ∪ {res.get!.1}
      else node.done
    let proposed := AbstractLog.proposed pcall tr
    let ent :=
      match evt with
      | .message msg sigs =>
        pcall.entered ctx.unseal_ ctx.checkEpoch ctx.merge
            st.extra.priv dest msg sigs
      | _ => none
    let started : Set SeqNum :=
      if (match l with
          | .message _ _ msg _ =>
            tr.abs.started.isSome = true ∧ pcall.slotx msg = tr.abs.started
          | _ => False) ∧
          ent.isSome = true ∧ ent.get!.1 = tr.abs.started.get! then
        {tr.abs.started.get!}
      else
        ∅
    let entered := node.entered ∪ {p | p ∈ tr.abs.entered ∧
      ((p.1 ∈ proposed ∧ p.2 = ctx.epoch) ∨
       (ent.isSome = true ∧ (ent.get!.1, ent.get!.2.1) = p))}
    let ret := AbstractLog.retired pcall st.time tr
    let all : Bool := match l with | .timeout _ => true | _ => false
    let voted : Set SeqNum := {n | ∃ f, f ∈ node.flags ∧ f.1 = n}
    { node with
      done := {n | n ∈ done ∧ (n ∉ ret ∨ (all = false ∧ n ∈ tr.abs.kdone))},
      active := {n | n ∈ node.active ∪ proposed ∪ started ∧
          (n ∉ ret ∨ (all = false ∧ n ∈ tr.abs.kactive))},
      flags := nextFlags tr dest node,
      entered := {p | p ∈ entered ∧
          (p.1 ∉ ret ∨ (all = false ∧ p ∈ tr.abs.kentered))},
      retired := node.retired ∪
          {n | n ∈ ret ∧ ((all = true ∧ n ∈ voted) ∨ n ∈ tr.abs.retired)} }
  | .global _ => node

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

def Retiring (pcall : PrivateCall Private) (time : Time)
    (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ _ _ _ => retired pcall time tr ≠ ∅
  | .global _ => False

def CertxMonotonic (pcall : PrivateCall Private) (priv priv' : Private) :
    Prop :=
  ∀ (num : SeqNum) (e kind : Nat) (cert : ValueCertificate),
    (pcall.certx priv num e kind cert).isSome = true →
      pcall.certx priv' num e kind cert = pcall.certx priv num e kind cert

noncomputable def nextPriv (pcall : PrivateCall Private)
    (st : State Private) (tr : Transition Private Nonce) : Private :=
  if CertxMonotonic pcall st.extra.priv
    tr.abs.priv then tr.abs.priv else st.extra.priv

noncomputable def nextPfs (pcall : PrivateCall Private)
    (st : State Private) (tr : Transition Private Nonce) :
    Set (SeqNum × Nat × ViewProof × ViewValue) :=
  let kept := if Retiring pcall st.time tr then
      {p | p ∈ st.extra.pfs ∧ p ∈ tr.abs.pfs}
    else st.extra.pfs
  kept ∪ {p | p ∈ tr.abs.pfs ∧ ValidContextPfAt pcall st.extra.priv tr p}

noncomputable def nextProps (pcall : PrivateCall Private)
    (st : State Private) (tr : Transition Private Nonce) :
    Set (SeqNum × Nat × ViewValue) :=
  let kept := if Retiring pcall st.time tr then
      {p | p ∈ st.extra.props ∧ p ∈ tr.abs.props}
    else st.extra.props
  kept ∪ {p | p ∈ tr.abs.props ∧ PropAdmitted pcall st.extra.priv tr p}

noncomputable def nextLog (pcall : PrivateCall Private) (st : State Private)
    (tr : Transition Private Nonce) : SeqNum → Option ViewValue :=
  let d := tr.abs.decision
  if d.isSome = true ∧ ¬ (st.extra.log d.get!.1).isSome = true ∧
      pcall.certified (nextPriv pcall st tr) d.get!.1 d.get!.2.1 =
        some d.get!.2.2 ∧
      (d.get!.2.2.isSome = true → d.get!.2.2.get! ∈ propVals (nextProps pcall st tr))
  then
    Dafny.IMap.update st.extra.log d.get!.1 d.get!.2.2
  else
    st.extra.log

def ProposeAt (pcall : PrivateCall Private)
    (tr : Transition Private Nonce) (num : SeqNum) (e : Nat) : Prop :=
  match tr.base with
  | .local_ _ ctx _ =>
    num ∈ proposed pcall tr ∧
    ctx.epoch = e
  | .global _ => False

def HonestProposeAt (pcall : PrivateCall Private) (st : State Private)
    (tr : Transition Private Nonce) (num : SeqNum) (e : Nat) : Prop :=
  ProposeAt pcall tr num e ∧
  (match tr.base with
   | .local_ dest _ _ => dest = leaderOf st e
   | .global _ => False) ∧
  LeaderHonest st e

def PerturbAt (pcall : PrivateCall Private) (st : State Private)
    (tr : Transition Private Nonce) (num : SeqNum) (e : Nat) : Prop :=
  match tr.base with
  | .local_ _ ctx l =>
    ¬ LeaderHonest st e ∨
    ProposeAt pcall tr num e ∨
    (match l with
     | .message _ _ msg _ =>
       pcall.slotx msg = some num ∧ (st.extra.sent (num, e)).isSome = true
     | _ => False) ∨
    num < ctx.low ∨
    LeaderRetired st num e
  | .global _ => False

def KeepsStable (pcall : PrivateCall Private) (st : State Private)
    (tr : Transition Private Nonce) (num : SeqNum) (e : Nat) : Prop :=
  (match tr.base with
   | .local_ _ ctx _ => ¬ ctx.stop e = true
   | .global _ => False) ∧
  (match tr.base with
   | .local_ _ ctx _ => ¬ num < ctx.low
   | .global _ => False) ∧
  (st.stable = true ∨ ¬ PerturbAt pcall st tr num e)

def proposalValue (props : List LogAPI.Proposal) (num : SeqNum) : ViewValue :=
  if h : props.length = 0 then
    none
  else if (props[0]'(by omega)).1 = num then
    (props[0]'(by omega)).2.1
  else
    proposalValue (props.drop 1) num
termination_by props.length
decreasing_by simp; omega

noncomputable def nextSent (pcall : PrivateCall Private)
    (st : State Private) (tr : Transition Private Nonce) (k : SeqNum × Nat) :
    Option ViewValue :=
  if ((st.extra.sent k).isSome = true ∧ (¬ (Retires pcall st.time tr k.1 ∧
            (match tr.base with
             | .local_ dest _ _ => dest = leaderOf st k.2
             | .global _ => False)) ∨
         (tr.abs.sent k).isSome = true)) ∨
      (HonestProposeAt pcall st tr k.1 k.2 ∧
          ¬ Retires pcall st.time tr k.1) then
    some
      (if (st.extra.sent k).isSome = true then
        (st.extra.sent k).get!
      else
        match tr.base with
        | .local_ _ ctx _ => proposalValue (ctx.proposals ()) k.1
        | .global _ => none)
  else
    none

def nextUnstable (pcall : PrivateCall Private) (st : State Private)
    (tr : Transition Private Nonce) : Set (SeqNum × Nat) :=
  {k | (k ∈ st.extra.unstable ∨ ¬ KeepsStable pcall st tr k.1 k.2) ∧
    k ∈ tr.abs.unstable}

def ValidAcquire (d time delay : Time) : Prop :=
  time ≤ d + 1 ∧
  d ≤ time + delay + delay + delay + delay + delay + 6

def AllCommittedAfter
    (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce)
    (num : SeqNum) : Prop :=
  ∀ id node, HonestNode st.nodes id node → num ∈
      (match tr.base with
       | .local_ dest _ _ =>
         if id = dest then (nextNodeLocal pcall crypto codec st tr node).done
         else node.done
       | .global _ => node.done)

noncomputable def nextDeadlineAt
    (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce)
    (k : SeqNum × Nat) : Option Time :=
  let w := if (tr.abs.deadlines k).isSome = true then some (tr.abs.deadlines k).get! else none
  if Retires pcall st.time tr k.1 then
    (if w.isSome = true ∧ (if (st.extra.deadlines k).isSome = true
         then (w.get! = (st.extra.deadlines k).get! ∨
               (st.time ≤ w.get! ∧ w.get! ≤ (st.extra.deadlines k).get!))
         else ValidAcquire w.get! st.time st.delay)
     then w else none)
  else if AllCommittedAfter pcall crypto codec st tr k.1 ∨
      k ∈ nextUnstable pcall st tr then
    w
  else if (st.extra.deadlines k).isSome = true ∧
        (st.extra.sent k).isSome = true then
    let d := (st.extra.deadlines k).get!
    some (if w.isSome = true ∧ st.time ≤ w.get! ∧ w.get! ≤ d then w.get! else d)
  else if HonestProposeAt pcall st tr k.1 k.2 ∧
        ¬ (st.extra.sent k).isSome = true ∧
      st.stable = true then
    some (if w.isSome = true ∧ ValidAcquire w.get! st.time
        st.delay then w.get! else st.time)
  else if ¬ (st.extra.sent k).isSome = true ∧
        ¬ HonestProposeAt pcall st tr k.1 k.2 then
    (if w.isSome = true ∧ (st.extra.deadlines k).isSome = true ∧
        w.get! = (st.extra.deadlines k).get! then w else none)
  else
    w

noncomputable def nextDeadlines
    (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce)
    (k : SeqNum × Nat) : Option Time :=
  if (nextDeadlineAt pcall crypto codec st tr k).isSome = true then
    some (nextDeadlineAt pcall crypto codec st tr k).get!
  else
    none

noncomputable def nextExtra (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) : ExtraState Private :=
  { st.extra with
    sent := nextSent pcall st tr,
    unstable := nextUnstable pcall st tr,
    deadlines := nextDeadlines pcall crypto codec st tr,
    priv := nextPriv pcall st tr,
    log := nextLog pcall st tr,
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
    (st : State Private) (id : NodeID) (evt : Event) (nowCommit : Option
        (SeqNum × ViewValue))
    (unseal_ : LogAPI.UnsealQ) (checkEpoch : LogAPI.CheckEpochQ)
    (merge : LogAPI.MergeQ) : Prop :=
  let res := commitAt pcall st.extra.priv id evt unseal_ checkEpoch merge
  let retiredAt : Prop := ∃ node : Node, HonestNode st.nodes id node ∧
    (match evt with
     | .message msg _ =>
       (pcall.slotx msg).isSome = true ∧ (pcall.slotx msg).get! ∈ node.retired
     | _ => False)
  (nowCommit.isSome = true →
    match evt with
    | .message msg _ => pcall.slotx msg = some nowCommit.get!.1
    | _ => False) ∧
  (¬ retiredAt → (nowCommit.isSome = true → res = nowCommit ∧
      match evt with
      | .message msg _ => (codec.dec msg).isSome = true
      | _ => False) ∧
    (nowCommit.isSome = true ∧ nowCommit.get!.2.isSome = true →
      nowCommit.get!.2.get! ∈ st.extra.vals) ∧
    (nowCommit.isSome = true → (st.extra.log nowCommit.get!.1).isSome = true ∧
      nowCommit.get!.2 = (st.extra.log nowCommit.get!.1).get!) ∧
    (∀ node, HonestNode st.nodes id node → res.isSome = true ∧
        res.get!.1 ∉ node.done
      →
      nowCommit.isSome = true))

def DoneInLog (st : State Private) (id : NodeID) : Prop :=
  ∀ node, HonestNode st.nodes id node →
    ∀ num, num ∈ node.done → (st.extra.log num).isSome = true

def LogIsRequest (st : State Private) : Prop :=
  ∀ num, (st.extra.log num).isSome = true ∧
    (st.extra.log num).get!.isSome = true →
    (st.extra.log num).get!.get! ∈ st.extra.vals

def CertifiedIsLog (pcall : PrivateCall Private) (st : State Private) : Prop :=
  (∀ (num : SeqNum) (w : Nat) (v : ViewValue),
    pcall.certified st.extra.priv num w = some v →
      (st.extra.log num).isSome = true ∧
      v = (st.extra.log num).get! ∧
      (v.isSome = true → v.get! ∈ st.extra.vals))

def CheckCertSecure (pcall : PrivateCall Private) (st : State Private)
    (checkCert : SeqNum → Nat → Nat → ValueCertificate →
      RuntimeLibrary.FutureOption ViewValue) : Prop :=
  ∀ (num : SeqNum) (e kind : Nat) (cert : ValueCertificate),
    (checkCert num e kind cert ()).isSome = true →
      let v := (checkCert num e kind cert ()).get!
      (kind = 1 → pcall.certified st.extra.priv num e = some v) ∧
      (v.isSome = true → v.get! ∈ st.extra.vals) ∧
      (∀ (h : NodeID) (node : Node) (y : ViewValue),
        HonestNode st.nodes h node → (num, e, y) ∈ node.flags → y = v) ∧
      (NoneRetired st num → ∃ pf : ViewProof, (num, e, pf, v) ∈ st.extra.pfs) ∧
      (num, e, v) ∈ st.extra.props

def FlagsProposed (st : State Private) : Prop :=
  ∀ (h : NodeID) (node : Node) (f : SeqNum × Nat × ViewValue),
    HonestNode st.nodes h node → f ∈ node.flags → f ∈ st.extra.props

noncomputable def flaggedAt (st : State Private) (num : SeqNum) (w : Nat)
    (x : ViewValue) : Partition.T :=
  Dafny.Seq.gen st.nodes.length (fun i : Fin st.nodes.length =>
    st.nodes[i].isSome && decide ((num, w, x) ∈ st.nodes[i].get!.flags))

def LogFlagged (st : State Private) : Prop :=
  ∀ num : SeqNum, (st.extra.log num).isSome = true →
    ∃ w : Nat, Quorum.majority (Partition.count (seqHonest st.nodes))
      (Partition.count (flaggedAt st num w (st.extra.log num).get!)) = true

def FlagsSent (st : State Private) : Prop :=
  ∀ (h : NodeID) (node : Node) (f : SeqNum × Nat × ViewValue),
    HonestNode st.nodes h node → f ∈ node.flags ∧
        LeaderHonest st f.2.1 ∧ ¬ LeaderRetired st f.1 f.2.1 →
      (st.extra.sent (f.1, f.2.1)).isSome = true ∧
        (st.extra.sent (f.1, f.2.1)).get! = f.2.2

def FlagsHeld (st : State Private) : Prop :=
  ∀ (h : NodeID) (node : Node) (f : SeqNum × Nat × ViewValue),
    HonestNode st.nodes h node → f ∈ node.flags ∧ NoneRetired st f.1 →
      ∃ pf : ViewProof, (f.1, f.2.1, pf, f.2.2) ∈ st.extra.pfs

def Covered (s : List SummaryCodec.Entry) (f : SeqNum × Nat × ViewValue) :
      Prop :=
  ∃ i : Nat, i < s.length ∧ s[i]!.slot = f.1 ∧ f.2.1 ≤ s[i]!.epoch

def SummaryCoversFlags (node : Node) (summary : SeqNum → SeqNum → Nat →
      List SummaryCodec.Entry) : Prop :=
  ∀ (lo hi : SeqNum) (bound : Nat) (f : SeqNum × Nat × ViewValue),
    f ∈ node.flags ∧ (lo ≤ f.1 ∧ f.1 ≤ hi) ∧ f.2.1 ≤ bound ∧
      f.1 ∉ node.retired → Covered (summary lo hi bound) f

def SummaryChecks (pcall : PrivateCall Private) (st : State Private)
    (summary : SeqNum → SeqNum → Nat → List SummaryCodec.Entry) : Prop :=
  ∀ (lo hi : SeqNum) (bound : Nat) (i : Nat),
    i < (summary lo hi bound).length → (summary lo hi bound)[i]!.epoch ≤ bound ∧
      (lo ≤ (summary lo hi bound)[i]!.slot ∧
          (summary lo hi bound)[i]!.slot ≤ hi) ∧
      (pcall.certx st.extra.priv (summary lo hi bound)[i]!.slot
        (summary lo hi bound)[i]!.epoch (summary lo hi bound)[i]!.kind
        (summary lo hi bound)[i]!.cert).isSome = true

def CommitCertMonotone (commitCert : SeqNum → Nat →
      Option (Nat × ValueCertificate)) : Prop :=
  ∀ (num : SeqNum) (b b' : Nat),
    b ≤ b' ∧ (commitCert num b).isSome = true →
      (commitCert num b').isSome = true

def CommitCertChecks (pcall : PrivateCall Private) (st : State Private)
    (commitCert : SeqNum → Nat → Option (Nat × ValueCertificate)) : Prop :=
  ∀ (num : SeqNum) (b : Nat), (commitCert num b).isSome =
    true → (commitCert num b).get!.1 ≤ b ∧
    (pcall.certx st.extra.priv num (commitCert num b).get!.1 1
      (commitCert num b).get!.2).isSome = true

def SentIsCertified (pcall : PrivateCall Private) (st : State Private) : Prop :=
  ∀ k, (st.extra.sent k).isSome = true ∧
    (pcall.certified st.extra.priv k.1 k.2).isSome = true →
    pcall.certified st.extra.priv k.1 k.2 = some (st.extra.sent k).get!

def CommitCertHeld (node : Node) (commitCert : SeqNum → Nat →
      Option (Nat × ValueCertificate)) : Prop :=
  ∀ num, num ∈ node.done → ∃ w : Nat, (num, w) ∈ node.entered ∧
    (commitCert num w).isSome = true

def SummaryEntered (node : Node)
    (summary : SeqNum → SeqNum → Nat → List SummaryCodec.Entry) : Prop :=
  ∀ (lo hi : SeqNum) (bound : Nat) (i : Nat),
    i < (summary lo hi bound).length →
      ((summary lo hi bound)[i]!.slot, (summary lo hi bound)[i]!.epoch) ∈
        node.entered

def SummarySorted
    (summary : SeqNum → SeqNum → Nat → List SummaryCodec.Entry) : Prop :=
  ∀ (lo hi : SeqNum) (bound : Nat) (i : Nat),
    i + 1 < (summary lo hi bound).length →
      (summary lo hi bound)[i]!.slot < (summary lo hi bound)[i + 1]!.slot

def ChecksEquivalent (u : LogAPI.UnsealQ) (c : LogAPI.CheckEpochQ)
    (m : LogAPI.MergeQ)
    (u' : LogAPI.UnsealQ) (c' : LogAPI.CheckEpochQ) (m' : LogAPI.MergeQ) :
      Prop :=
  (∀ pf, u pf () = u' pf ()) ∧
  (∀ (e : Nat) pf, c e pf () = c' e pf ()) ∧
  (∀ (e : Nat) pf, m e pf = m' e pf)

def CommitCongruent (pcall : PrivateCall Private) (priv : Private)
    (id : NodeID) : Prop :=
  ∀ (u : LogAPI.UnsealQ) (c : LogAPI.CheckEpochQ) (m : LogAPI.MergeQ)
    (u' : LogAPI.UnsealQ) (c' : LogAPI.CheckEpochQ) (m' : LogAPI.MergeQ)
    (msg : Runtime.Message) (sigs : List Signature),
    ChecksEquivalent u c m u' c' m' → pcall.commit u c m priv id msg sigs =
        pcall.commit u' c' m' priv id msg sigs

def PrivateCallPinned (pcall : PrivateCall Private)
    (codec : Codec.Bytes (SeqNum × M)) (st : State Private)
    (id : NodeID) (evt : Event) (query : LogAPI.Query) : Prop :=
  CommitCongruent pcall st.extra.priv id ∧
  (∀ (u : LogAPI.UnsealQ) (c : LogAPI.CheckEpochQ) (m : LogAPI.MergeQ)
    (msg : Runtime.Message) (sigs : List Signature),
    (pcall.commit u c m st.extra.priv id msg sigs).isSome = true →
      pcall.slotx msg =
        some (pcall.commit u c m st.extra.priv id msg sigs).get!.1) ∧
  (∀ (num : SeqNum) (e kind : Nat) (cert : ValueCertificate),
    query.checkCert num e kind cert () =
      pcall.certx st.extra.priv num e kind cert) ∧
  (∀ (u : LogAPI.UnsealQ) (c : LogAPI.CheckEpochQ) (m : LogAPI.MergeQ)
    (num : SeqNum) (e : Nat) (pf : ViewProof),
    pcall.unseal_ st.extra.priv u c m num e pf = epochUnseal
        (fun (n0 : SeqNum) (e0 : Nat) (k : Nat) (cert : ValueCertificate) =>
          pcall.certx st.extra.priv n0 e0 k cert)
        u c m num e pf) ∧
  (∀ (u : LogAPI.UnsealQ) (c : LogAPI.CheckEpochQ) (m : LogAPI.MergeQ),
    query.nowEntered u c m =
      (match evt with
       | .message msg sigs => pcall.entered u c m st.extra.priv id msg sigs
       | _ => none)) ∧
  (∀ (u : LogAPI.UnsealQ) (c : LogAPI.CheckEpochQ) (m : LogAPI.MergeQ)
    (msg : Runtime.Message) (sigs : List Signature),
    (pcall.entered u c m st.extra.priv id msg sigs).isSome = true →
      let en := (pcall.entered u c m st.extra.priv id msg sigs).get!
      (pcall.unseal_ st.extra.priv u c m en.1 en.2.1 en.2.2).isSome = true) ∧
  (∀ msg : Runtime.Message, pcall.slotx msg = slotOf codec msg)

def QueryValid (pcall : PrivateCall Private)
    (codec : Codec.Bytes (SeqNum × M)) (st : State Private)
    (id : NodeID) (evt : Event) (query : LogAPI.Query) : Prop :=
  ifHonest st.nodes id (fun node =>
    PrivateCallPinned pcall codec st id evt query ∧
    (∀ f, f ∈ node.flags ∧ f.1 ∉ node.retired → f.1 ∈ node.active) ∧
    SummaryCoversFlags node query.summary ∧
    SummaryChecks pcall st query.summary ∧
    CommitCertMonotone query.commitCert ∧
    CommitCertChecks pcall st query.commitCert ∧
    (CommitCertHeld node query.commitCert ∧ SummaryEntered node query.summary ∧
      SummarySorted query.summary ∧ SentIsCertified pcall st) ∧
    (DoneInLog st id ∧ LogIsRequest st ∧ CertifiedIsLog pcall st ∧
      LogFlagged st ∧
      FlagsSent st ∧
      FlagsHeld st ∧
      FlagsProposed st ∧
      (∀ (h : NodeID) (n : Node) (f : SeqNum × Nat × ViewValue),
        HonestNode st.nodes h n → f ∈ n.flags ∧ f.1 ∉ n.retired →
          f.1 ∈ n.active) ∧
      CheckCertSecure pcall st query.checkCert ∧
      ∀ (unseal_ : LogAPI.UnsealQ) (checkEpoch : LogAPI.CheckEpochQ)
        (merge : LogAPI.MergeQ), NowCommitOkAt codec pcall st id evt
          (query.nowCommit unseal_ checkEpoch merge)
          unseal_ checkEpoch merge)) True

def QueryEquivalence (qy qy' : LogAPI.Query) : Prop :=
  (∀ u c m u' c' m', ChecksEquivalent u c m u' c' m' →
    qy.nowCommit u c m = qy'.nowCommit u' c' m') ∧
  (∀ (lo hi : SeqNum) (bound : Nat),
    qy.summary lo hi bound = qy'.summary lo hi bound) ∧
  (∀ (num : SeqNum) (bound : Nat),
    qy.commitCert num bound = qy'.commitCert num bound) ∧
  (∀ (num : SeqNum) (e kind : Nat) cert,
    qy.checkCert num e kind cert () = qy'.checkCert num e kind cert ()) ∧
  (∀ u c m u' c' m', ChecksEquivalent u c m u' c' m' →
    qy.nowEntered u c m = qy'.nowEntered u' c' m')

noncomputable def spec : Vertex (Codec.Bytes (SeqNum × M) → PrivateCall Private)
      Private ((SeqNum × M)) Nonce :=
  ProofBuilder.Vertex.build
    { Eqvqy := QueryEquivalence,
      Init := fun _ _ => Init,
      Tickp := TickOk,
      Qyp := fun _ codec pcall0 => QueryValid (pcall0 codec) codec,
      extra' := fun crypto codec pcall0 => nextBase (pcall0 codec) crypto codec,
      node' := fun crypto codec pcall0 => nextNode (pcall0 codec) crypto codec,
      Fair := fun crypto codec pcall0 => Fair (pcall0 codec) crypto codec }

def contextStep : (sig (Codec.Bytes (SeqNum × M) → PrivateCall Private) Private
      (SeqNum × M)).ContextStep Nonce :=
  some fun _ codec pcall0 => HonestContextStep (pcall0 codec)

noncomputable def proofSpec : ProofBuilder.Spec (sig (Codec.Bytes (SeqNum × M) →
      PrivateCall Private) Private (SeqNum × M)) Nonce :=
  ProofBuilder.Spec.build { vx := spec }

end AbstractLog
