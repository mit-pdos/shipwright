import Lib4.Pbft3.ParamsQuorum
import Lib4.Pbft3.EphemeralBroadcastAPI
import Framework.Pbftaux.Spec.SpecLibrary
import Framework.Link.Spec

open Runtime (NodeID Time Event Signature Future)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractEphemeralBroadcast

variable {Private T CNode Message Nonce Prefix : Type}

abbrev Parameters := EphemeralBroadcastAPI.PublicParameters

structure Node where
  vproof : Option (ViewProof × ViewValue × Option ValueCertificate)
  pcert : Option (ValueCertificate × ViewValue)
  ccert : Option (ValueCertificate × ViewValue)
  precv : Option (ViewValue × ViewProof)
  cvote : Option ViewValue
  retired : Bool
  deriving DecidableEq, Repr, Inhabited

structure ExtraState (Private : Type) where
  params : Parameters
  priv : Private
  send : Option (ViewValue × Option ViewProof)
  pstable : Bool
  deadline : Option Time

abbrev State (Private : Type) :=
    ProofBuilder.AbstractState (ExtraState Private) Node

def TickOkHelper (deadline : Option Time) (time : Time) : Prop :=
  deadline.isSome → time ≤ deadline.get!

def TickOk (st : State Private) : Prop :=
  TickOkHelper st.extra.deadline st.time

def InitNodes (nodes : List (Option Node)) : Prop :=
  ∀ (id : Nat) (node : Node), HonestNode nodes id node → node.vproof.isNone ∧
    node.pcert.isNone ∧
    node.ccert.isNone ∧
    node.precv.isNone ∧
    node.cvote.isNone ∧
    ¬ node.retired

abbrev seqHonest (nodes : List (Option T)) : Partition.T :=
  EnumeratedNetwork.honestNodes nodes

def leader (params : Parameters) (size : NodeID) : NodeID :=
  ProtocolDefinitions.leader params.leader0 size params.view

def AllDelivered (nodes : List (Option Node)) : Prop :=
  ∀ (id : Nat) (node : Node), HonestNode nodes id node → node.ccert.isSome

def Init (st : State Private) : Prop :=
  InitNodes st.nodes ∧
  0 < Partition.count (seqHonest st.nodes) ∧
  st.extra.send.isNone ∧
  st.extra.pstable ∧
  st.extra.deadline.isNone

structure ExtraTransition (Private : Type) where
  priv : Private
  msend : Bool
  prepare : Option ValueCertificate
  precv : Option (ViewValue × ViewProof)
  deadline : Option Time
  pstable : Bool
  send : Option (ViewValue × Option ViewProof)
  retired : Bool

abbrev Transition (Private Nonce : Type) :=
  AbstractNetwork.Transition EphemeralBroadcastAPI.Context Nonce
    (ExtraTransition Private)

def Retiring (time : Time) (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ _ ctx l =>
    ctx.retire () ∧ (match l with | .timeout t => t ≤ time | _ => True)
  | .global _ => False

def RetireOk (node : Node) (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ _ ctx _ => node.retired → ctx.retire ()
  | .global _ => True

def InterruptWakeTransitionOk (size : NodeID) (node : Node)
    (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx l =>
    (match l with | .interrupt => True | _ => False) ∧

    dest < size ∧
    node.vproof.isNone ∧

    ((match ctx.interrupt () with | .send _ _ _ => True | _ => False) ∨
      (match ctx.interrupt () with | .wake _ => True | _ => False))
  | .global _ => False

inductive Phase where
  | commit (cert : ValueCertificate) (val : ViewValue)
  | noop
  deriving DecidableEq, Repr, Inhabited

structure PrivateCall (Private : Type) where
  phase : EphemeralBroadcastAPI.CheckViewProofQ → Private → NodeID →
    Runtime.Message → List Signature → Phase
  pproof : PreprepareAPI.UnsealQ → Private → NodeID → Runtime.Message →
    List Signature → Option ViewProof
  vproof : PreprepareAPI.UnsealQ → Private → NodeID → Runtime.Message →
    List Signature → Option ViewProof
  certx : Private → ValueCertificate → Option ViewValue
  ccertx : Private → ValueCertificate → Option ViewValue

def CheckViewProof (pcall : PrivateCall Private)
    (unseal_ : PreprepareAPI.UnsealQ) (priv : Private)
    (node : Node) (id : NodeID) (evt : Event) : Prop :=
  match evt with
  | .message msg sigs =>
    (node.vproof.isNone →
      let vproof := pcall.vproof unseal_ priv id msg sigs
      vproof.isSome ∧
      (unseal_ vproof.get! ()).isSome)
  | _ => False

structure Summary where
  csend : Option ViewValue
  voted : Bool
  delivered : Bool
  deriving DecidableEq, Repr, Inhabited

structure StateProxy (Private : Type) where
  extra : ExtraState Private
  node : Node
  leaderok : Bool
  stable : Bool
  delay : Time
  time : Time
  size : NodeID
  xz : Summary

def MaliciousSendTransitionOk (priv : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : StateProxy Private)
    (tr : Transition Private Nonce) : Prop :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  match tr.base with
  | .local_ dest ctx l =>
    (match l with | .message _ _ _ _ => True | _ => False) ∧
    ¬ st.leaderok ∧

    st.extra.send.isNone ∧
    tr.abs.msend ∧
    ¬ ctx.checkTimedOut () ∧
    (match evt with
      | .message msg sigs =>
        let pproof := priv.pproof ctx.unseal_ st.extra.priv dest msg sigs
        pproof.isSome ∧
        (ctx.unseal_ pproof.get! ()).isSome
      | _ => False)
  | .global _ => False

def nodesCommitSends (nodes : List (Option Node)) : List (Option ViewValue) :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    if nodes[i].isSome then nodes[i].get!.cvote else none)

noncomputable def computeCommitSend (nodes : List (Option Node)) :
    Option ViewValue :=
  let honest := Partition.count (seqHonest nodes)
  let id :=
    SeqUtil.find (SpecLibrary.honestMajorities honest (nodesCommitSends nodes))
  ifHonest nodes id (·.cvote) none

def CommitReceiveTransitionOk (codec : Codec.Bytes Message)
    (unseal_ : PreprepareAPI.UnsealQ) (pcall : PrivateCall Private) (csend :
        Option ViewValue)
    (size : NodeID) (priv : Private)
    (node : Node) (id : NodeID) (evt : Event) : Prop :=
  let pfcheck := EphemeralBroadcastAPI.checkViewProof unseal_

  match evt with
  | .message msg sigs =>
    (codec.dec msg).isSome ∧
    csend.isSome ∧
    (match pcall.phase pfcheck priv id msg
        sigs with | .commit _ _ => True | _ => False) ∧
    (match pcall.phase pfcheck priv id msg sigs with
      | .commit _ val => val = csend.get!
      | .noop => False) ∧
    CheckViewProof pcall unseal_ priv node id evt ∧
    node.ccert.isNone
  | _ => False

def HonestSendTransitionOk (st : StateProxy Private)
    (tr : Transition Private Nonce) : Prop :=
  let leader := AbstractEphemeralBroadcast.leader st.extra.params st.size
  match tr.base with
  | .local_ dest ctx l =>
    (match l with | .interrupt => True | _ => False) ∧
    dest = leader ∧
    st.leaderok ∧
    st.extra.send.isNone ∧
    (match ctx.interrupt () with | .send _ _ _ => True | _ => False)
  | .global _ => False

def nextMessageViewProof (unseal_ : PreprepareAPI.UnsealQ)
    (checkTimedOut : Bool) (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)

    (st : StateProxy Private)

    (id : NodeID)
    (evt : Event) :
    Option (ViewProof × ViewValue × Option ValueCertificate) :=
  match evt with
  | .message msg sigs =>
    if (codec.dec msg).isSome ∧ st.node.vproof.isNone then
      let vproof := pcall.vproof unseal_ st.extra.priv id msg sigs
      let pproof := pcall.pproof unseal_ st.extra.priv id msg sigs
      if vproof.isSome ∧ (unseal_ vproof.get! ()).isSome then
        some (vproof.get!, (unseal_ vproof.get! ()).get!.1,
            (unseal_ vproof.get! ()).get!.2)
      else if pproof.isSome ∧ (unseal_ pproof.get! ()).isSome ∧
            ¬ checkTimedOut then
        some (pproof.get!, (unseal_ pproof.get! ()).get!.1,
            (unseal_ pproof.get! ()).get!.2)
      else
        st.node.vproof
    else
      st.node.vproof
  | _ => st.node.vproof

noncomputable def nextNodeViewProof (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)

    (st : StateProxy Private)

    (tr : Transition Private Nonce) :
    Option (ViewProof × ViewValue × Option ValueCertificate) :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  match tr.base with
  | .local_ dest ctx _ =>
    if (match evt with | .message _ _ => True | _ => False) then
      nextMessageViewProof ctx.unseal_ (ctx.checkTimedOut ()) pcall crypto
          codec st dest evt
    else if InterruptWakeTransitionOk st.size st.node tr then
      let ctrl := ctx.interrupt ()
      match ctrl with
      | .send val proof ocert => some (proof, val, ocert)
      | .wake proof =>
        let ores := ctx.unseal_ proof ()
        if ores.isSome then
          some (proof, ores.get!.1, ores.get!.2)
        else
          some (proof, none, none)
      | .noop =>
        st.node.vproof
    else
      st.node.vproof
  | .global _ => st.node.vproof

def ValidContextAt (node : Node) (unseal_ : PreprepareAPI.UnsealQ) : Prop :=
  node.vproof.isSome → (unseal_ node.vproof.get!.1 ()).isSome

def ValidContextNodes (nodes : List (Option Node))
    (unseal_ : PreprepareAPI.UnsealQ) : Prop :=
  ∀ (id : NodeID) (node : Node), HonestNode nodes id node →
    ValidContextAt node unseal_

def SomeVoted (nodes : List (Option Node)) : Prop :=
  ∃ (id : NodeID) (node : Node), HonestNode nodes id node ∧
    (node.cvote.isSome ∨ node.pcert.isSome)

noncomputable def summarize (nodes : List (Option Node))
    (unseal_ : PreprepareAPI.UnsealQ) : Summary :=
  { csend := computeCommitSend nodes,
    voted := decide (SomeVoted nodes),
    delivered := decide (AllDelivered nodes) }

noncomputable def proxy (unseal_ : PreprepareAPI.UnsealQ)
    (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : State Private) (node : Node) : StateProxy Private :=
  let leader := AbstractEphemeralBroadcast.leader st.extra.params
    st.nodes.length
  let leaderok :=
    decide (∃ n : Node, HonestNode st.nodes leader n ∧ ¬ n.retired)
  { extra := st.extra, node := node, leaderok := leaderok, stable := st.stable,
    delay := st.delay, time := st.time, size := st.nodes.length,
    xz := summarize st.nodes unseal_ }

def ValidContextExtra (extra : ExtraState Private)
    (unseal_ : PreprepareAPI.UnsealQ) : Prop :=
  extra.send.isSome ∧ extra.send.get!.2.isSome →
    (unseal_ extra.send.get!.2.get! ()).isSome ∧
    extra.send.get!.1 = (unseal_ extra.send.get!.2.get! ()).get!.1

noncomputable def nextNodeRule (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)

    (st : StateProxy Private)

    (tr : Transition Private Nonce) :
    Node :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base

  let vproof' := nextNodeViewProof pcall crypto codec st tr

  let precv' :=
    if st.node.precv.isSome then st.node.precv
    else if tr.abs.precv.isSome ∧
            (match tr.base with
              | .local_ _ ctx _ =>
                (ctx.unseal_ tr.abs.precv.get!.2 ()).isSome ∧
                (ctx.unseal_ tr.abs.precv.get!.2 ()).get!.1 =
                    tr.abs.precv.get!.1
              | .global _ => False)
         then tr.abs.precv
         else st.node.precv

  let rest : Node := { st.node with vproof := vproof', precv := precv' }

  if Retiring st.time tr then
    match tr.base with
    | .local_ dest _ _ =>
      { st.node with vproof := none, pcert := none, ccert :=
                      none, precv := none,
                     retired := st.node.retired || st.node.cvote.isSome ||
                                    (st.leaderok && decide
                                    (dest = AbstractEphemeralBroadcast.leader
                                    st.extra.params st.size)
                                    && st.extra.send.isSome)
                                || tr.abs.retired }
    | .global _ =>
      rest
  else
  match tr.base with
  | .local_ dest ctx _ =>
    if CommitReceiveTransitionOk codec ctx.unseal_ pcall st.xz.csend st.size
        st.extra.priv st.node dest evt then
      match evt with
      | .message msg sigs =>
        let phase :=
          pcall.phase (EphemeralBroadcastAPI.checkViewProof ctx.unseal_)
          st.extra.priv dest msg sigs
        match phase with
        | .commit pcert _ =>
          let cert := { pcert with view := st.extra.params.view }
          { st.node with vproof := vproof', precv := precv',
                         ccert := if st.extra.send.isSome then
                                    some (cert, st.extra.send.get!.1)
                                  else none }
        | .noop =>
          rest
      | _ =>
        rest
    else if
          (match evt with | .message msg _ => (codec.dec msg).isSome
                           | _ => False) ∧
        tr.abs.prepare.isSome ∧ st.extra.send.isSome ∧ st.node.pcert.isNone ∧
        vproof'.isSome then

      let pval := st.extra.send.get!.1

      let pcrt := { tr.abs.prepare.get! with view := st.extra.params.view }
      let pcert := if pcall.certx st.extra.priv pcrt = some pval then
          some (pcrt, pval)
        else st.node.pcert
      let cvote :=
          if pcert.isSome ∧ !ctx.checkTimedOut () then some pcert.get!.2
          else st.node.cvote
      { st.node with vproof := vproof', precv := precv', pcert := pcert,
                      cvote := cvote }

    else
      rest
  | .global _ => rest

noncomputable def nextNodeLocal (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : StateProxy Private) (tr : Transition Private Nonce) : Node :=
  nextNodeRule pcall crypto codec st tr

def nextSend (unseal_ : PreprepareAPI.UnsealQ) (send : Option
        (ViewValue × Option ViewProof))
    (hsend : Option (ViewValue × ViewProof))
    (msend : Option ViewValue) : Option (ViewValue × Option ViewProof) :=
  if send.isSome then
    send
  else if hsend.isSome then
    some (hsend.get!.1, some hsend.get!.2)
  else if msend.isSome then
    some (msend.get!, none)
  else
    send

def PerturbProtocolStable (st : StateProxy Private)
    (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ _ ctx l =>
    (¬ st.leaderok ∨
      ctx.retire () ∨
      ((match l with | .message _ _ _ _ => True | _ => False) ∧
        st.extra.send.isSome) ∨
      ((match l with | .interrupt => True | _ => False) ∧
        (match ctx.interrupt () with | .send _ _ _ => True | _ => False)))
  | .global _ => False

def NextProtocolStable (st : StateProxy Private)
    (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ _ ctx _ =>
    if st.extra.pstable ∧ ¬ ctx.checkTimedOut () ∧ ¬ Retiring st.time tr then
      st.stable ∨
      ¬ PerturbProtocolStable st tr ∨
      tr.abs.pstable
    else
      tr.abs.pstable
  | .global _ =>
    st.extra.pstable

def ValidAcquireDeadline (deadline' : Option Time) (time : Time)
    (delay : Time) : Prop :=
  deadline'.isSome ∧
  time ≤ deadline'.get! + 1 ∧
  deadline'.get! ≤ time + delay + delay + delay + delay + delay + 6

noncomputable def nextDeadline (deadline : Option Time)
    (deadline' : Option Time) (stable : Bool) (time : Time)
    (delay : Time) (delivered' : Bool) (pstable : Bool) (pstable' : Bool)
    (send : Option ViewValue) (newsend : Bool) : Option Time :=
  if delivered' then
    none
  else if send.isSome ∧ deadline.isSome ∧ pstable' then
    let time' :=
      if deadline'.isSome ∧ time ≤ deadline'.get! ∧
        deadline'.get! ≤ deadline.get! then
        deadline'.get!
      else deadline.get!
    some time'
  else if stable ∧ pstable' ∧ newsend then
    let time' :=
        if ValidAcquireDeadline deadline' time
        delay then deadline'.get! else time
    some time'
  else if send.isNone ∧ ¬ newsend then
    none
  else if deadline'.isSome then
    let time0 :=
        if ValidAcquireDeadline deadline' time
        delay then deadline'.get! else time
    let time' :=
        if deadline.isSome ∧ deadline.get! < time0 then deadline else some time0
    time'
  else
    deadline'

def CheckCertificateMonotonicAt (certx : Private → ValueCertificate →
        Option ViewValue) (priv : Private) (priv' : Private)
    (cert : ValueCertificate) : Prop :=
  (certx priv cert).isSome → certx priv cert = certx priv' cert

def CheckCertificateMonotonic (certx : Private → ValueCertificate →
        Option ViewValue) (priv : Private) (priv' : Private) : Prop :=
  ∀ cert, CheckCertificateMonotonicAt certx priv priv' cert

noncomputable def nextExtra (priv : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : StateProxy Private) (xz' : Summary) (tr : Transition Private Nonce) :
    ExtraState Private :=
  match tr.base with
  | .global _ => st.extra
  | .local_ dest ctx _ =>
    let _pfcheck := EphemeralBroadcastAPI.checkViewProof ctx.unseal_
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    let ctrl := ctx.interrupt ()
    let hsend :=
      if HonestSendTransitionOk st tr then
        (match ctrl with
          | .send val proof _ => some (val, proof)
          | _ => none)
      else none
    let msend :=
      if MaliciousSendTransitionOk priv crypto st tr then
        (match evt with
          | .message msg sigs =>
            some (ctx.unseal_
                (priv.pproof ctx.unseal_ st.extra.priv dest msg sigs).get!
                ()).get!.1
          | _ => none)
      else none
    let send :=
      if st.extra.send.isSome ∧ st.extra.send.get!.2.isSome then some
                                                                  st.extra.send.get!.1
      else none
    let leaderRetiring : Bool := decide (Retiring st.time tr) && st.leaderok &&
        decide
        (dest = AbstractEphemeralBroadcast.leader st.extra.params st.size)
    let send' :=
      if leaderRetiring then
        (if st.extra.send.isSome ∧ (st.xz.voted ∨ tr.abs.send =
                 some (st.extra.send.get!.1, none)) then
           some (st.extra.send.get!.1, none)
         else none)
      else
        nextSend ctx.unseal_ st.extra.send hsend msend
    let dsend := if st.leaderok then send else none
    let newsend := hsend.isSome
    let pstable' : Bool := decide (NextProtocolStable st tr)
    let priv :=
      if CheckCertificateMonotonic priv.certx st.extra.priv tr.abs.priv ∧
          CheckCertificateMonotonic priv.ccertx st.extra.priv tr.abs.priv then tr.abs.priv
      else st.extra.priv

    { st.extra with
      priv := priv,
      send := send',
      pstable := pstable',
      deadline := if Retiring st.time tr then
          (if ¬ leaderRetiring ∧ tr.abs.deadline.isSome ∧
              (if st.extra.deadline.isSome
               then (tr.abs.deadline = st.extra.deadline ∨
                     (st.time ≤ tr.abs.deadline.get! ∧
                       tr.abs.deadline.get! ≤ st.extra.deadline.get!))
               else ValidAcquireDeadline tr.abs.deadline st.time st.delay)
           then tr.abs.deadline else none)
        else nextDeadline st.extra.deadline tr.abs.deadline st.stable
              st.time st.delay
          xz'.delivered st.extra.pstable pstable' dsend newsend }

noncomputable def nextNodes (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) : List (Option Node) :=
  match tr.base with
  | .local_ dest ctx _ =>
    ifHonest st.nodes dest (fun node =>
      let _evt := EnumeratedNetwork.transitionEvent crypto tr.base
      st.nodes.set dest (some (nextNodeLocal pcall crypto codec
        (proxy ctx.unseal_ pcall crypto st node) tr))) st.nodes
  | .global _ => st.nodes

structure Task where
  dest : NodeID
  deriving DecidableEq, Repr, Inhabited

abbrev sig (PC Private M : Type) :
    ProofBuilder.Sig EphemeralBroadcastAPI.Parameters PC M where
  ExtraState := ExtraState Private
  ExtraTransition := ExtraTransition Private
  Node := Node
  Context := EphemeralBroadcastAPI.Context
  Query := EphemeralBroadcastAPI.Query
  Task := Task
  Pub := Parameters
  toPublic := (·.toPublicParameters)
  paramsOf := (·.params)

abbrev Vertex (PC Private Message Nonce : Type) :=
  ProofBuilder.Vertex (sig PC Private Message) Nonce

noncomputable def nextBase (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) : ExtraState Private :=
  match tr.base with
  | .global _ => st.extra
  | .local_ dest ctx _ =>
    ifHonest st.nodes dest (fun node =>
      let _evt := EnumeratedNetwork.transitionEvent crypto tr.base
      let nodes := nextNodes pcall crypto codec st tr
      let sp := proxy ctx.unseal_ pcall crypto st node
      nextExtra pcall crypto codec sp (summarize nodes ctx.unseal_) tr) st.extra

noncomputable def nextNode (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) (id : NodeID)
    (node : Node) : Node :=
  match tr.base with
  | .local_ dest ctx _ =>
    if id = dest then
      let _evt := EnumeratedNetwork.transitionEvent crypto tr.base
      nextNodeLocal pcall crypto codec
          (proxy ctx.unseal_ pcall crypto st node) tr
    else
      node
  | .global _ => node

def ContextStep (st : State Private) (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx _ =>
    ValidContextExtra st.extra ctx.unseal_ ∧
    ValidContextNodes st.nodes ctx.unseal_ ∧
    ∀ node : Node, HonestNode st.nodes dest node → RetireOk node tr
  | .global _ => True

def HonestContextStep (st : State Private) (tr : Transition Private Nonce) :
    Prop :=
  match tr.base with
  | .local_ dest _ _ =>
    (∃ node : Node, HonestNode st.nodes dest node) → ContextStep st tr
  | .global _ => True

def FairProxy (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (task : Task) (stable : Bool) (size : NodeID)
    (extra : ExtraState Private) (node : Node) (csend : Option ViewValue)
    (tr : Transition Private Nonce) (validLocal : Bool) : Prop :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  task.dest < size ∧
  node.ccert.isNone ∧
  ¬ node.retired ∧
  extra.send.isSome ∧
  extra.send.get!.2.isSome ∧
  extra.deadline.isSome ∧
  extra.pstable ∧
  stable ∧
  validLocal
  →
  match tr.base with
  | .local_ dest ctx l =>
    (match l with | .message _ _ _ _ => True | _ => False) ∧
    dest = task.dest ∧
    CommitReceiveTransitionOk codec ctx.unseal_ pcall csend size
        extra.priv node dest evt
  | .global _ => False

noncomputable def FairHelper (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (task : Task) (st : State Private) (tr : Transition Private Nonce) : Prop :=
  let validLocal : Bool := decide (match tr.base with
    | .local_ dest ctx _ =>
      ∀ node : Node, HonestNode st.nodes dest node →
        ¬ ctx.checkTimedOut () ∧ ¬ ctx.retire () ∧ ¬ node.retired
    | .global _ => True)
  ifHonest st.nodes task.dest (fun node =>
    let csend := computeCommitSend st.nodes
    FairProxy pcall crypto codec task st.stable st.nodes.length st.extra node
        csend tr validLocal)
    True

noncomputable def Fair (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (task : Task) (st : State Private) (tr : Transition Private Nonce) : Prop :=
  FairHelper pcall crypto codec task st tr

def NowEnterViewOkAt (unseal_ : PreprepareAPI.UnsealQ) (checkTimedOut : Bool)
    (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : StateProxy Private)
    (id : NodeID) (evt : Event) (nowEnterView : Option (ViewProof × ViewValue ×
      Option ValueCertificate)) : Prop :=
  let vproof := nextMessageViewProof unseal_ checkTimedOut pcall crypto
    codec st id evt
  (nowEnterView.isSome = (st.node.vproof.isNone &&
      (match evt with | .message _ _ => true | _ => false) && vproof.isSome)) ∧
  (nowEnterView.isSome → nowEnterView.get! = vproof.get!)

noncomputable def NowEnterViewOk (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (id : NodeID) (evt : Event)
    (node : Node) (check : PreprepareAPI.UnsealQ → Future →
      Option (ViewProof × ViewValue × Option ValueCertificate)) : Prop :=
  ∀ (unseal_ : PreprepareAPI.UnsealQ) (checkTimedOut : Future),
    let sp := proxy unseal_ pcall crypto st node
    NowEnterViewOkAt unseal_ (checkTimedOut ()) pcall crypto codec sp id evt
      (check unseal_ checkTimedOut)

def NowCommitOkAt (codec : Codec.Bytes Message) (pcall : PrivateCall Private)
    (st : StateProxy Private) (id : NodeID) (evt : Event)
    (nowCommit : Option ViewValue) (unseal_ : PreprepareAPI.UnsealQ) : Prop :=
  (nowCommit.isSome = true ↔
    CommitReceiveTransitionOk codec unseal_ pcall st.xz.csend st.size
      st.extra.priv st.node id evt) ∧
  (nowCommit.isSome → st.xz.csend.isSome ∧ nowCommit.get! = st.xz.csend.get! ∧
    st.extra.send.isSome ∧
    nowCommit.get! = st.extra.send.get!.1)

def CommitCertificateIsProposalAt (st : State Private) (id : NodeID) : Prop :=
  ∀ node : Node, HonestNode st.nodes id node → node.ccert.isSome →
    st.extra.send.isSome ∧
    node.ccert.get!.2 = st.extra.send.get!.1

def CommitCertificatesAreProposals (st : State Private) : Prop :=
  ∀ id : NodeID, CommitCertificateIsProposalAt st id

noncomputable def PhaseCommitAccepted (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (id : NodeID) (evt : Event) (node : Node) : Prop :=
  ∀ unseal_ : PreprepareAPI.UnsealQ,
    let sp := proxy unseal_ pcall crypto st node
    (match evt with
      | .message msg sigs =>
        (match pcall.phase (EphemeralBroadcastAPI.checkViewProof unseal_)
            st.extra.priv id msg sigs with
          | .commit _ _ => True
          | _ => False)
      | _ => False)
    → CommitReceiveTransitionOk codec unseal_ pcall sp.xz.csend sp.size
        st.extra.priv node id evt

noncomputable def NowCommitOk (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (id : NodeID) (evt : Event)
    (node : Node) (check : EphemeralBroadcastAPI.CheckViewProofQ →
        Option ViewValue) : Prop :=
  ∀ unseal_ : PreprepareAPI.UnsealQ,
    let sp := proxy unseal_ pcall crypto st node
    NowCommitOkAt codec pcall sp id evt
      (check (EphemeralBroadcastAPI.checkViewProof unseal_)) unseal_

def CheckCommitCertificateSecure (ex : ExtraState Private)
    (check : EphemeralBroadcastAPI.CheckCertificateQ) (send : Option ViewValue)
    (csend : Option ViewValue) : Prop :=
  ∀ cert, (check cert ()).isSome → cert.view = ex.params.view ∧
    check cert () = send ∧ csend = check cert ()

def CheckPrepareCertificateSecure (ex : ExtraState Private)
    (check : EphemeralBroadcastAPI.CheckCertificateQ)
    (send : Option ViewValue) : Prop :=
  ∀ cert, (check cert ()).isSome → cert.view = ex.params.view ∧
    check cert () = send

def CheckPrepareCertificateCorrect (certx : Private → ValueCertificate →
        Option ViewValue) (st : State Private) : Prop :=
  ∀ (id : NodeID) (node : Node), HonestNode st.nodes id node →
    node.pcert.isSome →
    certx st.extra.priv node.pcert.get!.1 = some node.pcert.get!.2

def CheckCommitCertificateCorrect (ccertx : Private → ValueCertificate →
      Option ViewValue) (st : State Private) : Prop :=
  ∀ (id : NodeID) (node : Node), HonestNode st.nodes id node →
    node.ccert.isSome →
    ccertx st.extra.priv node.ccert.get!.1 = some node.ccert.get!.2

def CheckPrepareCertificateLocalizes (priv : Private)
    (check : EphemeralBroadcastAPI.CheckCertificateQ)
    (certx : Private → ValueCertificate → Option ViewValue) : Prop :=
  ∀ cert, check cert () = certx priv cert

def CheckPrepareCertificateCurrentView (certx : Private → ValueCertificate →
        Option ViewValue) (priv : Private) (view : View) : Prop :=
  ∀ cert, (certx priv cert).isSome → cert.view = view

def UnsealEquivalenceAt (unseal_ : PreprepareAPI.UnsealQ)
    (unseal' : PreprepareAPI.UnsealQ) (pay : ViewProof) : Prop :=
  unseal_ pay () = unseal' pay ()

def UnsealEquivalence (unseal_ : PreprepareAPI.UnsealQ)
    (unseal' : PreprepareAPI.UnsealQ) : Prop :=
  ∀ pay, UnsealEquivalenceAt unseal_ unseal' pay

def PrivateCallViewProofEquivalence
    (vproof : PreprepareAPI.UnsealQ → Private → NodeID → Runtime.Message →
      List Signature → Option ViewProof) : Prop :=
  ∀ unseal_ unseal' priv id msg sigs, UnsealEquivalence unseal_ unseal' →
    vproof unseal_ priv id msg sigs = vproof unseal' priv id msg sigs

def CheckViewProofEquivalenceAt (check : EphemeralBroadcastAPI.CheckViewProofQ)
    (check' : EphemeralBroadcastAPI.CheckViewProofQ) (pf : ViewProof) : Prop :=
  check pf () = check' pf ()

def CheckViewProofEquivalence (check : EphemeralBroadcastAPI.CheckViewProofQ)
    (check' : EphemeralBroadcastAPI.CheckViewProofQ) : Prop :=
  ∀ pf, CheckViewProofEquivalenceAt check check' pf

def PrivateCallPhaseEquivalence
    (phase : EphemeralBroadcastAPI.CheckViewProofQ → Private → NodeID →
      Runtime.Message → List Signature → Phase) : Prop :=
  ∀ check check' priv id msg sigs, CheckViewProofEquivalence check check' →
    phase check priv id msg sigs = phase check' priv id msg sigs

def CvoteIsFlagAt (node : Node) : Prop :=
  ¬ node.retired → node.cvote.isSome → node.cvote = node.pcert.map (·.2)

def RetiredIsResetAt (node : Node) : Prop :=
  node.retired → node.vproof.isNone ∧ node.pcert.isNone ∧ node.ccert.isNone ∧
      node.precv.isNone

def NoneRetiredNodes (nodes : List (Option Node)) : Prop :=
  ∀ (id : NodeID) (node : Node), HonestNode nodes id node → ¬ node.retired

def RetirementOk (nodes : List (Option Node)) : Prop :=
  ∀ (id : NodeID) (node : Node), HonestNode nodes id node →
    CvoteIsFlagAt node ∧ RetiredIsResetAt node

def SendProofHeld (st : State Private) : Prop :=
  st.extra.send.isSome ∧ st.extra.send.get!.2.isNone →
    ∃ (id : NodeID) (node : Node), HonestNode st.nodes id node ∧
      node.precv.isSome ∧
      node.precv.get!.1 = st.extra.send.get!.1

def CheckPrepareCertificateDecodes (certx : Private → ValueCertificate →
        Option ViewValue)
    (priv : Private) (codec : Codec.Bytes Message) : Prop :=
  ∀ cert, (certx priv cert).isSome → (codec.dec cert.votedata).isSome

noncomputable def QueryValidHelper (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (id : NodeID) (evt : Event)
    (query : EphemeralBroadcastAPI.Query) : Prop :=
  let send := if st.extra.send.isSome then some st.extra.send.get!.1 else none
  (¬ (∃ node : Node, HonestNode st.nodes id node) →
                                                                           (query.getPrepareCertificate ()).isNone) ∧
  (∀ node : Node, HonestNode st.nodes id node →
    let res := node.pcert
    query.getPrepareCertificate () = res ∧
    (res.isSome → res.get!.1.view = st.extra.params.view) ∧
    (¬ node.retired →
      NowCommitOk pcall crypto codec st id evt node query.nowCommit) ∧
    PhaseCommitAccepted pcall crypto codec st id evt node ∧
    CommitCertificatesAreProposals st ∧
    (query.isCommitted () = node.ccert.isSome) ∧
    (query.getCommitCertificate () = node.ccert) ∧
    NowEnterViewOk pcall crypto codec st id evt node query.nowEnterView) ∧
  CheckPrepareCertificateSecure st.extra query.checkPrepareCertificate send ∧
  CheckCommitCertificateSecure st.extra query.checkCommitCertificate send
    (computeCommitSend st.nodes) ∧
  (NoneRetiredNodes st.nodes → SendProofHeld st) ∧
  RetirementOk st.nodes ∧
  CheckPrepareCertificateCorrect pcall.certx st ∧
  CheckCommitCertificateCorrect pcall.ccertx st ∧
  CheckPrepareCertificateLocalizes st.extra.priv
    query.checkPrepareCertificate pcall.certx ∧
  CheckPrepareCertificateLocalizes st.extra.priv
    query.checkCommitCertificate pcall.ccertx ∧
  CheckPrepareCertificateCurrentView pcall.certx st.extra.priv
    st.extra.params.view ∧
  PrivateCallViewProofEquivalence pcall.vproof ∧
  PrivateCallViewProofEquivalence pcall.pproof ∧
  PrivateCallPhaseEquivalence pcall.phase ∧
  CheckPrepareCertificateDecodes pcall.certx st.extra.priv codec

noncomputable def QueryValid (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (id : NodeID) (evt : Event)
    (query : EphemeralBroadcastAPI.Query) : Prop :=
  QueryValidHelper pcall crypto codec st id evt query

def FutureEquivalence (ok : Future) (ok' : Future) : Prop :=
  ok () = ok' ()

def NowEnterViewEquivalence (qy : EphemeralBroadcastAPI.Query)
    (qy' : EphemeralBroadcastAPI.Query) : Prop :=
  ∀ unseal_ unseal' ok ok',
    UnsealEquivalence unseal_ unseal' ∧ FutureEquivalence ok ok' →
      qy.nowEnterView unseal_ ok = qy'.nowEnterView unseal' ok'

def NowCommitEquivalence (qy : EphemeralBroadcastAPI.Query)
    (qy' : EphemeralBroadcastAPI.Query) : Prop :=
  ∀ pfcheck pfcheck', CheckViewProofEquivalence pfcheck pfcheck' →
      qy.nowCommit pfcheck = qy'.nowCommit pfcheck'

def QueryEquivalence (qy : EphemeralBroadcastAPI.Query)
    (qy' : EphemeralBroadcastAPI.Query) : Prop :=
  (qy.currentLeader () = qy'.currentLeader ()) ∧
  (qy.getPrepareCertificate () = qy'.getPrepareCertificate ()) ∧
  (∀ cert, qy.checkPrepareCertificate cert () =
      qy'.checkPrepareCertificate cert ()) ∧
  (∀ cert, qy.checkCommitCertificate cert () =
      qy'.checkCommitCertificate cert ()) ∧
  NowCommitEquivalence qy qy' ∧
  NowEnterViewEquivalence qy qy' ∧
  (qy.isCommitted () = qy'.isCommitted ()) ∧
  (qy.getCommitCertificate () = qy'.getCommitCertificate ())

noncomputable def spec :
    Vertex (Codec.Bytes Message → PrivateCall Private) Private Message Nonce :=
  ProofBuilder.Vertex.build
    { Eqvqy := QueryEquivalence,
      Init := fun _ _ => Init,
      Tickp := TickOk,
      Qyp := fun crypto codec pcall0 => QueryValid (pcall0 codec) crypto codec,
      extra' := fun crypto codec pcall0 => nextBase (pcall0 codec) crypto codec,
      node' := fun crypto codec pcall0 => nextNode (pcall0 codec) crypto codec,
      Fair := fun crypto codec pcall0 => Fair (pcall0 codec) crypto codec }

abbrev Route (Private Params CNode Message Nonce Prefix : Type) :=
  ProofBuilder.Route
  Params CNode (ExtraState Private) (ExtraTransition Private) Node Message
  EphemeralBroadcastAPI.Context Nonce Task Prefix

def Reachable (vv : Codec.Bytes Message → PrivateCall Private)
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members) (codec : Codec.Bytes Message)
    (params : List (Option EphemeralBroadcastAPI.Parameters))
    (rte : Route Private EphemeralBroadcastAPI.Parameters CNode
        Message Nonce Prefix)
    (prog : NetworkAbstraction.Program EphemeralBroadcastAPI.Parameters CNode
      Message EphemeralBroadcastAPI.Context)
    (iface : ProofBuilder.Interface CNode Message EphemeralBroadcastAPI.Query) :
      Prop :=
  ProofBuilder.ReducedConditions crypto addr codec params rte prog iface spec vv none

def contextStep : (sig (Codec.Bytes Message → PrivateCall Private) Private
      Message).ContextStep Nonce :=
  some fun _ _ _ => HonestContextStep

noncomputable def proofSpec : ProofBuilder.Spec
      (sig (Codec.Bytes Message → PrivateCall Private) Private Message) Nonce :=
  ProofBuilder.Spec.build { vx := spec }

end AbstractEphemeralBroadcast
