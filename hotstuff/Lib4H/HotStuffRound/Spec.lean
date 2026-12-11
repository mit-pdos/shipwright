import Lib4.Pbft3.ParamsQuorum
import Lib4H.HotStuff.HotStuffRoundAPI
import Framework.Pbftaux.Spec.SpecLibrary
import Framework.Link.Spec

open Runtime (NodeID Time Event Signature Future)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractHotStuffRound

variable {Private T CNode Message Nonce Prefix : Type}

abbrev Parameters := HotStuffRoundAPI.PublicParameters

structure Node where
  vproof : Option (ViewProof × ViewValue × Option ValueCertificate)
  pcert : Option (ValueCertificate × ViewValue × Bool)
  pccert : Option (ValueCertificate × ViewValue × Bool)
  ccert : Option (ValueCertificate × ViewValue)
  precv : Option (ViewValue × ViewProof)
  pvote : Option ViewValue
  pcvote : Option ViewValue
  cvote : Option ViewValue
  retired : Bool
  deriving DecidableEq, Repr, Inhabited

structure ExtraState (Private : Type) where
  params : Parameters
  priv : Private
  send : Option (ViewValue × Option ViewProof)
  ctxok : Bool
  pstable : Bool
  deadline : Option Time
  broken : Bool

abbrev State (Private : Type) :=
    ProofBuilder.AbstractState (ExtraState Private) Node

def TickOkHelper (deadline : Option Time) (time : Time) : Prop :=
  deadline.isSome → time ≤ deadline.get!

def TickOk (st : State Private) : Prop :=
  TickOkHelper st.extra.deadline st.time

def InitNodes (nodes : List (Option Node)) : Prop :=
  ∀ (id : Nat) (node : Node), HonestNode nodes id node → node.vproof.isNone ∧
    node.pcert.isNone ∧
    node.pccert.isNone ∧
    node.ccert.isNone ∧
    node.precv.isNone ∧
    node.pvote.isNone ∧
    node.pcvote.isNone ∧
    node.cvote.isNone ∧
    ¬ node.retired

abbrev seqHonest (nodes : List (Option T)) : Partition.T :=
  EnumeratedNetwork.honestNodes nodes

theorem seqHonest_spec (nodes : List (Option T)) :
    nodes.length = (seqHonest nodes).length :=
  EnumeratedNetwork.honestNodes_spec nodes

def leader (params : Parameters) (size : NodeID) : NodeID :=
  ProtocolDefinitions.leader params.leader0 size params.view

def AllDelivered (nodes : List (Option Node)) : Prop :=
  ∀ (id : Nat) (node : Node), HonestNode nodes id node → node.ccert.isSome

structure ExtraTransition (Private : Type) where
  priv : Private
  msend : Bool
  prepare : Option (ValueCertificate × ViewValue)
  precommit : Option (ValueCertificate × ViewValue)
  commit : Option (ValueCertificate × ViewValue)
  precv : Option (ViewValue × ViewProof)
  deadline : Option Time
  ctxok : Bool
  pstable : Bool
  send : Option (ViewValue × Option ViewProof)
  retired : Bool
  pvote : Option ViewValue
  pcvote : Option ViewValue
  cvote : Option ViewValue
  pcert : Option (ValueCertificate × ViewValue × Bool)
  pccert : Option (ValueCertificate × ViewValue × Bool)
  broken : Bool
  vproof : Option (ViewProof × ViewValue × Option ValueCertificate)

abbrev Transition (Private Nonce : Type) :=
  AbstractNetwork.Transition HotStuffRoundAPI.Context Nonce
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

def Broken (extra : ExtraState Private) (node : Node)
    (tr : Transition Private Nonce) : Prop :=
  extra.broken ∨
    ((match tr.base with | .local_ .. => True | .global _ => False) ∧
    ¬ RetireOk node tr)

def MayVoteOk (ctx : HotStuffRoundAPI.Context) (pay : ViewProof) : Prop :=
  ctx.mayVote pay = true ∧ ¬ ctx.stopped ()

def MayVoteSend (extra : ExtraState Private) (node : Node)
    (ctx : HotStuffRoundAPI.Context) : Prop :=
  extra.send.isSome ∧ extra.send.get!.2.isSome ∧ node.pvote.isNone ∧
      node.pccert.isNone ∧ node.ccert.isNone →
    ctx.mayVote extra.send.get!.2.get! = true

def StopOk (node : Node) (ctx : HotStuffRoundAPI.Context) : Prop :=
  ¬ ctx.stopped () ∨ node.ccert.isSome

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
  phase : HotStuffRoundAPI.CheckViewProofQ → Private → NodeID →
    Runtime.Message → List Signature → Phase
  pcphase : HotStuffRoundAPI.CheckViewProofQ → Private → NodeID →
    Runtime.Message → List Signature → Phase
  pphase : HotStuffRoundAPI.CheckViewProofQ → Private → NodeID →
    Runtime.Message → List Signature → Phase
  pproof : PreprepareAPI.UnsealQ → Private → NodeID → Runtime.Message →
    List Signature → Option ViewProof
  vproof : PreprepareAPI.UnsealQ → Private → NodeID → Runtime.Message →
    List Signature → Option ViewProof
  certx : Private → ValueCertificate → Option ViewValue
  pccertx : Private → ValueCertificate → Option ViewValue
  ccertx : Private → ValueCertificate → Option ViewValue

def InitPhasesExclusive (pcall : Codec.Bytes Message → PrivateCall Private) :
    Prop :=
  ∀ codec priv cert,
    ¬ (((pcall codec).certx priv cert).isSome = true ∧
        ((pcall codec).pccertx priv cert).isSome = true) ∧
    ¬ (((pcall codec).certx priv cert).isSome = true ∧
        ((pcall codec).ccertx priv cert).isSome = true) ∧
    ¬ (((pcall codec).pccertx priv cert).isSome = true ∧
        ((pcall codec).ccertx priv cert).isSome = true)

def Init (pcall : Codec.Bytes Message → PrivateCall Private)
    (st : State Private) : Prop :=
  InitNodes st.nodes ∧
  0 < Partition.count (seqHonest st.nodes) ∧
  st.extra.send.isNone ∧
  st.extra.pstable ∧
  st.extra.ctxok ∧
  st.extra.deadline.isNone ∧
  ¬ st.extra.broken ∧
  InitPhasesExclusive pcall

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
  validContext : Bool
  csend : Option ViewValue
  pcsend : Option ViewValue
  psend : Option ViewValue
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
    (match evt with
      | .message msg sigs =>
        let pproof := priv.pproof ctx.unseal_ st.extra.priv dest msg sigs
        pproof.isSome ∧
        (ctx.unseal_ pproof.get! ()).isSome ∧
        MayVoteOk ctx pproof.get!
      | _ => False)
  | .global _ => False

def nodesPrepareSends (nodes : List (Option Node)) : List (Option ViewValue) :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    if nodes[i].isSome then nodes[i].get!.pvote else none)

theorem nodesPrepareSends_spec (nodes : List (Option Node)) :
    nodes.length = (nodesPrepareSends nodes).length := by
  simp [nodesPrepareSends]

noncomputable def computePrepareSend (nodes : List (Option Node)) :
    Option ViewValue :=
  let honest := Partition.count (seqHonest nodes)
  let id :=
    SeqUtil.find (SpecLibrary.honestMajorities honest (nodesPrepareSends nodes))
  ifHonest nodes id (·.pvote) none

def nodesPrecommitSends (nodes : List (Option Node)) :
    List (Option ViewValue) :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    if nodes[i].isSome then nodes[i].get!.pcvote else none)

theorem nodesPrecommitSends_spec (nodes : List (Option Node)) :
    nodes.length = (nodesPrecommitSends nodes).length := by
  simp [nodesPrecommitSends]

noncomputable def computePrecommitSend (nodes : List (Option Node)) :
    Option ViewValue :=
  let honest := Partition.count (seqHonest nodes)
  let id := SeqUtil.find
    (SpecLibrary.honestMajorities honest (nodesPrecommitSends nodes))
  ifHonest nodes id (·.pcvote) none

def nodesCommitSends (nodes : List (Option Node)) : List (Option ViewValue) :=
  Dafny.Seq.gen nodes.length (fun i : Fin nodes.length =>
    if nodes[i].isSome then nodes[i].get!.cvote else none)

theorem nodesCommitSends_spec (nodes : List (Option Node)) :
    nodes.length = (nodesCommitSends nodes).length := by
  simp [nodesCommitSends]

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
  let pfcheck := HotStuffRoundAPI.checkViewProof unseal_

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

def PhaseReceiveOk (codec : Codec.Bytes Message)
    (phase : HotStuffRoundAPI.CheckViewProofQ → Private → NodeID →
      Runtime.Message → List Signature → Phase)
    (unseal_ : PreprepareAPI.UnsealQ) (vsend : Option ViewValue)
    (priv : Private) (held : Bool) (id : NodeID) (evt : Event) : Prop :=
  match evt with
  | .message msg sigs =>
    (codec.dec msg).isSome ∧ vsend.isSome ∧ ¬ held ∧
    (match phase (HotStuffRoundAPI.checkViewProof unseal_) priv id msg sigs with
      | .commit _ val => val = vsend.get!
      | .noop => False)
  | _ => False

def phaseCert (phase : HotStuffRoundAPI.CheckViewProofQ → Private → NodeID →
      Runtime.Message → List Signature → Phase)
    (unseal_ : PreprepareAPI.UnsealQ) (priv : Private) (id : NodeID)
    (evt : Event) : ValueCertificate × ViewValue :=
  match evt with
  | .message msg sigs =>
    match phase (HotStuffRoundAPI.checkViewProof unseal_) priv id msg sigs with
    | .commit cert val => (cert, val)
    | .noop => default
  | _ => default

def HonestSendTransitionOk (st : StateProxy Private)
    (tr : Transition Private Nonce) : Prop :=
  let leader := AbstractHotStuffRound.leader st.extra.params st.size
  match tr.base with
  | .local_ dest ctx l =>
    (match l with | .interrupt => True | _ => False) ∧
    dest = leader ∧
    st.leaderok ∧
    st.extra.send.isNone ∧
    (match ctx.interrupt () with | .send _ _ _ => True | _ => False)
  | .global _ => False

def nextMessageViewProof (unseal_ : PreprepareAPI.UnsealQ) (stopped : Bool)
    (pcall : PrivateCall Private)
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
      else if pproof.isSome ∧ (unseal_ pproof.get! ()).isSome ∧ ¬ stopped then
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
      nextMessageViewProof ctx.unseal_ (ctx.stopped ()) pcall crypto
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
    (node.cvote.isSome ∨ node.pcvote.isSome ∨ node.pcert.isSome ∨
      node.pccert.isSome)

noncomputable def summarize (nodes : List (Option Node))
    (unseal_ : PreprepareAPI.UnsealQ) : Summary :=
  { validContext := decide (ValidContextNodes nodes unseal_),
    csend := computeCommitSend nodes,
    pcsend := computePrecommitSend nodes,
    psend := computePrepareSend nodes,
    voted := decide (SomeVoted nodes),
    delivered := decide (AllDelivered nodes) }

noncomputable def proxy (unseal_ : PreprepareAPI.UnsealQ)
    (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : State Private) (node : Node) : StateProxy Private :=
  let leader := AbstractHotStuffRound.leader st.extra.params st.nodes.length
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

def PrecvAdopted (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (st : StateProxy Private)
    (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx l =>
    (match l with
      | .message _ src msg ps =>
        pcall.pproof ctx.unseal_ st.extra.priv dest msg
            (EnumeratedNetwork.signMessages crypto ps src) =
            some tr.abs.precv.get!.2
      | _ => False) ∧
    (ctx.unseal_ tr.abs.precv.get!.2 ()).isSome ∧
    (ctx.unseal_ tr.abs.precv.get!.2 ()).get!.1 = tr.abs.precv.get!.1
  | .global _ => False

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
              | .local_ dest ctx l =>
                (match l with
                  | .message _ src msg ps =>
                    pcall.pproof ctx.unseal_ st.extra.priv dest msg
                        (EnumeratedNetwork.signMessages crypto ps src) =
                        some tr.abs.precv.get!.2
                  | _ => False) ∧
                (ctx.unseal_ tr.abs.precv.get!.2 ()).isSome ∧
                (ctx.unseal_ tr.abs.precv.get!.2 ()).get!.1 = tr.abs.precv.get!.1
              | .global _ => False)
         then tr.abs.precv
         else st.node.precv

  let pvote' :=
    match tr.base with
    | .local_ _ ctx _ =>
      if st.node.pvote.isNone ∧ st.node.precv.isNone ∧ precv'.isSome ∧
          MayVoteOk ctx precv'.get!.2 ∧ vproof'.isSome then
        some precv'.get!.1
      else st.node.pvote
    | .global _ => st.node.pvote

  let ctxstep : Bool := decide (match tr.base with
    | .local_ _ ctx _ =>
      ValidContextExtra st.extra ctx.unseal_ ∧ st.xz.validContext ∧
          RetireOk st.node tr
    | .global _ => True)
  let ctxok' : Bool := (st.extra.ctxok && ctxstep) || tr.abs.ctxok
  let ctxok : Bool := st.extra.ctxok && ctxok'

  let rest : Node :=
    { st.node with vproof := vproof', precv := precv', pvote := pvote',
                   pccert := if ctxok then st.node.pccert else tr.abs.pccert,
                   cvote := if ctxok then st.node.cvote else tr.abs.cvote,
                   ccert := if ctxok then st.node.ccert else tr.abs.commit }

  if Retiring st.time tr then
    match tr.base with
    | .local_ dest _ _ =>
      { st.node with vproof := none, pcert := none, pccert := none,
                     ccert := none, precv := none,
                     retired := st.node.retired || st.node.pvote.isSome ||
                                    st.node.pcvote.isSome ||
                                    st.node.cvote.isSome ||
                                    (st.leaderok && decide
                                    (dest = AbstractHotStuffRound.leader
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
        let phase := pcall.phase (HotStuffRoundAPI.checkViewProof ctx.unseal_)
          st.extra.priv dest msg sigs
        match phase with
        | .commit pcert _ =>
          let cert := { pcert with view := st.extra.params.view }
          { st.node with vproof := vproof', precv := precv', pvote := pvote',
                         pccert := if ctxok then st.node.pccert
                                   else tr.abs.pccert,
                         cvote := if ctxok then st.node.cvote
                                  else tr.abs.cvote,
                         ccert := if ctxok then
                                    (if st.extra.send.isSome then
                                       some (cert, st.extra.send.get!.1)
                                     else none)
                                  else tr.abs.commit }
        | .noop =>
          rest
      | _ =>
        rest
    else if
        PhaseReceiveOk codec pcall.pcphase ctx.unseal_ st.xz.pcsend
          st.extra.priv st.node.pccert.isSome dest evt ∧
        st.extra.send.isSome ∧ vproof'.isSome ∧ ctxok then
      let rcv := phaseCert pcall.pcphase ctx.unseal_ st.extra.priv dest evt
      let pval := if st.extra.ctxok then st.extra.send.get!.1 else rcv.2
      let pcrt := { rcv.1 with view := st.extra.params.view }
      let pccert := if pcall.pccertx st.extra.priv pcrt = some pval then
          some (pcrt, pval, !ctx.stopped ())
        else st.node.pccert
      let cvote :=
          if pccert.isSome ∧
          pccert.get!.2.2 then some pccert.get!.2.1 else st.node.cvote
      { st.node with vproof := vproof', precv := precv', pvote := pvote',
                     pccert := if ctxok then pccert else tr.abs.pccert,
                     cvote := if ctxok then cvote else tr.abs.cvote,
                     ccert := if ctxok then st.node.ccert else tr.abs.commit }
    else if
        PhaseReceiveOk codec pcall.pphase ctx.unseal_ st.xz.psend
          st.extra.priv st.node.pcert.isSome dest evt ∧
        st.extra.send.isSome ∧ vproof'.isSome then
      let rcv := phaseCert pcall.pphase ctx.unseal_ st.extra.priv dest evt
      let pval := if st.extra.ctxok then st.extra.send.get!.1 else rcv.2
      let pcrt := { rcv.1 with view := st.extra.params.view }
      let pcert := if pcall.certx st.extra.priv pcrt = some pval then
          some (pcrt, pval, !ctx.stopped ())
        else st.node.pcert
      let pcvote :=
          if pcert.isSome ∧
          pcert.get!.2.2 then some pcert.get!.2.1 else st.node.pcvote
      { st.node with vproof := vproof', precv := precv', pvote := pvote',
                     pcert := pcert, pcvote := pcvote,
                     pccert := if ctxok then st.node.pccert else tr.abs.pccert,
                     cvote := if ctxok then st.node.cvote else tr.abs.cvote,
                     ccert := if ctxok then st.node.ccert else tr.abs.commit }
    else
      rest
  | .global _ => rest

noncomputable def nextNodeLocal (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : StateProxy Private) (tr : Transition Private Nonce) : Node :=
  let node' := nextNodeRule pcall crypto codec st tr
  if ¬ Broken st.extra st.node tr then node'
  else { node' with pcert := tr.abs.pcert, pccert := tr.abs.pccert,
                    ccert := tr.abs.commit, pvote := tr.abs.pvote,
                    pcvote := tr.abs.pcvote, cvote := tr.abs.cvote,
                    retired := tr.abs.retired, vproof := tr.abs.vproof }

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

def Engaged (n' : Node) : Prop :=
  n'.precv.isSome = true ∨ n'.pcert.isSome = true ∨ n'.pccert.isSome = true

def PerturbProtocolStable (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : StateProxy Private)
    (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx l =>
    (¬ st.leaderok ∨ ctx.retire () ∨
      ((match l with | .message _ _ _ _ => True | _ => False) ∧
        st.extra.send.isSome) ∨
      ((match l with | .interrupt => True | _ => False) ∧
        (match ctx.interrupt () with | .send _ _ _ => True | _ => False)) ∨
      ((match l with | .message _ _ _ _ => True | _ => False) ∧
        dest = leader st.extra.params st.size ∧
        (Engaged (nextNodeLocal pcall crypto codec st tr) ∨
          (nextNodeLocal pcall crypto codec st tr).ccert.isSome = true)))
  | .global _ => False

def NextProtocolStable (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : StateProxy Private)
    (tr : Transition Private Nonce) (ctxgood : Bool) : Prop :=
  match tr.base with
  | .local_ _ ctx _ =>
    if st.extra.pstable ∧ ctxgood ∧
        (Engaged (nextNodeLocal pcall crypto codec st tr) →
          StopOk st.node ctx ∧ MayVoteSend st.extra st.node ctx) ∧
        ¬ Retiring st.time tr then
      st.stable ∨
      ¬ PerturbProtocolStable pcall crypto codec st tr ∨
      tr.abs.pstable
    else
      tr.abs.pstable
  | .global _ =>
    st.extra.pstable

def ValidAcquireDeadline (deadline' : Option Time) (time : Time)
    (delay : Time) : Prop :=
  deadline'.isSome ∧
  time ≤ deadline'.get! + 1 ∧
  deadline'.get! ≤ time + delay + 3 * (3 * delay + 4)

noncomputable def nextDeadline (deadline : Option Time)
    (deadline' : Option Time) (stable : Bool) (time : Time)
    (delay : Time) (delivered' : Bool)
    (ctxgood : Bool) (pstable : Bool) (pstable' : Bool)
    (send : Option ViewValue) (newsend : Bool) : Option Time :=
  if delivered' then
    none
  else if send.isSome ∧ deadline.isSome ∧ pstable' ∧ ctxgood then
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
    let ctxstep : Bool :=
      decide (ValidContextExtra st.extra ctx.unseal_ ∧ st.xz.validContext ∧
          RetireOk st.node tr)
    let ctxok : Bool := (st.extra.ctxok && ctxstep) || tr.abs.ctxok
    let ctxgood : Bool := st.extra.ctxok && ctxstep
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
      if st.extra.send.isSome ∧ st.extra.send.get!.2.isSome then
        some st.extra.send.get!.1
      else none
    let leaderRetiring : Bool := decide (Retiring st.time tr) && st.leaderok &&
        decide
        (dest = AbstractHotStuffRound.leader st.extra.params st.size)
    let send' :=
      if leaderRetiring then
        (if !ctxgood then tr.abs.send
         else if st.extra.send.isSome ∧
             (st.xz.voted ∨ tr.abs.send =
                 some (st.extra.send.get!.1, none)) then
           some (st.extra.send.get!.1, none)
         else none)
      else
        nextSend ctx.unseal_ st.extra.send hsend msend
    let dsend := if st.leaderok then send else none
    let newsend := hsend.isSome
    let pstable' : Bool := decide (NextProtocolStable priv crypto codec st tr ctxgood)
    let priv :=
      if CheckCertificateMonotonic priv.certx st.extra.priv tr.abs.priv ∧
          CheckCertificateMonotonic priv.pccertx st.extra.priv tr.abs.priv ∧
          CheckCertificateMonotonic priv.ccertx st.extra.priv tr.abs.priv then
        tr.abs.priv
      else st.extra.priv

    { st.extra with
      priv := priv,
      send := if Broken st.extra st.node tr then tr.abs.send else send',
      broken := decide (Broken st.extra st.node tr) && tr.abs.broken,
      ctxok := ctxok,
      pstable := pstable',
      deadline := if !ctxgood then tr.abs.deadline
        else if Retiring st.time tr then
          (if ¬ leaderRetiring ∧ tr.abs.deadline.isSome ∧
              ((st.extra.deadline.isSome ∧
                 (tr.abs.deadline = st.extra.deadline ∨
                   (st.time ≤ tr.abs.deadline.get! ∧
                     tr.abs.deadline.get! ≤ st.extra.deadline.get!))) ∨
               ValidAcquireDeadline tr.abs.deadline st.time st.delay)
           then tr.abs.deadline else none)
        else nextDeadline st.extra.deadline tr.abs.deadline st.stable
              st.time st.delay
          xz'.delivered ctxgood st.extra.pstable pstable' dsend newsend }

noncomputable def nextNodes (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce) : List (Option Node) :=
  match tr.base with
  | .local_ dest ctx _ =>
    ifHonest st.nodes dest (fun node =>
      st.nodes.set dest (some (nextNodeLocal pcall crypto codec
        (proxy ctx.unseal_ pcall crypto st node) tr))) st.nodes
  | .global _ => st.nodes

structure Task where
  dest : NodeID
  deriving DecidableEq, Repr, Inhabited

abbrev sig (PC Private M : Type) :
    ProofBuilder.Sig HotStuffRoundAPI.Parameters PC M where
  ExtraState := ExtraState Private
  ExtraTransition := ExtraTransition Private
  Node := Node
  Context := HotStuffRoundAPI.Context
  Query := HotStuffRoundAPI.Query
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
  | .global _ =>
    { st.extra with ctxok := st.extra.ctxok || tr.abs.ctxok,
                    broken := st.extra.broken && tr.abs.broken }
  | .local_ dest ctx _ =>
    ifHonest st.nodes dest (fun node =>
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
      nextNodeLocal pcall crypto codec
          (proxy ctx.unseal_ pcall crypto st node) tr
    else
      node
  | .global _ => node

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
  extra.ctxok ∧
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
        ValidContextExtra st.extra ctx.unseal_ ∧
          ValidContextNodes st.nodes ctx.unseal_ ∧
        StopOk node ctx ∧ MayVoteSend st.extra node ctx ∧
        ¬ ctx.retire () ∧ ¬ node.retired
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

def NowEnterViewOkAt (unseal_ : PreprepareAPI.UnsealQ) (stopped : Bool)
    (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : StateProxy Private)
    (id : NodeID) (evt : Event) (nowEnterView : Option (ViewProof × ViewValue ×
      Option ValueCertificate)) : Prop :=
  let vproof := nextMessageViewProof unseal_ stopped pcall crypto codec st id
    evt
  (nowEnterView.isSome = (st.node.vproof.isNone &&
      (match evt with | .message _ _ => true | _ => false) && vproof.isSome)) ∧
  (nowEnterView.isSome → nowEnterView.get! = vproof.get!)

noncomputable def NowEnterViewOk (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (id : NodeID) (evt : Event)
    (node : Node) (check : PreprepareAPI.UnsealQ → Future →
      Option (ViewProof × ViewValue × Option ValueCertificate)) : Prop :=
  ∀ (unseal_ : PreprepareAPI.UnsealQ) (stopped : Future),
    let sp := proxy unseal_ pcall crypto st node
    NowEnterViewOkAt unseal_ (stopped ()) pcall crypto codec sp id evt
      (check unseal_ stopped)

def NowVotedOkAt (unseal_ : PreprepareAPI.UnsealQ)
    (pcall : PrivateCall Private) (st : StateProxy Private)
    (id : NodeID) (evt : Event) (nowVoted : Option (ViewProof × ViewValue ×
      Option ValueCertificate)) : Prop :=
  nowVoted =
    match evt with
    | .message msg sigs =>
      let pproof := pcall.pproof unseal_ st.extra.priv id msg sigs
      if pproof.isSome ∧ (unseal_ pproof.get! ()).isSome then
        some (pproof.get!, (unseal_ pproof.get! ()).get!.1,
          (unseal_ pproof.get! ()).get!.2)
      else none
    | _ => none

noncomputable def NowVotedOk (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private) (id : NodeID)
    (evt : Event) (node : Node) (nowVoted : PreprepareAPI.UnsealQ →
      Option (ViewProof × ViewValue × Option ValueCertificate)) : Prop :=
  ∀ (unseal_ : PreprepareAPI.UnsealQ),
    NowVotedOkAt unseal_ pcall (proxy unseal_ pcall crypto st node) id evt
      (nowVoted unseal_)

def NowCommitOkAt (codec : Codec.Bytes Message) (pcall : PrivateCall Private)
    (st : StateProxy Private) (id : NodeID) (evt : Event)
    (nowCommit : Option (ValueCertificate × ViewValue))
    (unseal_ : PreprepareAPI.UnsealQ) : Prop :=
  (nowCommit.isSome = true ↔
    CommitReceiveTransitionOk codec unseal_ pcall st.xz.csend st.size
      st.extra.priv st.node id evt) ∧
  (nowCommit.isSome → st.xz.csend.isSome ∧ nowCommit.get!.2 = st.xz.csend.get! ∧
    st.extra.send.isSome ∧
    nowCommit.get!.2 = st.extra.send.get!.1 ∧
    nowCommit.get!.1.view = st.extra.params.view ∧
    pcall.ccertx st.extra.priv nowCommit.get!.1 = some nowCommit.get!.2)

def NowPhaseOkAt (codec : Codec.Bytes Message)
    (phase : HotStuffRoundAPI.CheckViewProofQ → Private → NodeID →
      Runtime.Message → List Signature → Phase)
    (st : StateProxy Private)
    (certx : Private → ValueCertificate → Option ViewValue)
    (vsend : Option ViewValue) (held : Bool) (id : NodeID) (evt : Event)
    (unseal_ : PreprepareAPI.UnsealQ)
    (now : Option (ValueCertificate × ViewValue)) : Prop :=
  (st.extra.ctxok ∧
      PhaseReceiveOk codec phase unseal_ vsend st.extra.priv held id evt →
    now.isSome) ∧
  (now.isSome → st.extra.send.isSome ∧ now.get!.2 = st.extra.send.get!.1 ∧
    vsend = some now.get!.2 ∧
    now.get!.1.view = st.extra.params.view ∧
    certx st.extra.priv now.get!.1 = some now.get!.2)

def CommitCertificateIsProposalAt (st : State Private) (id : NodeID) : Prop :=
  ∀ node : Node, HonestNode st.nodes id node → node.ccert.isSome →
    st.extra.send.isSome ∧
    node.ccert.get!.2 = st.extra.send.get!.1

def CommitCertificatesAreProposals (st : State Private) : Prop :=
  ∀ id : NodeID, CommitCertificateIsProposalAt st id

def PrepareCertificateIsProposalAt (st : State Private) (id : NodeID) : Prop :=
  ∀ node : Node, HonestNode st.nodes id node → node.pcert.isSome →
    st.extra.send.isSome ∧
    node.pcert.get!.2.1 = st.extra.send.get!.1

def PrepareCertificatesAreProposals (st : State Private) : Prop :=
  ∀ id : NodeID, PrepareCertificateIsProposalAt st id

def PrecommitCertificateIsProposalAt (st : State Private) (id : NodeID) :
    Prop :=
  ∀ node : Node, HonestNode st.nodes id node → node.pccert.isSome →
    st.extra.send.isSome ∧
    node.pccert.get!.2.1 = st.extra.send.get!.1

def PrecommitCertificatesAreProposals (st : State Private) : Prop :=
  ∀ id : NodeID, PrecommitCertificateIsProposalAt st id

noncomputable def PhaseCommitAccepted (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (id : NodeID) (evt : Event) (node : Node) : Prop :=
  ∀ unseal_ : PreprepareAPI.UnsealQ,
    let sp := proxy unseal_ pcall crypto st node
    (match evt with
      | .message msg sigs =>
        (match pcall.phase (HotStuffRoundAPI.checkViewProof unseal_)
            st.extra.priv id msg sigs with
          | .commit _ _ => True
          | _ => False)
      | _ => False)
    → CommitReceiveTransitionOk codec unseal_ pcall sp.xz.csend sp.size
        st.extra.priv node id evt

noncomputable def NowCommitOk (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (id : NodeID) (evt : Event)
    (node : Node) (check : HotStuffRoundAPI.CheckViewProofQ →
        Option (ValueCertificate × ViewValue)) : Prop :=
  ∀ unseal_ : PreprepareAPI.UnsealQ,
    let sp := proxy unseal_ pcall crypto st node
    NowCommitOkAt codec pcall sp id evt
      (check (HotStuffRoundAPI.checkViewProof unseal_)) unseal_

noncomputable def NowPhaseOk (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (node : Node)
    (phase : HotStuffRoundAPI.CheckViewProofQ → Private → NodeID →
      Runtime.Message → List Signature → Phase)
    (certx : Private → ValueCertificate → Option ViewValue)
    (vsend : Option ViewValue) (held : Bool) (id : NodeID) (evt : Event)
    (check : HotStuffRoundAPI.CheckViewProofQ →
        Option (ValueCertificate × ViewValue)) : Prop :=
  ∀ unseal_ : PreprepareAPI.UnsealQ,
    let sp := proxy unseal_ pcall crypto st node
    NowPhaseOkAt codec phase sp certx vsend held id evt unseal_
      (check (HotStuffRoundAPI.checkViewProof unseal_))

def NowPrecommitSoundAt (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (sp : StateProxy Private) (vsend : Option ViewValue) (held : Bool)
    (id : NodeID) (evt : Event) (unseal_ : PreprepareAPI.UnsealQ)
    (now : Option (ValueCertificate × ViewValue)) : Prop :=
  now.isSome = true →
    PhaseReceiveOk codec pcall.pcphase unseal_ vsend sp.extra.priv held id
      evt ∧
    (∀ stopped : Bool,
      (nextMessageViewProof unseal_ stopped pcall crypto codec sp id
        evt).isSome = true) ∧
    pcall.pccertx sp.extra.priv
      { (phaseCert pcall.pcphase unseal_ sp.extra.priv id evt).1 with
          view := sp.extra.params.view } = some vsend.get!

noncomputable def NowPrecommitSound (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (node : Node) (vsend : Option ViewValue)
    (held : Bool) (id : NodeID) (evt : Event)
    (check : HotStuffRoundAPI.CheckViewProofQ →
        Option (ValueCertificate × ViewValue)) : Prop :=
  ∀ unseal_ : PreprepareAPI.UnsealQ,
    let sp := proxy unseal_ pcall crypto st node
    NowPrecommitSoundAt pcall crypto codec sp vsend held id evt unseal_
      (check (HotStuffRoundAPI.checkViewProof unseal_))

def CheckCommitCertificateSecure (ex : ExtraState Private)
    (check : HotStuffRoundAPI.CheckCertificateQ) (send : Option ViewValue)
    (csend : Option ViewValue) : Prop :=
  ∀ cert, (check cert ()).isSome → cert.view = ex.params.view ∧
    (ex.ctxok → check cert () = send ∧ csend = check cert ())

def CheckPrepareCertificateSecure (ex : ExtraState Private)
    (check : HotStuffRoundAPI.CheckCertificateQ)
    (send : Option ViewValue) : Prop :=
  ∀ cert, (check cert ()).isSome → cert.view = ex.params.view ∧
    (ex.ctxok → check cert () = send)

def CheckPrepareCertificateVoted (ex : ExtraState Private)
    (check : HotStuffRoundAPI.CheckCertificateQ)
    (psend : Option ViewValue) : Prop :=
  ∀ cert, (check cert ()).isSome → ex.ctxok → psend = check cert ()

def CheckPrecommitCertificateSecure (ex : ExtraState Private)
    (check : HotStuffRoundAPI.CheckCertificateQ) (send : Option ViewValue)
    (pcsend : Option ViewValue) : Prop :=
  ∀ cert, (check cert ()).isSome → cert.view = ex.params.view ∧
    (ex.ctxok → check cert () = send ∧ pcsend = check cert ())

def firstSome (a b c : Option ViewValue) : Option ViewValue :=
  match a with
  | some v => some v
  | none =>
    match b with
    | some v => some v
    | none => c

def CheckAnyCertificateOk (query : HotStuffRoundAPI.Query) : Prop :=
  ∀ cert, query.checkCertificate cert () =
    firstSome (query.checkPrepareCertificate cert ())
      (query.checkPrecommitCertificate cert ())
      (query.checkCommitCertificate cert ())

def CurrentLeaderOk (st : State Private) (currentLeader : NodeID) : Prop :=
  leader st.extra.params st.nodes.length = currentLeader

def CheckPrepareCertificateCorrect (certx : Private → ValueCertificate →
        Option ViewValue) (st : State Private) : Prop :=
  ∀ (id : NodeID) (node : Node), HonestNode st.nodes id node →
    node.pcert.isSome →
    certx st.extra.priv node.pcert.get!.1 = some node.pcert.get!.2.1

def CheckPrecommitCertificateCorrect (pccertx : Private → ValueCertificate →
        Option ViewValue) (st : State Private) : Prop :=
  ∀ (id : NodeID) (node : Node), HonestNode st.nodes id node →
    node.pccert.isSome →
    pccertx st.extra.priv node.pccert.get!.1 = some node.pccert.get!.2.1

def CheckCommitCertificateCorrect (ccertx : Private → ValueCertificate →
      Option ViewValue) (st : State Private) : Prop :=
  ∀ (id : NodeID) (node : Node), HonestNode st.nodes id node →
    node.ccert.isSome →
    ccertx st.extra.priv node.ccert.get!.1 = some node.ccert.get!.2

def CheckPrepareCertificateLocalizes (priv : Private)
    (check : HotStuffRoundAPI.CheckCertificateQ)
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

def CheckViewProofEquivalenceAt (check : HotStuffRoundAPI.CheckViewProofQ)
    (check' : HotStuffRoundAPI.CheckViewProofQ) (pf : ViewProof) : Prop :=
  check pf () = check' pf ()

def CheckViewProofEquivalence (check : HotStuffRoundAPI.CheckViewProofQ)
    (check' : HotStuffRoundAPI.CheckViewProofQ) : Prop :=
  ∀ pf, CheckViewProofEquivalenceAt check check' pf

def PrivateCallPhaseEquivalence
    (phase : HotStuffRoundAPI.CheckViewProofQ → Private → NodeID →
      Runtime.Message → List Signature → Phase) : Prop :=
  ∀ check check' priv id msg sigs, CheckViewProofEquivalence check check' →
    phase check priv id msg sigs = phase check' priv id msg sigs

def CvoteIsFlagAt (node : Node) : Prop :=
  ¬ node.retired →
    node.cvote = (if node.pccert.isSome ∧ node.pccert.get!.2.2 then
                    some node.pccert.get!.2.1
                  else none)

def PcvoteIsFlagAt (node : Node) : Prop :=
  ¬ node.retired →
    node.pcvote = (if node.pcert.isSome ∧ node.pcert.get!.2.2 then
                     some node.pcert.get!.2.1
                   else none)

def RetiredIsResetAt (node : Node) : Prop :=
  node.retired → node.vproof.isNone ∧ node.pcert.isNone ∧
      node.pccert.isNone ∧ node.ccert.isNone ∧ node.precv.isNone

def NoneRetiredNodes (nodes : List (Option Node)) : Prop :=
  ∀ (id : NodeID) (node : Node), HonestNode nodes id node → ¬ node.retired

def RetirementOk (nodes : List (Option Node)) : Prop :=
  ∀ (id : NodeID) (node : Node), HonestNode nodes id node →
    CvoteIsFlagAt node ∧ PcvoteIsFlagAt node ∧ RetiredIsResetAt node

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
    (query : HotStuffRoundAPI.Query) : Prop :=
  let send := if st.extra.send.isSome then some st.extra.send.get!.1 else none
  CurrentLeaderOk st (query.currentLeader ()) ∧
  (¬ (∃ node : Node, HonestNode st.nodes id node) →
    (query.getPrepareCertificate ()).isNone ∧
    (query.getPrecommitCertificate ()).isNone) ∧
  (∀ node : Node, HonestNode st.nodes id node →
    let pcert := node.pcert
    let res :=
      if pcert.isSome then some (pcert.get!.1, pcert.get!.2.1) else none
    let pccert := node.pccert
    let pcres :=
      if pccert.isSome then some (pccert.get!.1, pccert.get!.2.1) else none
    query.getPrepareCertificate () = res ∧
    (res.isSome → res.get!.1.view = st.extra.params.view) ∧
    query.getPrecommitCertificate () = pcres ∧
    (pcres.isSome → pcres.get!.1.view = st.extra.params.view) ∧
    (st.extra.ctxok ∧ ¬ node.retired →
      NowCommitOk pcall crypto codec st id evt node query.nowCommit) ∧
    (st.extra.ctxok ∧ ¬ node.retired →
      NowPhaseOk pcall crypto codec st node pcall.pphase pcall.certx
        (computePrepareSend st.nodes) node.pcert.isSome id evt
        query.nowPrepare ∧
      NowPhaseOk pcall crypto codec st node pcall.pcphase pcall.pccertx
        (computePrecommitSend st.nodes) node.pccert.isSome id evt
        query.nowPrecommit) ∧
    (st.extra.ctxok → PhaseCommitAccepted pcall crypto codec st id evt node) ∧
    (st.extra.ctxok → PrepareCertificatesAreProposals st) ∧
    (st.extra.ctxok → PrecommitCertificatesAreProposals st) ∧
    (st.extra.ctxok → CommitCertificatesAreProposals st) ∧
    (query.isCommitted () = node.ccert.isSome) ∧
    (query.getCommitCertificate () = node.ccert) ∧
    NowEnterViewOk pcall crypto codec st id evt node query.nowEnterView ∧
    NowVotedOk pcall crypto st id evt node query.nowVoted ∧
    (st.extra.ctxok ∧ ¬ node.retired →
      NowPrecommitSound pcall crypto codec st node
        (computePrecommitSend st.nodes) node.pccert.isSome id evt
        query.nowPrecommit)) ∧
  CheckPrepareCertificateSecure st.extra query.checkPrepareCertificate send ∧
  CheckPrepareCertificateVoted st.extra query.checkPrepareCertificate
    (computePrepareSend st.nodes) ∧
  CheckPrecommitCertificateSecure st.extra query.checkPrecommitCertificate send
    (computePrecommitSend st.nodes) ∧
  CheckCommitCertificateSecure st.extra query.checkCommitCertificate send
    (computeCommitSend st.nodes) ∧
  CheckAnyCertificateOk query ∧
  (¬ st.extra.broken ∧ NoneRetiredNodes st.nodes → SendProofHeld st) ∧
  (st.extra.ctxok → RetirementOk st.nodes) ∧
  CheckPrepareCertificateCorrect pcall.certx st ∧
  CheckPrecommitCertificateCorrect pcall.pccertx st ∧
  CheckCommitCertificateCorrect pcall.ccertx st ∧
  CheckPrepareCertificateLocalizes st.extra.priv
    query.checkPrepareCertificate pcall.certx ∧
  CheckPrepareCertificateLocalizes st.extra.priv
    query.checkPrecommitCertificate pcall.pccertx ∧
  CheckPrepareCertificateLocalizes st.extra.priv
    query.checkCommitCertificate pcall.ccertx ∧
  CheckPrepareCertificateCurrentView pcall.certx st.extra.priv
    st.extra.params.view ∧
  CheckPrepareCertificateCurrentView pcall.pccertx st.extra.priv
    st.extra.params.view ∧
  PrivateCallViewProofEquivalence pcall.vproof ∧
  PrivateCallViewProofEquivalence pcall.pproof ∧
  PrivateCallPhaseEquivalence pcall.phase ∧
  CheckPrepareCertificateDecodes pcall.certx st.extra.priv codec

def LeaderQuiet (pcall : PrivateCall Private) (st : State Private) : Prop :=
  let ld := leader st.extra.params st.nodes.length
  (∃ n : Node, HonestNode st.nodes ld n ∧ ¬ n.retired) →
  (∀ u msg sigs, pcall.vproof u st.extra.priv ld msg sigs = none) ∧
  (st.extra.send = none →
    ∀ u msg sigs, pcall.pproof u st.extra.priv ld msg sigs = none) ∧
  (∀ u id msg sigs p, pcall.pproof u st.extra.priv id msg sigs = some p →
    ∃ v, st.extra.send = some (v, some p))

noncomputable def QueryValid (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (id : NodeID) (evt : Event)
    (query : HotStuffRoundAPI.Query) : Prop :=
  QueryValidHelper pcall crypto codec st id evt query ∧ LeaderQuiet pcall st

def FutureEquivalence (ok : Future) (ok' : Future) : Prop :=
  ok () = ok' ()

def NowEnterViewEquivalence (qy : HotStuffRoundAPI.Query)
    (qy' : HotStuffRoundAPI.Query) : Prop :=
  ∀ unseal_ unseal' ok ok',
    UnsealEquivalence unseal_ unseal' ∧ FutureEquivalence ok ok' →
      qy.nowEnterView unseal_ ok = qy'.nowEnterView unseal' ok'

def NowVotedEquivalence (qy : HotStuffRoundAPI.Query)
    (qy' : HotStuffRoundAPI.Query) : Prop :=
  ∀ unseal_ unseal', UnsealEquivalence unseal_ unseal' →
    qy.nowVoted unseal_ = qy'.nowVoted unseal'

def NowCommitEquivalence (qy : HotStuffRoundAPI.Query)
    (qy' : HotStuffRoundAPI.Query) : Prop :=
  ∀ pfcheck pfcheck', CheckViewProofEquivalence pfcheck pfcheck' →
      qy.nowCommit pfcheck = qy'.nowCommit pfcheck'

def NowPhaseEquivalence (qy : HotStuffRoundAPI.Query)
    (qy' : HotStuffRoundAPI.Query) : Prop :=
  ∀ pfcheck pfcheck', CheckViewProofEquivalence pfcheck pfcheck' →
      qy.nowPrepare pfcheck = qy'.nowPrepare pfcheck' ∧
      qy.nowPrecommit pfcheck = qy'.nowPrecommit pfcheck'

def QueryEquivalence (qy : HotStuffRoundAPI.Query)
    (qy' : HotStuffRoundAPI.Query) : Prop :=
  (qy.currentLeader () = qy'.currentLeader ()) ∧
  (qy.getPrepareCertificate () = qy'.getPrepareCertificate ()) ∧
  (∀ cert, qy.checkPrepareCertificate cert () =
      qy'.checkPrepareCertificate cert ()) ∧
  (qy.getPrecommitCertificate () = qy'.getPrecommitCertificate ()) ∧
  (∀ cert, qy.checkPrecommitCertificate cert () =
      qy'.checkPrecommitCertificate cert ()) ∧
  (∀ cert, qy.checkCommitCertificate cert () =
      qy'.checkCommitCertificate cert ()) ∧
  (∀ cert, qy.checkCertificate cert () = qy'.checkCertificate cert ()) ∧
  NowCommitEquivalence qy qy' ∧
  NowPhaseEquivalence qy qy' ∧
  NowEnterViewEquivalence qy qy' ∧
  (qy.isCommitted () = qy'.isCommitted ()) ∧
  (qy.getCommitCertificate () = qy'.getCommitCertificate ()) ∧
  NowVotedEquivalence qy qy'

noncomputable def spec :
    Vertex (Codec.Bytes Message → PrivateCall Private) Private Message Nonce :=
  ProofBuilder.Vertex.build
    { Eqvqy := QueryEquivalence,
      Init := fun pcall0 _ => Init pcall0,
      Tickp := TickOk,
      Qyp := fun crypto codec pcall0 => QueryValid (pcall0 codec) crypto codec,
      extra' := fun crypto codec pcall0 => nextBase (pcall0 codec) crypto codec,
      node' := fun crypto codec pcall0 => nextNode (pcall0 codec) crypto codec,
      Fair := fun crypto codec pcall0 => Fair (pcall0 codec) crypto codec }

def ContextStep (st : State Private) (tr : Transition Private Nonce) : Prop :=
  match tr.base with
  | .local_ dest ctx _ =>
    ValidContextExtra st.extra ctx.unseal_ ∧
    ∀ node : Node, HonestNode st.nodes dest node → RetireOk node tr
  | .global _ => True

def HonestContextStep (st : State Private) (tr : Transition Private Nonce) :
    Prop :=
  match tr.base with
  | .local_ dest _ _ =>
    (∃ node : Node, HonestNode st.nodes dest node) → ContextStep st tr
  | .global _ => True

def contextStep : (sig (Codec.Bytes Message → PrivateCall Private) Private
      Message).ContextStep Nonce :=
  some fun _ _ _ => HonestContextStep

abbrev Route (Private Params CNode Message Nonce Prefix : Type) :=
  ProofBuilder.Route
  Params CNode (ExtraState Private) (ExtraTransition Private) Node Message
  HotStuffRoundAPI.Context Nonce Task Prefix

def Reachable (vv : Codec.Bytes Message → PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (addr : EnumeratedNetwork.Addresses crypto.members) (codec : Codec.Bytes Message)
    (params : List (Option HotStuffRoundAPI.Parameters))
    (rte : Route Private HotStuffRoundAPI.Parameters CNode Message Nonce Prefix)
    (prog : NetworkAbstraction.Program HotStuffRoundAPI.Parameters CNode
      Message HotStuffRoundAPI.Context)
    (iface : ProofBuilder.Interface CNode Message HotStuffRoundAPI.Query) :
      Prop :=
  ProofBuilder.ReducedConditions crypto addr codec params rte prog iface spec vv
    contextStep

noncomputable def proofSpec : ProofBuilder.Spec
      (sig (Codec.Bytes Message → PrivateCall Private) Private Message) Nonce :=
  ProofBuilder.Spec.build { vx := spec }

end AbstractHotStuffRound
