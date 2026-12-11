import Lib4.Multiview.Invar

open Runtime (NodeID Time)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace MultiviewRestriction

noncomputable def refinement {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (aparams : List (Option MultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) : Edge P (Message M) Nonce :=
  let cparams := ProofBuilder.mapParams Function_.identity aparams
  { pfx0 := (0, 0),
    Less := Orders.NatNat,
    refst := interpretExtra pcall0,
    refn := interpretNode,
    reftr := interpretTransition pcall0 cparams,
    measure := measure_,
    Invar := Invar pcall0 }

def Traverses {M P Nonce : Type} (pcall : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (aparams : List (Option MultiviewAPI.Parameters)) : Prop :=
  let spec := @AbstractView.spec P M Nonce
  let cparams := ProofBuilder.mapParams Function_.identity aparams

  ProofBuilder.TransparentSemiReducedConditions crypto codec
    (refinement pcall aparams crypto)
    MultiviewImplementation.context
    MultiviewImplementation.interface cparams aparams
    (ProofBuilder.treeOverNatVertex MultiviewImplementation.pp spec) pcall
    AbstractMultiview.spec (interpretPrivateCall pcall)
    (ProofBuilder.treeOverNatContextStep spec AbstractView.contextStep)
    AbstractMultiview.contextStep

def delay {T U : Type} (f : T → U) (x : T) (_ : Unit) : U :=
  f x

def ViewZeroExtraContextOk {P M Nonce : Type} (args : NextArgs' P M Nonce) :
    Prop :=
  match args.ca.tr.base with
  | .local_ _ ctx _ =>
    args.stk.extra.send.isSome = true ∧
    args.stk.extra.send.get!.2.isSome = true
    →
    let rval := ctx.unseal_ args.stk.extra.send.get!.2.get! ()
    rval.isSome = true ∧
    rval.get!.isSome = true ∧
    rval.get! = args.stk.extra.send.get!.1
  | .global _ => True

def ViewZeroNodesContextOkAt {P M Nonce : Type} (args : NextArgs' P M Nonce)
    (id : NodeID) : Prop :=
  match args.ca.tr.base with
  | .local_ _ ctx _ =>
    id < args.stk.nodes.length ∧
    args.stk.nodes[id]!.isSome = true ∧
    args.stk.nodes[id]!.get!.vproof.isSome = true
    →
    let node := args.stk.nodes[id]!.get!
    let rval := ctx.unseal_ node.vproof.get!.1 ()
    rval.isSome = true ∧
    rval.get!.isSome = true
  | .global _ => True

def ViewZeroNodesContextOk {P M Nonce : Type} (args : NextArgs' P M Nonce) :
    Prop :=
  ∀ id : NodeID, ViewZeroNodesContextOkAt args id

def ViewZeroContextOk {P M Nonce : Type} (args : NextArgs M P Nonce) : Prop :=
  let st := args.st

  match args.tr.base, args.qy with
  | .local_ dest _ _, some qy =>
    dest < st.nodes.length ∧
    st.nodes[dest]!.isSome = true
    →
    ∀ h0 : Dafny.IMap.Mem st.extra 0,
    Dafny.IMap.Mem st.nodes[dest]!.get! 0
    →

    let cargs : ConstantArgs P M Nonce :=
      { pcall0 := args.pcall0,
        crypto := args.crypto,
        codec := args.codec,
        tr := args.tr,
        qy := qy }

    let vnodes := ProofBuilder.nodesOverNat st.nodes 0
    let args' : NextArgs' P M Nonce :=
      { ca := cargs,
        stk :=
          ⟨st.stable, st.delay, st.time, Dafny.IMap.get st.extra 0 h0, vnodes⟩,
        node := (args.st.nodes[dest]!.get! 0).get!,
        view := 0 }

    ViewZeroExtraContextOk args' ∧ ViewZeroNodesContextOk args'
  | _, _ => True

def CheckEarlierPrepareCertificateEval {P M : Type}
    (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (View × M))
    (epcertx : ValueCertificate → Option ViewValue)
    (priv : P) (view0 pview : View) : Prop :=
  ∀ pcert : ValueCertificate,
    let codecp := JoinProgram.codecAt codec pcert.view
    (epcertx pcert).isSome = true ∧
    pcert.view = pview
    →
    pcert.view ≤ view0 ∧
    epcertx pcert = (pcall0 codecp).pcertx priv pcert

noncomputable def ProvenancePrecondition {M P Nonce : Type}
    (cargs : ConstantArgs P M Nonce) (args0 args1 argsp : NextArgs' P M Nonce)
    (epcertx : ValueCertificate → Option ViewValue)
    (epcertx' : ValueCertificate → Option ViewValue) : Prop :=
  args1.view > 0 ∧

  cargs = args1.ca ∧
  cargs = args0.ca ∧
  cargs = argsp.ca ∧

  args0.view+1 = args1.view ∧
  args1.view = args1.view ∧

  match cargs.tr.base with
  | .local_ dest _ _ =>

    dest < args0.stk.nodes.length ∧
    args0.stk.nodes[dest]!.isSome = true ∧
    args0.stk.nodes[dest]!.get! = args0.node ∧

    dest < args1.stk.nodes.length ∧
    args1.stk.nodes[dest]!.isSome = true ∧
    args1.stk.nodes[dest]!.get! = args1.node ∧

    dest < argsp.stk.nodes.length ∧
    argsp.stk.nodes[dest]!.isSome = true ∧
    argsp.stk.nodes[dest]!.get! = argsp.node ∧

    ((args0.view = argsp.view) → (args0 = argsp)) ∧

    ViewStateInvar1 epcertx cargs.pcall0 args0.stk cargs.codec (args1.view-1) ∧

    (let evt := EnumeratedNetwork.transitionEvent cargs.crypto cargs.tr.base
     let evtv := JoinProgram.eventFor args0.view cargs.codec.dec evt
     let vcodec := JoinProgram.codecAt cargs.codec args0.view
     AbstractView.QueryValidHelper (cargs.pcall0 vcodec) cargs.crypto vcodec
       args0.stk dest evtv (cargs.qy.fn args0.view)) ∧

    (let evt := EnumeratedNetwork.transitionEvent args1.ca.crypto args1.ca.tr.base
     let evtv := JoinProgram.eventFor args1.view args1.ca.codec.dec evt
     let vcodec := JoinProgram.codecAt args1.ca.codec args1.view
     match args1.ca.tr.base with
     | .local_ dest1 _ _ =>
       AbstractView.QueryValidHelper (args1.ca.pcall0 vcodec) args1.ca.crypto
         vcodec args1.stk dest1 evtv (args1.ca.qy.fn args1.view)
     | .global _ => False) ∧

    (let evt := EnumeratedNetwork.transitionEvent cargs.crypto cargs.tr.base
     let evtv := JoinProgram.eventFor argsp.view cargs.codec.dec evt
     let vcodec := JoinProgram.codecAt cargs.codec argsp.view
     AbstractView.QueryValidHelper (cargs.pcall0 vcodec) cargs.crypto vcodec
       argsp.stk dest evtv (cargs.qy.fn argsp.view)) ∧

    AbstractView.CheckEarlierPrepareCertificateMonotonic epcertx epcertx' ∧

    AbstractView.CheckViewChangeCertificateMonotonic
      (cargs.pcall0 (JoinProgram.codecAt cargs.codec args0.view)).vcertx
        args0.stk.extra.priv
      (nextExtraView' args0).priv ∧

    AbstractView.CheckPrepareCertificateMonotonic
      (cargs.pcall0 (JoinProgram.codecAt cargs.codec argsp.view)).pcertx
        argsp.stk.extra.priv
      (nextExtraView' argsp).priv ∧

    (let eccheck := MultiviewImplementation.checkEarlierPrepareCertificateImpl
        cargs.qy args0.view
     AbstractView.CheckPrepareCertificateLocalizes eccheck epcertx) ∧

    CheckEarlierPrepareCertificateEval cargs.pcall0 cargs.codec epcertx
      argsp.stk.extra.priv args0.view argsp.view
  | .global _ => False

noncomputable def FairHelper {M P Nonce : Type} (crypto : Cryptosystem Nonce)
    (cparams : List (Option MultiviewAPI.Parameters))
    (codec : Codec.Bytes (View × M)) (ctx0 : Context)
    (pcall0 : PrePrivateCall M P) (st : State P)
    (tr : AbstractNetwork.Transition Context Nonce (ExtraTransition P))
    (qy : Option Query) (ctask : Task) : Prop :=
  let view := ctask.1

  let spec := @AbstractView.spec P M Nonce
  let codec0 := JoinProgram.codecAt codec view

  let tr0 : AbstractView.Transition P Nonce :=
    { base := JoinNetwork.baseTransitionAt codec tr.base view,
        abs := tr.abs view }

  if h : Dafny.IMap.Mem st.extra view then
    let st0 : AbstractView.State P :=
      ⟨st.stable, st.delay, st.time, Dafny.IMap.get st.extra view h,
        ProofBuilder.nodesOverNat st.nodes view⟩

    spec.Fair crypto codec0 pcall0 ctask.2 st0 tr0
  else
    True

noncomputable def Fair {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option MultiviewAPI.Parameters)) (ctx0 : Context)
    (qy : Option Query) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (ctask : Task) (st : State P)
    (rtr : AbstractNetwork.Transition Context Nonce (ExtraTransition P)) :
    Prop :=
  FairHelper crypto cparams codec ctx0 pcall0 st rtr qy ctask

def SynchronousViewChangeAt (delay vdeadline : Time)
    (nodes : List (Option AbstractView.Node)) (id : NodeID) : Prop :=
  id < nodes.length ∧
  nodes[id]!.isSome = true
  →
  vdeadline ≤ nodes[id]!.get!.time + delay + delay + delay + 3

def SynchronousViewChange (delay vdeadline : Time)
    (nodes : List (Option AbstractView.Node)) : Prop :=
  ∀ id : NodeID, SynchronousViewChangeAt delay vdeadline nodes id

noncomputable def FirstDormantViewChanges {M P Nonce : Type}
    (args : NextArgs M P Nonce) : Prop :=
  let st := args.st
  let tr := args.tr
  let st' := next args

  let bound : View := anyDormantView st.nodes
  let dview : View := pickFirstDormantView st.nodes 0 bound

  match tr.base with
  | .local_ dest _ l =>
    dest < st.nodes.length ∧
    st.nodes[dest]!.isSome = true ∧
    Dafny.IMap.Mem st.nodes[dest]!.get! dview ∧
    Dafny.IMap.Mem st'.nodes[dest]!.get! dview ∧
    (st.nodes[dest]!.get! dview).get!.vproof.isNone = true ∧
    (st'.nodes[dest]!.get! dview).get!.vproof.isSome = true ∧
    (match l with
     | .interrupt => dview = 0
     | .message _ _ msg _ =>
       match args.codec.dec msg with
       | some (mview, _) => mview = dview ∨ mview+1 = dview
       | none => False
     | .timeout _ => False)
  | .global _ => False

noncomputable def ReachableTaskGoal {M P Nonce : Type}
    (args : NextArgs M P Nonce) (atask : AbstractMultiview.Task) : Prop :=
  let apcall := interpretPrivateCall args.pcall0
  let st' := next args
  let (amu, ctask) := measure_ args.codec atask args.st
  let (amu', ctask') := measure_ args.codec atask st'

  let ast :=
    ProofBuilder.semiInterpretStateExtra args.codec (interpretExtra args.pcall0)
    interpretNode args.st
  let atr : AbstractNetwork.Transition MultiviewAPI.Context Nonce
      (AbstractMultiview.ExtraTransition (Private P)) :=
    { base := args.tr.base,
      abs := interpretTransition args.pcall0 args.cparams args.crypto args.codec
        args.st args.tr args.qy }

  let brtr :=
    ProofBuilder.restrictTransition MultiviewImplementation.context args.crypto
    args.codec args.ctx0 args.qy args.tr.base
  let rtr : AbstractNetwork.Transition Context Nonce (ExtraTransition P) :=
    { base := brtr, abs := args.tr.abs }

  AbstractMultiview.Fair (apcall args.codec) args.crypto args.codec
      atask ast atr ∨
  (amu'.1 < amu.1 ∨ (amu'.1 = amu.1 ∧ amu'.2 < amu.2)) ∨
  (¬ ProofBuilder.Fair TickOk
      (Fair args.pcall0 args.cparams args.ctx0 args.qy args.crypto args.codec)
        ctask args.st rtr ∧
    amu = amu' ∧ ctask = ctask')

noncomputable def proof {M P Nonce : Type} :
    ProofBuilder.Edge Nonce (Nat × Nat) (sig (PrePrivateCall M P) P (Message M))
          (AbstractMultiview.sig (Codec.Bytes (View × M) →
          AbstractMultiview.PrivateCall (Private P)) (Private P) (Message M)) :=
  let spec := @AbstractView.spec P M Nonce

  { ref := refinement,
    cspec :=
      { ParamsOk := ProofBuilder.TreeOverNatParamsOk
          (ProofBuilder.Params.Agree ViewAPI.Parameters.toPublicParameters)
          MultiviewImplementation.pp,
        vx := ProofBuilder.treeOverNatVertex MultiviewImplementation.pp spec },
    aspec := AbstractMultiview.proofSpec,
    apcall := interpretPrivateCall (M := M) (P := P),
    prog := MultiviewImplementation.edge,
    cContextStep := ProofBuilder.treeOverNatContextStep spec
      AbstractView.contextStep,
    aContextStep := AbstractMultiview.contextStep }

end MultiviewRestriction
