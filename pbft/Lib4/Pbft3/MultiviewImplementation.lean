import Framework.Std.Program.ProgramBuilder
import Lib4.Pbft3.MultiviewAPI
import Lib4.Pbft3.ViewAPI
import Lib4.Pbft3.ParamsQuorum
import Lib4.Pbft3.ViewImplementation

open Runtime (Event Future)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)

namespace MultiviewImplementation

def checkEarlierPrepareCertificateHelper
    (qy : ProgramBuilder.NatQuery ViewAPI.Query) (view : View)
    (cert : ValueCertificate) : RuntimeLibrary.FutureOption ViewValue :=
  if cert.view ≥ view then
    RuntimeLibrary.futureNone
  else
    (qy.fn cert.view).checkCurrentPrepareCertificate cert

def checkEarlierPrepareCertificateImpl
    (qy : ProgramBuilder.NatQuery ViewAPI.Query) (view : View)
    (cert : ValueCertificate) : RuntimeLibrary.FutureOption ViewValue :=
  checkEarlierPrepareCertificateHelper qy view cert

def unsealHelper2 (x : Option (Option (ViewValue × ValueCertificate)))
      : Option (ViewValue × Option ValueCertificate) :=
  if x.isNone then
    none
  else
    let val := if x.get!.isNone then none else x.get!.get!.1
    let ocert := if x.get!.isNone then none else some x.get!.get!.2
    some (val, ocert)

def unsealImplHelper (qy : ProgramBuilder.NatQuery ViewAPI.Query) (view : View)
    (vproof : ViewProof) :
    Option (ViewValue × Option ValueCertificate) :=

  let res1 := (qy.fn view).checkReceivedNewViewMessage
    (checkEarlierPrepareCertificateImpl qy (view+1)) vproof ()
  unsealHelper2 res1

def unsealImplNonzero (qy : ProgramBuilder.NatQuery ViewAPI.Query)
    (view : View) (vproof : ViewProof) :
    RuntimeLibrary.FutureOption (ViewValue × Option ValueCertificate) :=
  fun () => unsealImplHelper qy view vproof

def unsealImplZero (unseal_ : MultiviewAPI.UnsealQ) : PreprepareAPI.UnsealQ :=
  fun (vproof : ViewProof) =>
    let fok := unseal_ vproof
    { get := fun () =>
        let res := fok ()
        if res.isSome && res.get!.isSome then
          some (res.get!, none)
        else
          none }

def unsealImpl (qy : ProgramBuilder.NatQuery ViewAPI.Query)
    (view : View) (unseal_ : MultiviewAPI.UnsealQ) :
    ViewProof → RuntimeLibrary.FutureOption (ViewValue × Option
          ValueCertificate) :=
  if view = 0 then

    unsealImplZero unseal_
  else
    unsealImplNonzero qy (view-1)

def checkViewProofImpl (qy : ProgramBuilder.NatQuery ViewAPI.Query)
    (view : View) (unseal_ : MultiviewAPI.UnsealQ) : ViewProof → Future :=
  ViewAPI.checkViewProof (unsealImpl qy view unseal_)

def interruptImpl (qy : ProgramBuilder.NatQuery ViewAPI.Query)
    (view : View) (ctx : MultiviewAPI.Context) (_ : Unit) :
    PreprepareAPI.InterruptR :=
  if view = 0 then
    let res := ctx.interrupt ()
    match res with
    | .send val pay =>
      if val.isSome then
        PreprepareAPI.InterruptR.send (val := val) (pay := pay) (ocert := none)
      else
        PreprepareAPI.InterruptR.noop
    | .noop => PreprepareAPI.InterruptR.noop
  else
    let res := (qy.fn (view-1)).checkSendableNewViewMessage
      (checkEarlierPrepareCertificateImpl qy (view-1))
      (checkViewProofImpl qy (view-1) ctx.unseal_) ()
    if res.isSome then
      PreprepareAPI.InterruptR.send res.get!.1 res.get!.2.2 res.get!.2.1
    else
      PreprepareAPI.InterruptR.noop

def preprepareContext (qy : ProgramBuilder.NatQuery ViewAPI.Query)
    (view : View) (ctx : MultiviewAPI.Context) : PreprepareAPI.Context :=
    { interrupt := interruptImpl qy view ctx,
      unseal_ := unsealImpl qy view ctx.unseal_,
      retire := RuntimeLibrary.futureFalse }

def context {Message : Type} (codec : Codec.Bytes (View × Message))
    (evt : Event) (qy : ProgramBuilder.NatQuery ViewAPI.Query)
    (ctx : MultiviewAPI.Context) :
    JoinProgram.MapContext View ViewAPI.Context :=
  let dfn : View → ViewAPI.Context := fun (view : View) =>
    { pp := preprepareContext qy view ctx,
      checkEarlierPrepareCertificate :=
        checkEarlierPrepareCertificateImpl qy view }

  let default : JoinProgram.MapContext View ViewAPI.Context := ⟨[], dfn⟩
  match evt with
  | .interrupt =>
    let mctx : JoinProgram.MapContext View ViewAPI.Context := ⟨[0], dfn⟩
    mctx
  | .message emsg _ =>
    let omsg := codec.dec emsg
    match omsg with
    | some omsgv =>
      let idxs : List View := [omsgv.1, omsgv.1+1]
      let mctx : JoinProgram.MapContext View ViewAPI.Context := ⟨idxs, dfn⟩
      mctx
    | none => default
  | .timeout _ => default

def nowCommitHelper {Message : Type} (codec : Codec.Bytes (View × Message))
    (evt : Event) (qy : ProgramBuilder.NatQuery ViewAPI.Query)
    (unseal_ : MultiviewAPI.UnsealQ) : Option ViewValue :=
  match evt with
  | .message emsg _ =>
    let omsg := codec.dec emsg
    match omsg with
    | some omsgv =>
      (qy.fn omsgv.1).nowCommit (unsealImpl qy omsgv.1 unseal_)
    | none => none
  | _ => none

def nowCommitImpl {Message : Type} (codec : Codec.Bytes (View × Message))
    (evt : Event) (qy : ProgramBuilder.NatQuery ViewAPI.Query)
    (unseal_ : MultiviewAPI.UnsealQ) : Option ViewValue :=
  nowCommitHelper codec evt qy unseal_

def nowCommitViewImpl {Message : Type} (_codec : Codec.Bytes (View × Message))
    (_evt : Event) (qy : ProgramBuilder.NatQuery ViewAPI.Query)
    (view : View) (unseal_ : MultiviewAPI.UnsealQ) : Bool :=
  ((qy.fn view).nowCommit (unsealImpl qy view unseal_)).isSome

def interface {Message : Type} (codec : Codec.Bytes (View × Message))
    (evt : Event) (qy : ProgramBuilder.NatQuery ViewAPI.Query) :
    MultiviewAPI.Query :=
  { nowCommit := nowCommitImpl codec evt qy,
    nowCommitView := nowCommitViewImpl codec evt qy }

def pp0 (params : ViewAPI.Parameters) : MultiviewAPI.Parameters :=
  { dir := params.dir, leader0 := params.leader0, duration0 := params.duration0,
    id := params.id }

def pp (view : View) (params : MultiviewAPI.Parameters) : ViewAPI.Parameters :=
  { dir := params.dir, leader0 := params.leader0, duration0 := params.duration0,
    id := params.id, view := view }

def edge {Message : Type} : ProgramBuilder.Edge (View × Message)
      MultiviewAPI.Parameters MultiviewAPI.Parameters
        (JoinProgram.MapContext View ViewAPI.Context)
      (ProgramBuilder.NatQuery ViewAPI.Query) MultiviewAPI.Context
        MultiviewAPI.Query :=
  ⟨{ dir := default, leader0 := 0, duration0 := 0, id := 0 },
      Function_.identity, context, interface⟩

instance instIds : ProofBuilder.Params.Ids MultiviewAPI.Parameters :=
  ⟨MultiviewAPI.Parameters.dir, MultiviewAPI.Parameters.id⟩

theorem pp_ui {dir : Runtime.Directory}
    {params : List (Option MultiviewAPI.Parameters)}
    (h : ProofBuilder.Params.UI dir params) :
    ProofBuilder.TreeOverNatParamsOk (ProofBuilder.Params.UI dir) pp
      (ProofBuilder.mapParams Function_.identity params) :=
  ProofBuilder.Params.UI.overNat Function_.identity pp (fun _ _ => rfl)
    (fun _ _ => rfl) h

end MultiviewImplementation
