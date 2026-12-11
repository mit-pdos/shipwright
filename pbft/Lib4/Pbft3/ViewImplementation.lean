import Framework.Std.Program.JoinProgram2Sum
import Framework.Std.Program.ProgramBuilder
import Lib4.Pbft3.EphemeralBroadcastAPI
import Lib4.Pbft3.ViewAPI
import Lib4.Pbft3.JoinToView
import Lib4.Pbft3.ParamsQuorum
import Lib4.Pbft3.EphemeralBroadcastImplementation
import Lib4.Pbft3.ViewChangeVoteImplementation

open Runtime (Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)

namespace ViewImplementation

abbrev Parameters2 :=
    EphemeralBroadcastAPI.Parameters × ViewChangeVoteAPI.Parameters

abbrev Query2 :=
    JoinToView.X2 EphemeralBroadcastAPI.Query ViewChangeVoteAPI.Query

abbrev Context2 :=
    JoinToView.X2 EphemeralBroadcastAPI.Context ViewChangeVoteAPI.Context

def checkCertificate (getView : Unit → View)
    (checkCurrentCertificate : EphemeralVoteAPI.CheckCertificateQ)
    (checkEarlierPrepareCertificate :
        ViewChangeVoteAPI.CheckPrepareCertificateQ) :
    ViewChangeVoteAPI.CheckPrepareCertificateQ :=
  fun (cert : ValueCertificate) =>
    let prev := checkEarlierPrepareCertificate cert
    let curr := checkCurrentCertificate cert

    if cert.view = getView () then
      curr
    else
      prev

def checkViewProof (unseal_ : PreprepareAPI.UnsealQ) :
    ViewAPI.CheckViewProofQ :=
  fun (proof : ViewProof) => RuntimeLibrary.futureOptionBool (unseal_ proof)

def ephemeralBroadcastInterrupt (qy : Query2) (ctx : ViewAPI.Context)
    (evt : Event) : EphemeralBroadcastAPI.InterruptQ :=
  fun () =>
    match evt with
    | .interrupt =>
      let ctrl := ctx.pp.interrupt ()
      match ctrl with
      | .send val pay ocert =>
        EphemeralBroadcastAPI.InterruptR.send (val := val) (proof := pay)
            (ocert := ocert)
      | .noop => EphemeralBroadcastAPI.InterruptR.noop
    | _ =>

      let checkPrepareCertificate := checkCertificate qy.second.getView
        qy.first.checkPrepareCertificate ctx.checkEarlierPrepareCertificate
      let vview := qy.second.nowEnterView checkPrepareCertificate
        (ViewAPI.checkViewProof ctx.pp.unseal_) ()
      if (match evt with | .message .. => true | _ => false) &&
          vview.isSome then
        EphemeralBroadcastAPI.InterruptR.wake (proof := vview.get!)
      else
        EphemeralBroadcastAPI.InterruptR.noop

def viewChangeInterrupt (qy : Query2) (ctx : ViewAPI.Context)
    (evt : Event) : ViewChangeVoteAPI.InterruptQ :=
  fun () =>
    let ctrl := ctx.pp.interrupt ()
    match evt, ctrl with
    | .interrupt, .send val pay ocert =>
      ViewChangeVoteAPI.InterruptR.wake (proof := pay) (val := val)
          (ocert := ocert)
    | _, _ =>
      let eview := qy.first.nowEnterView ctx.pp.unseal_ qy.second.checkTimedOut
      if (match evt with | .message .. => true | _ => false) &&
          eview.isSome then
        ViewChangeVoteAPI.InterruptR.wake (proof := eview.get!.1)
          (val := eview.get!.2.1) (ocert := eview.get!.2.2)
      else
        let checkPrepareCertificate := checkCertificate qy.second.getView
          qy.first.checkPrepareCertificate ctx.checkEarlierPrepareCertificate
        let vview := qy.second.nowEnterView checkPrepareCertificate
            (checkViewProof ctx.pp.unseal_) ()
        if (match evt with | .message .. => true | _ => false) &&
            vview.isSome && (ctx.pp.unseal_ vview.get! ()).isSome then
          let res := (ctx.pp.unseal_ vview.get! ()).get!
          ViewChangeVoteAPI.InterruptR.wake (proof := vview.get!) (val := res.1)
              (ocert := res.2)
        else
          ViewChangeVoteAPI.InterruptR.noop

def viewChangeContext (qy : Query2) (ctx : ViewAPI.Context)
    (evt : Event) : ViewChangeVoteAPI.Context :=
  { interrupt := viewChangeInterrupt qy ctx evt,
    getPrepareCertificate := qy.first.getPrepareCertificate,
    checkPrepareCertificate :=
      checkCertificate qy.second.getView qy.first.checkPrepareCertificate
      ctx.checkEarlierPrepareCertificate,
    checkViewProof := ViewImplementation.checkViewProof ctx.pp.unseal_ }

def context {Message : Type} (_codec : Codec.Bytes Message)
    (evt : Event) (qy : Query2) (ctx : ViewAPI.Context) : Context2 :=
  let ebctrl := ephemeralBroadcastInterrupt qy ctx evt
  { first := { interrupt := ebctrl, unseal_ := ctx.pp.unseal_, checkTimedOut :=
                qy.second.checkTimedOut,
               retire := RuntimeLibrary.futureFalse,
               hold := RuntimeLibrary.futureFalse },
    second := viewChangeContext (qy := qy) (ctx := ctx) (evt := evt) }

def nowCommitImpl (nowCommit : ViewAPI.CheckViewProofQ → Option ViewValue)
    (unseal_ : PreprepareAPI.UnsealQ) : Option ViewValue :=
  nowCommit (checkViewProof unseal_)

def sendableNewViewMessage (qy : Query2)
    (eccheck : ViewChangeVoteAPI.CheckPrepareCertificateQ)
    (vccheck : ViewChangeVoteAPI.CheckViewProofQ) :
    RuntimeLibrary.FutureOption (ViewValue × Option
        ValueCertificate × ViewProof) :=
  qy.second.nowSendableMessage
    (checkCertificate qy.second.getView qy.first.checkPrepareCertificate
    eccheck) vccheck

def interface {Message : Type} (_codec : Codec.Bytes Message)
    (_evt : Event) (qy : Query2) : ViewAPI.Query :=
  {
    nowCommit := nowCommitImpl qy.first.nowCommit,
    checkCurrent := qy.second.checkCurrent,

    getCurrentPrepareCertificate := qy.second.getCertificate,
    checkCurrentPrepareCertificate := qy.first.checkPrepareCertificate,

    checkSendableNewViewMessage := sendableNewViewMessage qy,
    checkReceivedNewViewMessage := qy.second.checkReceivedMessage }

def pp0 : ViewAPI.Parameters :=
    { dir := default, leader0 := 0, duration0 := 0, id := 0, view := 0 }

def pp (params : ViewAPI.Parameters) : Parameters2 :=
  let eb : EphemeralBroadcastAPI.Parameters :=
    { dir := params.dir, leader0 := params.leader0, id := params.id,
        view := params.view }
  let vc : ViewChangeVoteAPI.Parameters :=
    { dir := params.dir, duration0 := params.duration0, id := params.id,
        view := params.view }
  (eb, vc)

def edge {Message : Type} :
    ProgramBuilder.Edge Message Parameters2 ViewAPI.Parameters Context2 Query2
      ViewAPI.Context ViewAPI.Query :=
  ⟨pp0, pp, context, interface⟩

instance instIds : ProofBuilder.Params.Ids ViewAPI.Parameters :=
  ⟨ViewAPI.Parameters.dir, ViewAPI.Parameters.id⟩

theorem pp_ui {dir : Runtime.Directory}
    {params : List (Option ViewAPI.Parameters)}
    (h : ProofBuilder.Params.UI dir params) :
    ProofBuilder.TreeFrom2ParamsOk (ProofBuilder.Params.UI dir)
      (ProofBuilder.Params.UI dir) (ProofBuilder.mapParams pp params) :=
  ProofBuilder.Params.UI.pair pp (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) h

end ViewImplementation
