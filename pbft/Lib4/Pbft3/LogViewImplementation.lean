import Framework.Std.Program.JoinProgram2Sum
import Framework.Std.Program.ProgramBuilder
import Lib4.Pbft3.EphemeralLogAPI
import Lib4.Pbft3.LogViewAPI
import Lib4.Pbft3.JoinToView
import Lib4.Pbft3.ParamsQuorum
import Lib4.Pbft3.EphemeralLogImplementation
import Lib4.Pbft3.ViewChangeVoteImplementation

open Runtime (Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)

namespace LogViewImplementation

abbrev Parameters2 := EphemeralLogAPI.Parameters × ViewChangeVoteAPI.Parameters

abbrev Query2 := JoinToView.X2 EphemeralLogAPI.Query ViewChangeVoteAPI.Query

abbrev Context2 :=
    JoinToView.X2 EphemeralLogAPI.Context ViewChangeVoteAPI.Context

def checkCertificate (getView : Unit → View)
    (checkCurrentCertificate : ViewChangeVoteAPI.CheckPrepareCertificateQ)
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

def ephemeralLogInterrupt (qy : Query2) (ctx : LogViewAPI.Context)
    (evt : Event) : EphemeralLogAPI.InterruptQ :=
  fun () =>
    match evt with
    | .interrupt =>
      let ctrl := ctx.interrupt ()
      match ctrl with
      | .send num val pay ocert =>
        EphemeralLogAPI.InterruptR.send (num := num) (val := val) (proof := pay)
            (ocert := ocert)
      | .wake pay _ _ =>
        EphemeralLogAPI.InterruptR.wake (num := qy.first.nextUnused ())
            (proof := pay)
      | .noop => EphemeralLogAPI.InterruptR.noop
    | _ =>
      let checkPrepareCertificate := checkCertificate qy.second.getView
        qy.first.checkPrepareCertificate ctx.checkEarlierPrepareCertificate
      let vview := qy.second.nowEnterView checkPrepareCertificate
        (LogViewAPI.checkViewProof ctx.unseal_) ()
      if (match evt with | .message .. => true | _ => false) &&
          vview.isSome then
        EphemeralLogAPI.InterruptR.wake (num := qy.first.nextUnused ())
            (proof := vview.get!)
      else
        EphemeralLogAPI.InterruptR.noop

def viewChangeInterrupt (qy : Query2) (ctx : LogViewAPI.Context)
    (evt : Event) : ViewChangeVoteAPI.InterruptQ :=
  fun () =>
    let ctrl := ctx.interrupt ()
    match evt, ctrl with
    | .interrupt, .send _ val pay ocert =>
      ViewChangeVoteAPI.InterruptR.wake (proof := pay) (val := val)
          (ocert := ocert)
    | .interrupt, .wake pay val ocert =>
      ViewChangeVoteAPI.InterruptR.wake (proof := pay) (val := val)
          (ocert := ocert)
    | _, _ =>
      let eview := qy.first.nowEnterView ctx.unseal_ qy.second.checkTimedOut
      if (match evt with | .message .. => true | _ => false) &&
          eview.isSome then
        ViewChangeVoteAPI.InterruptR.wake (proof := eview.get!.2.1)
          (val := eview.get!.2.2.1) (ocert := eview.get!.2.2.2)
      else
        let checkPrepareCertificate := checkCertificate qy.second.getView
          qy.first.checkPrepareCertificate ctx.checkEarlierPrepareCertificate
        let vview := qy.second.nowEnterView checkPrepareCertificate
          (LogViewAPI.checkViewProof ctx.unseal_) ()
        if (match evt with | .message .. => true | _ => false) &&
            vview.isSome && (ctx.unseal_ vview.get! ()).isSome then
          let res := (ctx.unseal_ vview.get! ()).get!
          ViewChangeVoteAPI.InterruptR.wake (proof := vview.get!) (val := res.1)
              (ocert := res.2)
        else
          ViewChangeVoteAPI.InterruptR.noop

def viewChangeContext (qy : Query2) (ctx : LogViewAPI.Context)
    (evt : Event) : ViewChangeVoteAPI.Context :=
  { interrupt := viewChangeInterrupt qy ctx evt,
    getPrepareCertificate := qy.first.getPrepareCertificate,
    checkPrepareCertificate :=
      checkCertificate qy.second.getView qy.first.checkPrepareCertificate
      ctx.checkEarlierPrepareCertificate,
    checkViewProof := LogViewAPI.checkViewProof ctx.unseal_ }

def context {Message : Type} (_codec : Codec.Bytes Message)
    (evt : Event) (qy : Query2) (ctx : LogViewAPI.Context) : Context2 :=
  { first := { interrupt := ephemeralLogInterrupt qy ctx evt,
               unseal_ := ctx.unseal_,
               checkTimedOut := qy.second.checkTimedOut },
    second := viewChangeContext (qy := qy) (ctx := ctx) (evt := evt) }

def sendableNewViewMessage (qy : Query2)
    (eccheck : ViewChangeVoteAPI.CheckPrepareCertificateQ)
    (vccheck : ViewChangeVoteAPI.CheckViewProofQ) :
    RuntimeLibrary.FutureOption (ViewValue × Option
        ValueCertificate × ViewProof) :=
  qy.second.nowSendableMessage
    (checkCertificate qy.second.getView qy.first.checkPrepareCertificate
    eccheck) vccheck

def interface {Message : Type} (_codec : Codec.Bytes Message)
    (_evt : Event) (qy : Query2) : LogViewAPI.Query :=
  { nowCommit := qy.first.nowCommit,
    nextUnused := qy.first.nextUnused,

    getCurrentPrepareCertificate := qy.second.getCertificate,
    checkCurrentPrepareCertificate := qy.first.checkPrepareCertificate,

    checkSendableNewViewMessage := sendableNewViewMessage qy,
    checkReceivedNewViewMessage := qy.second.checkReceivedMessage }

def pp0 : LogViewAPI.Parameters :=
  { dir := default, leader0 := 0, duration0 := 0, id := 0, view := 0 }

def pp (params : LogViewAPI.Parameters) : Parameters2 :=
  let el : EphemeralBroadcastAPI.Parameters :=
    { dir := params.dir, leader0 := params.leader0, id := params.id,
        view := params.view }
  let vc : ViewChangeVoteAPI.Parameters :=
    { dir := params.dir, duration0 := params.duration0, id := params.id,
        view := params.view }
  (el, vc)

def edge {Message : Type} :
    ProgramBuilder.Edge Message Parameters2 LogViewAPI.Parameters
      Context2 Query2 LogViewAPI.Context LogViewAPI.Query :=
  ⟨pp0, pp, context, interface⟩

instance instIds : ProofBuilder.Params.Ids LogViewAPI.Parameters :=
  ⟨LogViewAPI.Parameters.dir, LogViewAPI.Parameters.id⟩

theorem pp_ui {dir : Runtime.Directory}
    {params : List (Option LogViewAPI.Parameters)}
    (h : ProofBuilder.Params.UI dir params) :
    ProofBuilder.TreeFrom2ParamsOk (ProofBuilder.Params.UI dir)
      (ProofBuilder.Params.UI dir) (ProofBuilder.mapParams pp params) :=
  ProofBuilder.Params.UI.pair pp (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) h

end LogViewImplementation
