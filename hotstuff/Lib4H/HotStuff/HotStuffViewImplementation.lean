import Framework.Std.Program.JoinProgram2Sum
import Framework.Std.Program.ProgramBuilder
import Lib4.Pbft3.ParamsQuorum
import Lib4H.HotStuff.Block
import Lib4H.HotStuff.HotStuffRoundAPI
import Lib4H.HotStuff.HSViewChangeVoteAPI
import Lib4H.HotStuff.HotStuffViewAPI

open Runtime (Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)

namespace HotStuffViewImplementation

abbrev Parameters2 :=
    HotStuffRoundAPI.Parameters × HSViewChangeVoteAPI.Parameters

abbrev Query2 :=
    JoinProgram2Sum.X2 HotStuffRoundAPI.Query HSViewChangeVoteAPI.Query

abbrev Context2 :=
    JoinProgram2Sum.X2 HotStuffRoundAPI.Context HSViewChangeVoteAPI.Context

def checkCertificate (getView : Unit → View)
    (checkCurrentCertificate : HotStuffRoundAPI.CheckCertificateQ)
    (checkEarlierPrepareCertificate :
        HSViewChangeVoteAPI.CheckPrepareCertificateQ) :
    HSViewChangeVoteAPI.CheckPrepareCertificateQ :=
  fun (cert : ValueCertificate) =>
    let prev := checkEarlierPrepareCertificate cert
    let curr := checkCurrentCertificate cert
    if cert.view = getView () then
      curr
    else
      prev

def routedCheck (qy : Query2)
    (checkEarlier : HSViewChangeVoteAPI.CheckPrepareCertificateQ) :
    HSViewChangeVoteAPI.CheckPrepareCertificateQ :=
  checkCertificate qy.second.getView qy.first.checkCertificate checkEarlier

def proposalEntry (pay : ViewProof) : Option ViewProof :=
  (HotStuffBlock.decodeProposal pay).map (·.entry)

def roundEntry (qy : Query2) (unseal_ : PreprepareAPI.UnsealQ) :
    Option ViewProof :=
  (qy.first.nowEnterView unseal_ (fun () => false)).bind
    (fun x => proposalEntry x.1)

def isMessage (evt : Event) : Bool :=
  match evt with
  | .message .. => true
  | _ => false

def ephemeralBroadcastInterrupt (qy : Query2) (ctx : HotStuffViewAPI.Context)
    (evt : Event) : HotStuffRoundAPI.InterruptQ :=
  fun () =>
    match evt with
    | .interrupt =>
      match ctx.interrupt () with
      | .propose val pay ocert =>
        HotStuffRoundAPI.InterruptR.send (val := val) (proof := pay)
          (ocert := ocert)
      | _ => HotStuffRoundAPI.InterruptR.noop
    | .message .. =>
      match qy.second.nowEnterView
          (routedCheck qy ctx.checkEarlierCertificate) ctx.checkEntry () with
      | some _ =>
        match ctx.interrupt () with
        | .propose val pay ocert =>
          HotStuffRoundAPI.InterruptR.send (val := val) (proof := pay)
            (ocert := ocert)
        | _ => HotStuffRoundAPI.InterruptR.noop
      | none => HotStuffRoundAPI.InterruptR.noop
    | .timeout _ => HotStuffRoundAPI.InterruptR.noop

def viewChangeInterrupt (qy : Query2) (ctx : HotStuffViewAPI.Context)
    (evt : Event) : HSViewChangeVoteAPI.InterruptQ :=
  fun () =>
    match evt with
    | .interrupt =>
      match ctx.interrupt () with
      | .wake proof =>
        HSViewChangeVoteAPI.InterruptR.wake (proof := proof) (val := none)
          (ocert := none)
      | .propose _ pay _ =>
        match proposalEntry pay with
        | some proof =>
          HSViewChangeVoteAPI.InterruptR.wake (proof := proof) (val := none)
            (ocert := none)
        | none => HSViewChangeVoteAPI.InterruptR.noop
      | .noop => HSViewChangeVoteAPI.InterruptR.noop
    | _ =>
      if isMessage evt then
        match roundEntry qy ctx.unseal_ with
        | some proof =>
          HSViewChangeVoteAPI.InterruptR.wake (proof := proof) (val := none)
            (ocert := none)
        | none =>
          let vview := qy.second.nowEnterView
            (routedCheck qy ctx.checkEarlierCertificate) ctx.checkEntry ()
          match vview with
          | some proof =>
            HSViewChangeVoteAPI.InterruptR.wake (proof := proof) (val := none)
              (ocert := none)
          | none => HSViewChangeVoteAPI.InterruptR.noop
      else
        HSViewChangeVoteAPI.InterruptR.noop

def viewChangeContext (qy : Query2) (ctx : HotStuffViewAPI.Context)
    (evt : Event) : HSViewChangeVoteAPI.Context :=
  { interrupt := viewChangeInterrupt qy ctx evt,
    getPrepareCertificate := ctx.getPrepareCertificate,
    checkPrepareCertificate := routedCheck qy ctx.checkEarlierCertificate,
    checkViewProof := ctx.checkEntry,
    left := ctx.left,
    failures := ctx.failures }

def context {Message : Type} (_codec : Codec.Bytes Message)
    (evt : Event) (qy : Query2) (ctx : HotStuffViewAPI.Context) : Context2 :=
  { first := { interrupt := ephemeralBroadcastInterrupt qy ctx evt,
               unseal_ := ctx.unseal_,
               mayVote := ctx.mayVote,
               stopped := fun () => qy.second.checkTimedOut () || ctx.left (),
               retire := RuntimeLibrary.futureFalse },
    second := viewChangeContext (qy := qy) (ctx := ctx) (evt := evt) }

def checkViewChangeCertificate (qy : Query2) (r : HotStuffViewAPI.Reads)
    (proof : ViewProof) :
    RuntimeLibrary.FutureOption (Option (ValueCertificate × ViewValue)) :=
  let f := qy.second.checkReceivedMessage
    (routedCheck qy r.checkEarlierCertificate) proof
  RuntimeLibrary.FutureOption.of fun () =>
    (f ()).map (Option.map (fun x => (x.2, x.1)))

def nowViewChangeCertificate (qy : Query2) (r : HotStuffViewAPI.Reads) :
    Option (ViewProof × Option (ValueCertificate × ViewValue)) :=
  (qy.second.nowSendableMessage (routedCheck qy r.checkEarlierCertificate)
    r.checkEntry ()).map (fun (val, ocert, proof) =>
      (proof, ocert.map (fun c => (c, val))))

def nowProposal (qy : Query2) (r : HotStuffViewAPI.Reads) :
    Option (HotStuffBlock.Block × Option (ValueCertificate × ViewValue)) :=
  (qy.first.nowVoted r.unseal_).bind fun x =>
    (HotStuffBlock.decodeProposal x.1).bind fun p =>
      match p.highQC with
      | none => some (p.block, none)
      | some c =>
        (r.checkEarlierCertificate c ()).map (fun v => (p.block, some (c, v)))

def interface {Message : Type} (_codec : Codec.Bytes Message)
    (_evt : Event) (qy : Query2) : HotStuffViewAPI.Query :=
  { nowPrepare := fun r =>
      qy.first.nowPrepare (HotStuffRoundAPI.checkViewProof r.unseal_),
    nowPrecommit := fun r =>
      qy.first.nowPrecommit (HotStuffRoundAPI.checkViewProof r.unseal_),
    nowCommit := fun r =>
      qy.first.nowCommit (HotStuffRoundAPI.checkViewProof r.unseal_),
    nowViewChangeCertificate := nowViewChangeCertificate qy,
    checkViewChangeCertificate := checkViewChangeCertificate qy,
    checkCertificate := qy.first.checkCertificate,
    checkCommitCertificate := qy.first.checkCommitCertificate,
    nowEnterView := fun r =>
      qy.second.nowEnterView (routedCheck qy r.checkEarlierCertificate)
        r.checkEntry () <|> roundEntry qy r.unseal_,
    nowProposal := nowProposal qy,
    timedOut := qy.second.checkTimedOut }

def pp0 : HotStuffViewAPI.Parameters :=
    { dir := default, leader0 := 0, duration0 := 0, id := 0, view := 0 }

def pp (params : HotStuffViewAPI.Parameters) : Parameters2 :=
  let round : HotStuffRoundAPI.Parameters :=
    { dir := params.dir, leader0 := params.leader0, id := params.id,
        view := params.view }
  let vc : HSViewChangeVoteAPI.Parameters :=
    { dir := params.dir, duration0 := params.duration0, id := params.id,
        view := params.view }
  (round, vc)

def edge {Message : Type} :
    ProgramBuilder.Edge Message Parameters2 HotStuffViewAPI.Parameters
      Context2 Query2 HotStuffViewAPI.Context HotStuffViewAPI.Query :=
  ⟨pp0, pp, context, interface⟩

instance instIds : ProofBuilder.Params.Ids HotStuffViewAPI.Parameters :=
  ⟨HotStuffViewAPI.Parameters.dir, HotStuffViewAPI.Parameters.id⟩

local instance instIdsRound :
    ProofBuilder.Params.Ids HotStuffRoundAPI.Parameters :=
  ⟨HotStuffRoundAPI.Parameters.dir, HotStuffRoundAPI.Parameters.id⟩

local instance instIdsVote :
    ProofBuilder.Params.Ids HSViewChangeVoteAPI.Parameters :=
  ⟨HSViewChangeVoteAPI.Parameters.dir, HSViewChangeVoteAPI.Parameters.id⟩

theorem pp_ui {dir : Runtime.Directory}
    {params : List (Option HotStuffViewAPI.Parameters)}
    (h : ProofBuilder.Params.UI dir params) :
    ProofBuilder.TreeFrom2ParamsOk (ProofBuilder.Params.UI dir)
      (ProofBuilder.Params.UI dir) (ProofBuilder.mapParams pp params) :=
  ProofBuilder.Params.UI.pair pp (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) h

end HotStuffViewImplementation
