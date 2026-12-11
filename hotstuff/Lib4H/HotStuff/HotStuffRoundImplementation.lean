import Framework.Std.Program.JoinProgram2Sum
import Framework.Std.Program.JoinProgram3
import Framework.Std.Program.ProgramBuilder
import Lib4.Pbft3.ParamsQuorum
import Lib4.Pbft3.PreprepareImplementation
import Lib4H.HotStuff.HotStuffRoundAPI

open Runtime (Event Future)
open ProtocolDefinitions (ViewValue ViewProof ValueCertificate)

namespace HotStuffRoundImplementation

abbrev Parameters4 :=
  PreprepareAPI.Parameters ×
    ((RelayedVoteAPI.Parameters × RelayedVoteAPI.Parameters) ×
      RelayedVoteAPI.Parameters)

abbrev Query4 :=
  JoinProgram2Sum.X2 PreprepareAPI.Query
    (JoinProgram3.X3 RelayedVoteAPI.Query RelayedVoteAPI.Query
      RelayedVoteAPI.Query)

abbrev Context4 :=
  JoinProgram2Sum.X2 PreprepareAPI.Context
    (JoinProgram3.X3 RelayedVoteAPI.Context RelayedVoteAPI.Context
      RelayedVoteAPI.Context)

def interruptWake (ctrl : HotStuffRoundAPI.InterruptR)
    (unseal_ : PreprepareAPI.UnsealQ) : RelayedVoteAPI.InterruptR :=
  match ctrl with
  | .send val proof ocert =>
    EphemeralVoteAPI.InterruptR.wake (proof := proof) (val := val)
      (ocert := ocert)
  | .wake proof =>
    match unseal_ proof () with
    | some (val, ocert) =>
      EphemeralVoteAPI.InterruptR.wake (proof := proof) (val := val)
        (ocert := ocert)
    | none =>
      EphemeralVoteAPI.InterruptR.wake (proof := proof) (val := none)
        (ocert := none)
  | .noop =>
    let proof : ViewProof := ByteArray.empty
    match unseal_ proof () with
    | some (val, ocert) =>
      EphemeralVoteAPI.InterruptR.wake (proof := proof) (val := val)
        (ocert := ocert)
    | none =>
      EphemeralVoteAPI.InterruptR.wake (proof := proof) (val := none)
        (ocert := none)

def isWakeInterrupt (ctx : HotStuffRoundAPI.Context) (evt : Event) : Bool :=
  match evt with
  | .interrupt =>
    match ctx.interrupt () with
    | .send .. => true
    | .wake _ => true
    | .noop => false
  | _ => false

def isMessage (evt : Event) : Bool :=
  match evt with
  | .message .. => true
  | _ => false

def enterEither (q1 q2 : RelayedVoteAPI.Query)
    (unseal_ : PreprepareAPI.UnsealQ) :
    Option (ViewProof × ViewValue × Option ValueCertificate) :=
  match q1.nowEnterView unseal_ with
  | some v => some v
  | none => q2.nowEnterView unseal_

def prepareInterruptHelper (qy : Query4) (ctx : HotStuffRoundAPI.Context)
    (evt : Event) : RelayedVoteAPI.InterruptR :=
  if isWakeInterrupt ctx evt then
    interruptWake (ctx.interrupt ()) ctx.unseal_
  else
    let cview :=
      if isMessage evt then enterEither qy.second.p qy.second.c ctx.unseal_
      else none
    match cview with
    | some (proof, val, ocert) =>
      EphemeralVoteAPI.InterruptR.wake (proof := proof) (val := val)
        (ocert := ocert)
    | none =>
      if !ctx.stopped () then
        match qy.first.nowSendableMessage ctx.unseal_ () with
        | some (val, ocert, pay) =>
          if ctx.mayVote pay then EphemeralVoteAPI.InterruptR.send val pay
          else
            EphemeralVoteAPI.InterruptR.wake (proof := pay) (val := val)
              (ocert := ocert)
        | none => EphemeralVoteAPI.InterruptR.noop
      else
        EphemeralVoteAPI.InterruptR.noop

def laterInterruptHelper (qy : Query4) (prev e1 e2 : RelayedVoteAPI.Query)
    (ctx : HotStuffRoundAPI.Context) (evt : Event) :
    RelayedVoteAPI.InterruptR :=
  if isWakeInterrupt ctx evt then
    interruptWake (ctx.interrupt ()) ctx.unseal_
  else
    let cert :=
      if !ctx.stopped () then
        prev.nowSendableMessage (HotStuffRoundAPI.checkViewProof ctx.unseal_)
      else none
    match cert with
    | some (val, proof, _) => EphemeralVoteAPI.InterruptR.send val proof
    | none =>
      let pview :=
        if isMessage evt then enterEither e1 e2 ctx.unseal_ else none
      match pview with
      | some (proof, val, ocert) =>
        EphemeralVoteAPI.InterruptR.wake (proof := proof) (val := val)
          (ocert := ocert)
      | none =>
        if ctx.stopped () then EphemeralVoteAPI.InterruptR.noop
        else
          match qy.first.nowSendableMessage ctx.unseal_ () with
          | some (val, ocert, pay) =>
            EphemeralVoteAPI.InterruptR.wake (proof := pay) (val := val)
              (ocert := ocert)
          | none => EphemeralVoteAPI.InterruptR.noop

def precommitInterruptHelper (qy : Query4) (ctx : HotStuffRoundAPI.Context)
    (evt : Event) : RelayedVoteAPI.InterruptR :=
  laterInterruptHelper qy qy.second.pp qy.second.pp qy.second.c ctx evt

def commitInterruptHelper (qy : Query4) (ctx : HotStuffRoundAPI.Context)
    (evt : Event) : RelayedVoteAPI.InterruptR :=
  laterInterruptHelper qy qy.second.p qy.second.pp qy.second.p ctx evt

def prepareInterrupt (qy : Query4) (ctx : HotStuffRoundAPI.Context)
    (evt : Event) : RelayedVoteAPI.InterruptQ :=
  fun () => prepareInterruptHelper qy ctx evt

def precommitInterrupt (qy : Query4) (ctx : HotStuffRoundAPI.Context)
    (evt : Event) : RelayedVoteAPI.InterruptQ :=
  fun () => precommitInterruptHelper qy ctx evt

def commitInterrupt (qy : Query4) (ctx : HotStuffRoundAPI.Context)
    (evt : Event) : RelayedVoteAPI.InterruptQ :=
  fun () => commitInterruptHelper qy ctx evt

def preprepareInterrupt (ctx : HotStuffRoundAPI.Context)
    (evt : Event) : PreprepareAPI.InterruptQ :=
  fun () =>
    match evt with
    | .interrupt =>
      match ctx.interrupt () with
      | .send val proof ocert =>
        PreprepareAPI.InterruptR.send (val := val)
            (ocert := ocert) (pay := proof)
      | _ => PreprepareAPI.InterruptR.noop
    | _ => PreprepareAPI.InterruptR.noop

def preprepareContext (ctx : HotStuffRoundAPI.Context)
    (evt : Event) : PreprepareAPI.Context :=
  { interrupt := preprepareInterrupt ctx evt, unseal_ := ctx.unseal_,
      retire := ctx.retire }

def prepareContext (qy : Query4) (ctx : HotStuffRoundAPI.Context)
    (evt : Event) : RelayedVoteAPI.Context :=
  { interrupt := prepareInterrupt qy ctx evt, unseal_ := ctx.unseal_,
      retire := ctx.retire, hold := RuntimeLibrary.futureFalse }

def precommitContext (qy : Query4) (ctx : HotStuffRoundAPI.Context)
    (evt : Event) : RelayedVoteAPI.Context :=
  { interrupt := precommitInterrupt qy ctx evt, unseal_ := ctx.unseal_,
      retire := ctx.retire, hold := RuntimeLibrary.futureFalse }

def commitContext (qy : Query4) (ctx : HotStuffRoundAPI.Context)
    (evt : Event) : RelayedVoteAPI.Context :=
  { interrupt := commitInterrupt qy ctx evt, unseal_ := ctx.unseal_,
      retire := ctx.retire, hold := RuntimeLibrary.futureFalse }

def context {Message : Type} (_codec : Codec.Bytes Message)
    (evt : Event) (qy : Query4) (ctx : HotStuffRoundAPI.Context) : Context4 :=
  { first := preprepareContext ctx evt,
    second :=
      { pp := prepareContext qy ctx evt, p := precommitContext qy ctx evt,
        c := commitContext qy ctx evt } }

def nowPrepare (nowSendableMessage : HotStuffRoundAPI.CheckViewProofQ → Option
      (ViewValue × ViewProof × ValueCertificate))
    (pfcheck : HotStuffRoundAPI.CheckViewProofQ) : Option
      (ValueCertificate × ViewValue) :=
  match nowSendableMessage pfcheck with
  | some (val, _, cert) => some (cert, val)
  | none => none

def nowEnterView (getViewProofp : RuntimeLibrary.FutureOption ViewProof)
    (nowEnterViewpp : PreprepareAPI.UnsealQ → RuntimeLibrary.FutureOption
      (ViewValue × Option ValueCertificate × ViewProof))
    (nowEnterViewp nowEnterViewpc nowEnterViewc : PreprepareAPI.UnsealQ →
      Option (ViewProof × ViewValue × Option ValueCertificate))
    (unseal_ : PreprepareAPI.UnsealQ) (checkTimedOut : Future) :
    Option (ViewProof × ViewValue × Option ValueCertificate) :=
  if (getViewProofp ()).isSome then none
  else
    match nowEnterViewp unseal_ with
    | some v => some v
    | none =>
      match nowEnterViewpc unseal_ with
      | some v => some v
      | none =>
        match nowEnterViewc unseal_ with
        | some v => some v
        | none =>
          match nowEnterViewpp unseal_ () with
          | some (val, ocert, pay) =>
            if !checkTimedOut () then some (pay, val, ocert) else none
          | none => none

def nowVoted (nowSendablepp : PreprepareAPI.UnsealQ →
      RuntimeLibrary.FutureOption
        (ViewValue × Option ValueCertificate × ViewProof))
    (unseal_ : PreprepareAPI.UnsealQ) :
    Option (ViewProof × ViewValue × Option ValueCertificate) :=
  match nowSendablepp unseal_ () with
  | some (val, ocert, pay) => some (pay, val, ocert)
  | none => none

def anyPhase (c1 c2 c3 : HotStuffRoundAPI.CheckCertificateQ) :
    HotStuffRoundAPI.CheckCertificateQ :=
  fun cert => RuntimeLibrary.FutureOption.of fun () =>
    match c1 cert () with
    | some v => some v
    | none =>
      match c2 cert () with
      | some v => some v
      | none => c3 cert ()

def interface {Message : Type} (_codec : Codec.Bytes Message)
    (_evt : Event) (qy : Query4) : HotStuffRoundAPI.Query :=
  { currentLeader := qy.first.currentLeader,
    getPrepareCertificate := qy.second.pp.getCertificate,
    checkPrepareCertificate := qy.second.pp.checkCertificate,
    getPrecommitCertificate := qy.second.p.getCertificate,
    checkPrecommitCertificate := qy.second.p.checkCertificate,
    getCommitCertificate := qy.second.c.getCertificate,
    checkCommitCertificate := qy.second.c.checkCertificate,
    checkCertificate := anyPhase qy.second.pp.checkCertificate
      qy.second.p.checkCertificate qy.second.c.checkCertificate,
    nowPrepare := nowPrepare qy.second.pp.nowSendableMessage,
    nowPrecommit := nowPrepare qy.second.p.nowSendableMessage,
    nowCommit := nowPrepare qy.second.c.nowSendableMessage,
    nowEnterView := nowEnterView qy.second.p.getViewProof
      qy.first.nowSendableMessage qy.second.pp.nowEnterView
      qy.second.p.nowEnterView qy.second.c.nowEnterView,
    nowVoted := nowVoted qy.first.nowSendableMessage,
    isCommitted := qy.second.c.hasCertificate }

def pp0 : HotStuffRoundAPI.Parameters :=
  { dir := default, leader0 := 0, id := 0, view := 0 }

def pp (params : HotStuffRoundAPI.Parameters) : Parameters4 :=
  let pp : PreprepareAPI.Parameters :=
    { dir := params.dir, leader0 := params.leader0, id := params.id,
        view := params.view }
  let e : RelayedVoteAPI.Parameters :=
    { dir := params.dir, leader0 := params.leader0, id := params.id,
        view := params.view }
  (pp, ((e, e), e))

def edge {Message : Type} :
    ProgramBuilder.Edge Message Parameters4 HotStuffRoundAPI.Parameters
      Context4 Query4 HotStuffRoundAPI.Context HotStuffRoundAPI.Query :=
  { pp0 := HotStuffRoundImplementation.pp0, pp :=
      HotStuffRoundImplementation.pp, ctx := context, qy := interface }

instance instIds : ProofBuilder.Params.Ids HotStuffRoundAPI.Parameters :=
  ⟨HotStuffRoundAPI.Parameters.dir, HotStuffRoundAPI.Parameters.id⟩

local instance rvIds : ProofBuilder.Params.Ids RelayedVoteAPI.Parameters :=
  ⟨RelayedVoteAPI.Parameters.dir, RelayedVoteAPI.Parameters.id⟩

theorem pp_ui {dir : Runtime.Directory}
    {params : List (Option HotStuffRoundAPI.Parameters)}
    (h : ProofBuilder.Params.UI dir params) : ProofBuilder.TreeFrom2ParamsOk
      (ProofBuilder.Params.UIE dir) (ProofBuilder.TreeFrom2ParamsOk
        (ProofBuilder.TreeFrom2ParamsOk (ProofBuilder.Params.UI dir)
          (ProofBuilder.Params.UI dir)) (ProofBuilder.Params.UI dir))
      (ProofBuilder.mapParams pp params) := by
  simp only [ProofBuilder.TreeFrom2ParamsOk,
    ProofBuilder.Params.computeParams0_map,
    ProofBuilder.Params.computeParams1_map,
    ProofBuilder.Params.mapParams_map, List.map_map, Option.map_comp_map]
  exact ⟨(h.map (fun a => (pp a).1) (fun _ => rfl) (fun _ => rfl)).uie,
    ⟨⟨h.map (fun a => (pp a).2.1.1) (fun _ => rfl) (fun _ => rfl),
      h.map (fun a => (pp a).2.1.2) (fun _ => rfl) (fun _ => rfl)⟩,
      h.map (fun a => (pp a).2.2) (fun _ => rfl) (fun _ => rfl)⟩⟩

end HotStuffRoundImplementation
