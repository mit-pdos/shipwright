import Framework.Std.Program.JoinProgram3
import Framework.Std.Program.ProgramBuilder
import Lib4.Pbft3.EphemeralBroadcastAPI
import Lib4.Pbft3.ParamsQuorum
import Lib4.Pbft3.PreprepareImplementation
import Lib4.Pbft3.EphemeralVoteImplementation

open Runtime (Event Future)
open ProtocolDefinitions (ViewValue ViewProof ValueCertificate)

namespace EphemeralBroadcastImplementation

abbrev Parameters3 :=
  (PreprepareAPI.Parameters × EphemeralVoteAPI.Parameters) ×
    EphemeralVoteAPI.Parameters

abbrev Query3 :=
  JoinProgram3.X3 PreprepareAPI.Query EphemeralVoteAPI.Query
    EphemeralVoteAPI.Query

abbrev Context3 :=
  JoinProgram3.X3 PreprepareAPI.Context EphemeralVoteAPI.Context
    EphemeralVoteAPI.Context

def interruptWake (ctrl : EphemeralBroadcastAPI.InterruptR)
    (unseal_ : PreprepareAPI.UnsealQ) : EphemeralVoteAPI.InterruptR :=
  let proof : ViewProof := match ctrl with
    | .wake proof => proof
    | .send _ proof _ => proof
    | .noop => ByteArray.empty
  let ores := unseal_ proof ()
  match ctrl with
  | .send val proof ocert =>
    EphemeralVoteAPI.InterruptR.wake (proof := proof) (val := val)
        (ocert := ocert)
  | _ =>
    if ores.isSome then
      EphemeralVoteAPI.InterruptR.wake (proof := proof) (val := ores.get!.1)
        (ocert := ores.get!.2)
    else
      EphemeralVoteAPI.InterruptR.wake (proof := proof) (val := none)
          (ocert := none)

@[inline]
def prepareInterruptHelper (qy : Query3) (ctx : EphemeralBroadcastAPI.Context)
    (evt : Event) : EphemeralVoteAPI.InterruptR :=
  let ctrl := ctx.interrupt ()
  let cview := qy.c.nowEnterView ctx.unseal_
  if (match evt with | .interrupt => true | _ => false) &&
      (match ctrl with | .send .. => true | .wake _ =>
                        true | .noop => false) then
    interruptWake ctrl ctx.unseal_
  else if (match evt with | .message .. => true | _ => false) &&
        cview.isSome then
    EphemeralVoteAPI.InterruptR.wake (proof := cview.get!.1)
      (val := cview.get!.2.1) (ocert := cview.get!.2.2)
  else if !ctx.checkTimedOut () then
    let send := qy.pp.nowSendableMessage ctx.unseal_ ()
    if send.isSome then
      EphemeralVoteAPI.InterruptR.send send.get!.1 send.get!.2.2
    else
      EphemeralVoteAPI.InterruptR.noop
  else
    EphemeralVoteAPI.InterruptR.noop

@[inline]
def commitInterruptHelper (qy : Query3) (ctx : EphemeralBroadcastAPI.Context)
    (evt : Event) : EphemeralVoteAPI.InterruptR :=
  let ctrl := ctx.interrupt ()
  let pview := qy.p.nowEnterView ctx.unseal_
  let ppsend := qy.pp.nowSendableMessage ctx.unseal_ ()
  if (match evt with | .interrupt => true | _ => false) &&
      (match ctrl with | .send .. => true | .wake _ =>
                        true | .noop => false) then
    interruptWake ctrl ctx.unseal_
  else if (match evt with | .message .. => true | _ => false) &&
        pview.isSome then
    EphemeralVoteAPI.InterruptR.wake (proof := pview.get!.1)
      (val := pview.get!.2.1) (ocert := pview.get!.2.2)
  else if !ctx.checkTimedOut () then
    let send := qy.p.nowSendableMessage
        (EphemeralBroadcastAPI.checkViewProof ctx.unseal_)
    if ppsend.isSome then
      EphemeralVoteAPI.InterruptR.wake (proof := ppsend.get!.2.2)
        (val := ppsend.get!.1) (ocert := ppsend.get!.2.1)
    else if send.isSome then
      EphemeralVoteAPI.InterruptR.send send.get!.1 send.get!.2.1
    else
      EphemeralVoteAPI.InterruptR.noop
  else
    EphemeralVoteAPI.InterruptR.noop

@[inline]
def prepareInterrupt (qy : Query3) (ctx : EphemeralBroadcastAPI.Context)
    (evt : Event) : EphemeralVoteAPI.InterruptQ :=
  fun () => prepareInterruptHelper qy ctx evt

@[inline]
def commitInterrupt (qy : Query3) (ctx : EphemeralBroadcastAPI.Context)
    (evt : Event) : EphemeralVoteAPI.InterruptQ :=
  fun () => commitInterruptHelper qy ctx evt

@[inline]
def preprepareInterrupt (ctx : EphemeralBroadcastAPI.Context)
    (evt : Event) : PreprepareAPI.InterruptQ :=
  fun () =>
    match evt with
    | .interrupt =>
      let ctrl := ctx.interrupt ()
      match ctrl with
      | .send val proof ocert =>
        PreprepareAPI.InterruptR.send (val := val)
            (ocert := ocert) (pay := proof)
      | _ => PreprepareAPI.InterruptR.noop
    | _ => PreprepareAPI.InterruptR.noop

@[inline]
def preprepareContext (ctx : EphemeralBroadcastAPI.Context)
    (evt : Event) : PreprepareAPI.Context :=
  { interrupt := preprepareInterrupt ctx evt, unseal_ := ctx.unseal_,
      retire := ctx.retire }

@[inline]
def prepareContext (qy : Query3) (ctx : EphemeralBroadcastAPI.Context)
    (evt : Event) : EphemeralVoteAPI.Context :=
  { interrupt := prepareInterrupt qy ctx evt, unseal_ := ctx.unseal_,
      retire := ctx.retire, hold := ctx.hold }

@[inline]
def commitContext (qy : Query3) (ctx : EphemeralBroadcastAPI.Context)
    (evt : Event) : EphemeralVoteAPI.Context :=
  { interrupt := commitInterrupt qy ctx evt, unseal_ := ctx.unseal_,
      retire := ctx.retire, hold := ctx.hold, dhint := qy.p.sendDigest }

@[inline]
def context {Message : Type} (_codec : Codec.Bytes Message)
    (evt : Event) (qy : Query3) (ctx : EphemeralBroadcastAPI.Context) :
    Context3 :=
  { pp := preprepareContext ctx evt, p := prepareContext qy ctx evt, c :=
      commitContext qy ctx evt }

structure UnsealBox where
  fn : PreprepareAPI.UnsealQ

def memoUnseal (u : PreprepareAPI.UnsealQ)
    (key : Option ViewProof) : UnsealBox :=
  match key with
  | none => { fn := u }
  | some pay0 =>
    let t := Thunk.mk (fun () => u pay0 ())
    { fn := fun (pay : ViewProof) =>
        if withPtrEq pay pay0 (fun () => pay == pay0)
            (fun h => by subst h; exact beq_self_eq_true _) then
          (fun () => t.get)
        else u pay }

theorem memoUnseal_fn (u : PreprepareAPI.UnsealQ) (key : Option ViewProof) :
    (memoUnseal u key).fn = u := by
  match key with
  | none => rfl
  | some pay0 =>
    funext pay
    simp only [memoUnseal, withPtrEq]
    by_cases h : pay = pay0
    · subst h
      simp only [beq_self_eq_true, ite_true]
      ext u0 : 2
      cases u0
      rfl
    · have hb : (pay == pay0) = false := by simpa using h
      simp only [hb, Bool.false_eq_true, ite_false]

def preprepareKey {V : Type} (codec : Codec.Bytes
      (JoinProgram3.U3 PreprepareImplementation.Message V V))
    (evt : Event) : Option ViewProof :=
  match evt with
  | .message msg _ =>
    match codec.dec msg with
    | some (.preprepare (.proposal pay)) => some pay
    | _ => none
  | _ => none

@[inline]
def contextFast {V : Type} (codec : Codec.Bytes
      (JoinProgram3.U3 PreprepareImplementation.Message V V))
    (evt : Event) (qy : Query3) (ctx : EphemeralBroadcastAPI.Context) :
    Context3 :=
  context codec evt qy
    { ctx with
      unseal_ := (memoUnseal ctx.unseal_ (preprepareKey codec evt)).fn }

theorem contextFast_eq {V : Type} : @contextFast V = @context
      (JoinProgram3.U3 PreprepareImplementation.Message V V) := by
  funext codec evt qy ctx
  simp only [contextFast, memoUnseal_fn]

def nowPrepare
    (nowSendableMessage : EphemeralBroadcastAPI.CheckViewProofQ → Option
      (ViewValue × ViewProof × ValueCertificate))
    (pfcheck : EphemeralBroadcastAPI.CheckViewProofQ) : Option
      (ValueCertificate × ViewValue) :=
  let fok := nowSendableMessage pfcheck
  let res := fok
  if res.isSome then
    some (res.get!.2.2, res.get!.1)
  else
    none

def nowCommit
    (nowSendableMessage : EphemeralBroadcastAPI.CheckViewProofQ → Option
      (ViewValue × ViewProof × ValueCertificate))
    (pfcheck : EphemeralBroadcastAPI.CheckViewProofQ) : Option ViewValue :=
  let fok := nowSendableMessage pfcheck
  let res := fok
  if res.isSome then
    some res.get!.1
  else
    none

@[inline]
def nowEnterView (getViewProofp : RuntimeLibrary.FutureOption ViewProof)
    (nowEnterViewpp : PreprepareAPI.UnsealQ → RuntimeLibrary.FutureOption
      (ViewValue × Option ValueCertificate × ViewProof))
    (nowEnterViewp : PreprepareAPI.UnsealQ → Option (ViewProof × ViewValue ×
        Option ValueCertificate)) (nowEnterViewc : PreprepareAPI.UnsealQ →
      Option (ViewProof × ViewValue × Option ValueCertificate))
    (unseal_ : PreprepareAPI.UnsealQ) (checkTimedOut : Future) :
    Option (ViewProof × ViewValue × Option ValueCertificate) :=
  let oppview := nowEnterViewpp unseal_
  let opview := nowEnterViewp unseal_
  let ocview := nowEnterViewc unseal_
  let ppview := oppview ()
  let pview := opview
  let cview := ocview

  if pview.isSome then
    pview
  else if cview.isSome then
    cview

  else if ppview.isSome && !checkTimedOut () && (getViewProofp ()).isNone then
    some (ppview.get!.2.2, ppview.get!.1, ppview.get!.2.1)

  else
    none

def interface {Message : Type} (_codec : Codec.Bytes Message)
    (_evt : Event) (qy : Query3) : EphemeralBroadcastAPI.Query :=
  { currentLeader := qy.pp.currentLeader,
    getPrepareCertificate := qy.p.getCertificate,
    checkPrepareCertificate := qy.p.checkCertificate,
    checkCommitCertificate := qy.c.checkCertificate,
    nowPrepare :=
      EphemeralBroadcastImplementation.nowPrepare qy.p.nowSendableMessage,
    nowCommit :=
      EphemeralBroadcastImplementation.nowCommit qy.c.nowSendableMessage,
    nowEnterView := EphemeralBroadcastImplementation.nowEnterView
      qy.p.getViewProof qy.pp.nowSendableMessage qy.p.nowEnterView
      qy.c.nowEnterView,
    isCommitted := qy.c.hasCertificate,
    getCommitCertificate := qy.c.getCertificate }

def pp0 : EphemeralBroadcastAPI.Parameters :=
    { dir := default, leader0 := 0, id := 0, view := 0 }

def pp (params : EphemeralBroadcastAPI.Parameters) : Parameters3 :=
  let pp : PreprepareAPI.Parameters :=
    { dir := params.dir, leader0 := params.leader0, id := params.id,
        view := params.view }
  let e : EphemeralVoteAPI.Parameters :=
    { dir := params.dir, id := params.id, view := params.view }
  ((pp, e), e)

@[inline]
def edge {Message : Type} :
    ProgramBuilder.Edge Message Parameters3 EphemeralBroadcastAPI.Parameters
      Context3 Query3
      EphemeralBroadcastAPI.Context EphemeralBroadcastAPI.Query :=
  { pp0 := EphemeralBroadcastImplementation.pp0, pp :=
      EphemeralBroadcastImplementation.pp, ctx := context, qy := interface }

def edgeFast {V : Type} :
    ProgramBuilder.Edge (JoinProgram3.U3 PreprepareImplementation.Message V V)
      Parameters3 EphemeralBroadcastAPI.Parameters Context3 Query3
      EphemeralBroadcastAPI.Context EphemeralBroadcastAPI.Query :=
  { pp0 := EphemeralBroadcastImplementation.pp0, pp :=
      EphemeralBroadcastImplementation.pp, ctx := contextFast, qy := interface }

theorem edgeFast_eq {V : Type} : @edgeFast V =
      @edge (JoinProgram3.U3 PreprepareImplementation.Message V V) := by
  simp only [edgeFast, edge, contextFast_eq]

instance instIds : ProofBuilder.Params.Ids EphemeralBroadcastAPI.Parameters :=
  ⟨EphemeralBroadcastAPI.Parameters.dir, EphemeralBroadcastAPI.Parameters.id⟩

theorem pp_ui {dir : Runtime.Directory}
    {params : List (Option EphemeralBroadcastAPI.Parameters)}
    (h : ProofBuilder.Params.UI dir params) : ProofBuilder.TreeFrom2ParamsOk
      (ProofBuilder.TreeFrom2ParamsOk (ProofBuilder.Params.UIE dir)
          (ProofBuilder.Params.UI dir))
      (ProofBuilder.Params.UI dir) (ProofBuilder.mapParams pp params) :=
  let ⟨⟨h1, h2⟩, h3⟩ := ProofBuilder.Params.UI.triple pp (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) h
  ⟨⟨h1.uie, h2⟩, h3⟩

end EphemeralBroadcastImplementation
