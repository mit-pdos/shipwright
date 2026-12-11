import Framework.Std.Program.ProgramBuilder
import Lib4.Pbft3.EphemeralLogAPI
import Lib4.Pbft3.ParamsQuorum
import Lib4.Pbft3.EphemeralBroadcastImplementation

open Runtime (Event Future)
open ProtocolDefinitions (SeqNum ViewValue ViewProof ValueCertificate)

namespace EphemeralLogImplementation

def pp0 (params : EphemeralBroadcastAPI.Parameters) :
    EphemeralLogAPI.Parameters :=
  params

def pp (_num : SeqNum)
    (params : EphemeralLogAPI.Parameters) : EphemeralBroadcastAPI.Parameters :=
  params

def interruptContext (_qy : ProgramBuilder.NatQuery EphemeralBroadcastAPI.Query)
    (ctx : EphemeralLogAPI.Context) (num : SeqNum) :
    EphemeralBroadcastAPI.InterruptQ :=
  fun () =>
    let ctrl := ctx.interrupt ()
    match ctrl with
    | .send cnum val proof ocert =>
      if cnum = num then
        EphemeralBroadcastAPI.InterruptR.send (val := val) (proof := proof)
            (ocert := ocert)
      else
        EphemeralBroadcastAPI.InterruptR.noop
    | .wake cnum proof =>
      if cnum = num then
        EphemeralBroadcastAPI.InterruptR.wake (proof := proof)
      else
        EphemeralBroadcastAPI.InterruptR.noop
    | .noop => EphemeralBroadcastAPI.InterruptR.noop

def contextMap {Message : Type} (_codec : Codec.Bytes (SeqNum × Message))
    (_evt : Event) (qy : ProgramBuilder.NatQuery EphemeralBroadcastAPI.Query)
    (ctx : EphemeralLogAPI.Context) (num : SeqNum) :
    EphemeralBroadcastAPI.Context :=
  { interrupt := interruptContext qy ctx num,
    unseal_ := ctx.unseal_,
    checkTimedOut := ctx.checkTimedOut,
    retire := RuntimeLibrary.futureFalse,
    hold := RuntimeLibrary.futureFalse }

def windowEntries (num : SeqNum) (size : SeqNum) : List SeqNum :=
  if size = 0 then
    []
  else
    [num] ++ windowEntries (num+1) (size-1)
termination_by size
decreasing_by unfold SeqNum at *; omega

def contextEntries {Message : Type} (codec : Codec.Bytes (SeqNum × Message))
    (evt : Event) (_qy : ProgramBuilder.NatQuery EphemeralBroadcastAPI.Query)
    (ctx : EphemeralLogAPI.Context) : List SeqNum :=
  match evt with
  | .message emsg _ =>
    let omsg := codec.dec emsg
    match omsg with
    | some v => [v.1, v.1 + 1]
    | none => []
  | _ =>
    let window := windowEntries 0 EphemeralLogAPI.logWindow
    let ctrl := ctx.interrupt ()
    match ctrl with
    | .wake num _ | .send num _ _ _ =>
      if num ≥ EphemeralLogAPI.logWindow then
        [num] ++ window
      else
        window
    | .noop => window

def context {Message : Type} (codec : Codec.Bytes (SeqNum × Message))
    (evt : Event) (qy : ProgramBuilder.NatQuery EphemeralBroadcastAPI.Query)
    (ctx : EphemeralLogAPI.Context) : JoinProgram.MapContext SeqNum
      EphemeralBroadcastAPI.Context :=
  { iter := contextEntries codec evt qy ctx, kctx :=
      contextMap codec evt qy ctx }

def nextUnusedHelper (qy : ProgramBuilder.NatQuery EphemeralBroadcastAPI.Query)
    (num : SeqNum) (budget : Nat) : SeqNum :=
  if budget = 0 then
    num
  else if !(qy.fn num).isCommitted () then
    num
  else
    nextUnusedHelper qy (num+1) (budget-1)
termination_by budget

def nextUnusedImpl (qy : ProgramBuilder.NatQuery EphemeralBroadcastAPI.Query)
    (_ : Unit) : SeqNum :=
  nextUnusedHelper qy 0 EphemeralLogAPI.logWindow

def getPrepareCertificateHelper
    (qy : ProgramBuilder.NatQuery EphemeralBroadcastAPI.Query)
    (num : SeqNum) (budget : Nat) : Option (ValueCertificate × ViewValue) :=
  if budget = 0 then
    none
  else
    let rest := getPrepareCertificateHelper qy (num+1) (budget-1)
    let here := (qy.fn num).getPrepareCertificate ()
    if rest.isSome && (rest.get!.2.isSome || here.isNone) then
      rest
    else
      here
termination_by budget

def getPrepareCertificateImpl
    (qy : ProgramBuilder.NatQuery EphemeralBroadcastAPI.Query) :
    ViewChangeVoteAPI.GetPrepareCertificateQ :=
  fun () => getPrepareCertificateHelper qy 0 EphemeralLogAPI.logWindow

def entryOf {Message : Type} (codec : Codec.Bytes (SeqNum × Message))
    (cert : ValueCertificate) : Option SeqNum :=
  let res := codec.dec cert.votedata
  match res with
  | some v => some v.1
  | none => none

def checkPrepareCertificateHelper {Message : Type}
    (codec : Codec.Bytes (SeqNum × Message))
    (qy : ProgramBuilder.NatQuery EphemeralBroadcastAPI.Query)
    (cert : ValueCertificate) : RuntimeLibrary.FutureOption ViewValue :=
  let onum := entryOf codec cert
  if onum.isSome then
    (qy.fn onum.get!).checkPrepareCertificate cert
  else
    RuntimeLibrary.futureNone

def checkPrepareCertificateImpl {Message : Type}
    (codec : Codec.Bytes (SeqNum × Message))
    (qy : ProgramBuilder.NatQuery EphemeralBroadcastAPI.Query) :
    ViewChangeVoteAPI.CheckPrepareCertificateQ :=
  fun (cert : ValueCertificate) => checkPrepareCertificateHelper codec qy cert

def nowCommitHelper {Message : Type} (codec : Codec.Bytes (SeqNum × Message))
    (evt : Event) (qy : ProgramBuilder.NatQuery EphemeralBroadcastAPI.Query)
    (unseal_ : EphemeralLogAPI.UnsealQ) : Option (SeqNum × ViewValue) :=
  match evt with
  | .message emsg _ =>
    let omsg := codec.dec emsg
    match omsg with
    | some m =>
      let res :=
          (qy.fn m.1).nowCommit (EphemeralBroadcastAPI.checkViewProof unseal_)
      if res.isSome then
        some (m.1, res.get!)
      else
        none
    | none => none
  | _ => none

def nowCommitImpl {Message : Type} (codec : Codec.Bytes (SeqNum × Message))
    (evt : Event) (qy : ProgramBuilder.NatQuery EphemeralBroadcastAPI.Query)
    (unseal_ : EphemeralLogAPI.UnsealQ) : Option (SeqNum × ViewValue) :=
  nowCommitHelper codec evt qy unseal_

def nowEnterViewHelper {Message : Type} (codec : Codec.Bytes (SeqNum × Message))
    (evt : Event) (qy : ProgramBuilder.NatQuery EphemeralBroadcastAPI.Query)
    (unseal_ : EphemeralLogAPI.UnsealQ) (checkTimedOut : Future) :
    Option (SeqNum × ViewProof × ViewValue × Option ValueCertificate) :=
  match evt with
  | .message emsg _ =>
    let omsg := codec.dec emsg
    match omsg with
    | some m =>
      let res := (qy.fn m.1).nowEnterView unseal_ checkTimedOut
      if res.isSome then
        some (m.1, res.get!.1, res.get!.2.1, res.get!.2.2)
      else
        none
    | none => none
  | _ => none

def nowEnterViewImpl {Message : Type} (codec : Codec.Bytes (SeqNum × Message))
    (evt : Event) (qy : ProgramBuilder.NatQuery EphemeralBroadcastAPI.Query)
    (unseal_ : EphemeralLogAPI.UnsealQ) (checkTimedOut : Future) :
    Option (SeqNum × ViewProof × ViewValue × Option ValueCertificate) :=
  nowEnterViewHelper codec evt qy unseal_ checkTimedOut

def interface {Message : Type} (codec : Codec.Bytes (SeqNum × Message))
    (evt : Event) (qy : ProgramBuilder.NatQuery EphemeralBroadcastAPI.Query) :
    EphemeralLogAPI.Query :=
  { nextUnused := nextUnusedImpl qy,
    getPrepareCertificate := getPrepareCertificateImpl qy,
    checkPrepareCertificate := checkPrepareCertificateImpl codec qy,
    nowCommit := nowCommitImpl codec evt qy,
    nowEnterView := nowEnterViewImpl codec evt qy }

def edge {Message : Type} : ProgramBuilder.Edge (SeqNum × Message)
      EphemeralBroadcastAPI.Parameters EphemeralLogAPI.Parameters
      (JoinProgram.MapContext SeqNum EphemeralBroadcastAPI.Context)
      (ProgramBuilder.NatQuery EphemeralBroadcastAPI.Query)
      EphemeralLogAPI.Context EphemeralLogAPI.Query :=
  { pp0 := { dir := default, leader0 := 0, id := 0, view := 0 },
    pp := Function_.identity, ctx := context, qy := interface }

theorem pp_ui {dir : Runtime.Directory}
    {params : List (Option EphemeralLogAPI.Parameters)}
    (h : ProofBuilder.Params.UI dir params) :
    ProofBuilder.TreeOverNatParamsOk (ProofBuilder.Params.UI dir) pp
      (ProofBuilder.mapParams Function_.identity params) :=
  ProofBuilder.Params.UI.overNat Function_.identity pp (fun _ _ => rfl)
    (fun _ _ => rfl) h

end EphemeralLogImplementation
