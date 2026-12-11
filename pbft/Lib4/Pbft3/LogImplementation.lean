import Framework.Std.Program.ProgramBuilder
import Lib4.Pbft3.LogAPI
import Lib4.Pbft3.ParamsQuorum
import Lib4.Pbft3.SlotMultiviewImplementation

open Runtime (Event)
open ProtocolDefinitions (SeqNum ViewValue ViewProof ValueCertificate)

namespace LogImplementation

abbrev Query := ProgramBuilder.NatQuery SlotMultiviewAPI.Query

def freshFromHelper (woken : SeqNum → Bool) (num : SeqNum) (budget : Nat) :
      SeqNum :=
  if _h : budget = 0 then
    num
  else if !woken num then
    num
  else
    freshFromHelper woken (num+1) (budget-1)
termination_by budget
decreasing_by omega

def freshFrom (woken : SeqNum → Bool) (start : SeqNum)
    (budget : Nat) : SeqNum :=
  freshFromHelper woken start budget

def proposalAt (props : List LogAPI.Proposal)
    (num : SeqNum) : Option LogAPI.Proposal :=
  if h : props.length = 0 then
    none
  else if (props[0]'(by omega)).1 = num then
    some (props[0]'(by omega))
  else
    proposalAt (props.drop 1) num
termination_by props.length
decreasing_by simp; omega

def slots (props : List LogAPI.Proposal) : List SeqNum :=
  Dafny.Seq.gen props.length (fun i : Fin props.length => props[i].1)

def slotInterrupt (props : List LogAPI.Proposal)
    (num : SeqNum) : SlotMultiviewAPI.InterruptQ :=
  fun () =>
    let p := proposalAt props num
    if p.isSome then
      SlotMultiviewAPI.InterruptR.propose (val := p.get!.2.1)
          (pay := p.get!.2.2)
    else
      SlotMultiviewAPI.InterruptR.noop

def checks (num : SeqNum) (unseal_ : LogAPI.UnsealQ)
    (checkEpoch : LogAPI.CheckEpochQ) (merge : LogAPI.MergeQ) :
      SlotMultiviewAPI.Checks :=
  { unseal_ := unseal_, checkEpoch := checkEpoch, merge := merge, num := num }

def contextMap (props : List LogAPI.Proposal) (ctx : LogAPI.Context)
    (num : SeqNum) : SlotMultiviewAPI.Context :=
  { interrupt := slotInterrupt props num,
    epoch := ctx.epoch,
    checks := LogImplementation.checks num ctx.unseal_ ctx.checkEpoch ctx.merge,
    stop := ctx.stop,
    retire := decide (num < ctx.low),
    hold := decide (num < ctx.high) }

def context {Message : Type} (_codec : Codec.Bytes (SeqNum × Message))
    (evt : Event) (_qy : Query) (ctx : LogAPI.Context) :
    JoinProgram.MapContext SeqNum SlotMultiviewAPI.Context :=
  let props := ctx.proposals ()
  let iter : List SeqNum :=
    match evt with
    | .timeout _ => []
    | _ => LogImplementation.slots props
  let dfn : SeqNum → SlotMultiviewAPI.Context := contextMap props ctx
  let mctx : JoinProgram.MapContext SeqNum
      SlotMultiviewAPI.Context := { iter := iter, kctx := dfn }
  mctx

def contextOf (evt : Event) (ctx : LogAPI.Context) :
    JoinProgram.MapContext SeqNum SlotMultiviewAPI.Context :=
  let props := ctx.proposals ()
  let iter : List SeqNum :=
    match evt with
    | .timeout _ => []
    | _ => LogImplementation.slots props
  { iter := iter, kctx := contextMap props ctx }

def nowCommitHelper {Message : Type} (codec : Codec.Bytes (SeqNum × Message))
    (evt : Event) (qy : Query) (unseal_ : LogAPI.UnsealQ)
    (checkEpoch : LogAPI.CheckEpochQ) (merge : LogAPI.MergeQ) :
    Option (SeqNum × ViewValue) :=
  match evt with
  | .message emsg _ =>
    let omsg := codec.dec emsg
    match omsg with
    | some (num, _) =>
      let res := (qy.fn num).nowCommit (checks num unseal_ checkEpoch merge)
      if res.isSome then some (num, res.get!) else none
    | none => none
  | _ => none

def nowCommitImpl {Message : Type} (codec : Codec.Bytes (SeqNum × Message))
    (evt : Event) (qy : Query) (unseal_ : LogAPI.UnsealQ)
    (checkEpoch : LogAPI.CheckEpochQ) (merge : LogAPI.MergeQ) :
    Option (SeqNum × ViewValue) :=
  nowCommitHelper codec evt qy unseal_ checkEpoch merge

def nowEnteredHelper {Message : Type} (codec : Codec.Bytes (SeqNum × Message))
    (evt : Event) (qy : Query) (unseal_ : LogAPI.UnsealQ)
    (checkEpoch : LogAPI.CheckEpochQ) (merge : LogAPI.MergeQ) :
    Option (SeqNum × Nat × ViewProof) :=
  match evt with
  | .message emsg _ =>
    let omsg := codec.dec emsg
    match omsg with
    | some (num, _) =>
      let res := (qy.fn num).nowEntered (checks num unseal_ checkEpoch merge)
      match res with
      | some r => some (num, r.1, r.2)
      | none => none
    | none => none
  | _ => none

def nowEnteredImpl {Message : Type} (codec : Codec.Bytes (SeqNum × Message))
    (evt : Event) (qy : Query) (unseal_ : LogAPI.UnsealQ)
    (checkEpoch : LogAPI.CheckEpochQ) (merge : LogAPI.MergeQ) :
    Option (SeqNum × Nat × ViewProof) :=
  nowEnteredHelper codec evt qy unseal_ checkEpoch merge

def summaryHelper (qy : Query) (num : SeqNum)
    (hi : SeqNum) (bound : Nat) : List SummaryCodec.Entry :=
  if _h : num > hi then
    []
  else
    let h := (qy.fn num).highest bound
    let here : List SummaryCodec.Entry := if h.isSome then
        [{ slot := num, epoch := h.get!.1, kind := h.get!.2.1,
            cert := h.get!.2.2 }]
      else []
    here ++ summaryHelper qy (num + 1) hi bound
termination_by hi + 1 - num
decreasing_by unfold SeqNum at *; omega

def summaryImpl (qy : Query) (lo : SeqNum)
    (hi : SeqNum) (bound : Nat) : List SummaryCodec.Entry :=
  summaryHelper qy lo hi bound

def commitCertImpl (qy : Query) (num : SeqNum)
    (bound : Nat) : Option (Nat × ValueCertificate) :=
  (qy.fn num).commitCert bound

def checkCertImpl (qy : Query) (num : SeqNum) (epoch : Nat)
    (kind : Nat) (cert : ValueCertificate) :
    RuntimeLibrary.FutureOption ViewValue :=
  (qy.fn num).checkCert epoch kind cert

def interface {Message : Type} (codec : Codec.Bytes (SeqNum × Message))
    (evt : Event) (qy : Query) : LogAPI.Query :=
  { nowCommit := nowCommitImpl codec evt qy,
    summary := summaryImpl qy,
    commitCert := commitCertImpl qy,
    checkCert := checkCertImpl qy,
    nowEntered := nowEnteredImpl codec evt qy }

def interfaceImpl {Message : Type} (codec : Codec.Bytes (SeqNum × Message))
    (evt : Event) (qy : Query) : LogAPI.Query :=
  let qy := ProgramBuilder.memoAt qy (ProgramBuilder.evtKeyNat codec.dec evt)
  { nowCommit := nowCommitImpl codec evt qy,
    summary := summaryImpl qy,
    commitCert := commitCertImpl qy,
    checkCert := checkCertImpl qy,
    nowEntered := nowEnteredImpl codec evt qy }

@[csimp] theorem interface_eq_impl : @interface = @interfaceImpl := by
  funext Message codec evt qy
  simp only [interface, interfaceImpl, ProgramBuilder.memoAt_eq]

def interfaceRaw {Message : Type} (codec : Codec.Bytes (SeqNum × Message))
    (evt : Event) (qy : Query) : LogAPI.Query :=
  { nowCommit := nowCommitImpl codec evt qy,
    summary := summaryImpl qy,
    commitCert := commitCertImpl qy,
    checkCert := checkCertImpl qy,
    nowEntered := nowEnteredImpl codec evt qy }

def pp0 (params : SlotMultiviewAPI.Parameters) : LogAPI.Parameters :=
  params

def pp (_num : SeqNum) (params : LogAPI.Parameters) :
    SlotMultiviewAPI.Parameters :=
  params

def edge {Message : Type} :
    ProgramBuilder.Edge (SeqNum × Message) LogAPI.Parameters
      LogAPI.Parameters (JoinProgram.MapContext SeqNum
          SlotMultiviewAPI.Context) Query LogAPI.Context LogAPI.Query :=
  { pp0 := { dir := default, leader0 := 0, id := 0 }, pp := Function_.identity,
      ctx := context,
    qy := interface }

def fold1Fast {N E L Message : Type}
    (lx : ProgramBuilder.Leaf LogAPI.Parameters N E (SeqNum × Message)
      (JoinProgram.MapContext SeqNum SlotMultiviewAPI.Context) L Query)
    (p0 : LogAPI.Parameters) :
    ProgramBuilder.Leaf LogAPI.Parameters N E (SeqNum × Message)
      LogAPI.Context L LogAPI.Query :=
  { ProgramBuilder.fold1 (ProgramBuilder.Tree1.mk lx
      (ProgramBuilder.Edge.mk p0 Function_.identity context interface)) with
    handle := fun (codec : Codec.Bytes (SeqNum × Message)) (node : N)
        (input : Runtime.Input E LogAPI.Context L) =>
      lx.handle codec node
        { sys := input.sys, env := input.env,
          ctx := contextOf input.evt input.ctx, evt := input.evt } }

theorem fold1Fast_eq {N E L Message : Type}
    (lx : ProgramBuilder.Leaf LogAPI.Parameters N E (SeqNum × Message)
      (JoinProgram.MapContext SeqNum SlotMultiviewAPI.Context) L Query)
    (p0 : LogAPI.Parameters) :
    fold1Fast lx p0 = ProgramBuilder.fold1 (ProgramBuilder.Tree1.mk lx
      (ProgramBuilder.Edge.mk p0 Function_.identity context interface)) :=
  rfl

theorem pp_ui {dir : Runtime.Directory}
    {params : List (Option LogAPI.Parameters)}
    (h : ProofBuilder.Params.UI dir params) :
    ProofBuilder.TreeOverNatParamsOk (ProofBuilder.Params.UI dir) pp
      (ProofBuilder.mapParams Function_.identity params) :=
  ProofBuilder.Params.UI.overNat Function_.identity pp (fun _ _ => rfl)
    (fun _ _ => rfl) h

end LogImplementation
