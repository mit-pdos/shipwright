import Framework.Std.Program.ProgramBuilder
import Lib4.Pbft3.EphemeralBroadcastAPI
import Lib4.Pbft3.EpochProofCodec
import Lib4.Pbft3.SlotMultiviewAPI
import Lib4.Pbft3.ParamsQuorum
import Lib4.Pbft3.EphemeralBroadcastImplementation

open Runtime (Event Future)
open ProtocolDefinitions (ViewValue ViewProof ValueCertificate)

namespace SlotMultiviewImplementation

abbrev Query := ProgramBuilder.NatQuery EphemeralBroadcastAPI.Query

def checkCertAt (qy : Query) (epoch : Nat) (kind : Nat)
    (cert : ValueCertificate) : RuntimeLibrary.FutureOption ViewValue :=
  if kind = 0 then
    (qy.fn epoch).checkPrepareCertificate cert
  else
    (qy.fn epoch).checkCommitCertificate cert

def checkCertImpl (qy : Query) (epoch : Nat) (kind : Nat)
    (cert : ValueCertificate) : RuntimeLibrary.FutureOption ViewValue :=
  checkCertAt qy epoch kind cert

def highestHelper (qy : Query) (epoch : Nat) :
    Option (Nat × Nat × ValueCertificate) :=
  let c := (qy.fn epoch).getCommitCertificate ()
  let p := (qy.fn epoch).getPrepareCertificate ()
  if c.isSome then
    some (epoch, 1, c.get!.1)
  else if p.isSome then
    some (epoch, 0, p.get!.1)
  else if h : epoch = 0 then
    none
  else
    highestHelper qy (epoch - 1)
termination_by epoch
decreasing_by omega

def highest (qy : Query) (bound : Nat) :
    Option (Nat × Nat × ValueCertificate) :=
  highestHelper qy bound

def commitCertHelper (qy : Query) (epoch : Nat) :
    Option (Nat × ValueCertificate) :=
  let c := (qy.fn epoch).getCommitCertificate ()
  if c.isSome then
    some (epoch, c.get!.1)
  else if h : epoch = 0 then
    none
  else
    commitCertHelper qy (epoch - 1)
termination_by epoch
decreasing_by omega

def commitCert (qy : Query) (bound : Nat) : Option (Nat × ValueCertificate) :=
  commitCertHelper qy bound

def unsealAt (qy : Query) (epoch : Nat) (checks : SlotMultiviewAPI.Checks)
    (pay : ViewProof) : RuntimeLibrary.FutureOption (ViewValue × Option
          ValueCertificate) :=
  let op := EpochProofCodec.decode pay
  match op with
  | none => RuntimeLibrary.futureNone
  | some ep =>
    if ep.epoch ≠ epoch then
      RuntimeLibrary.futureNone
    else
      let fcheck := checks.checkEpoch epoch ep.cert
      let om := checks.merge epoch ep.cert
      match om with
      | none => RuntimeLibrary.futureNone
      | some md =>
        if checks.num < md.low || checks.num ≥ md.limit then
          RuntimeLibrary.futureNone
        else if hm : checks.num ∈ md.m then
          let entry := md.m.get checks.num hm
          if ep.request.isSome then
            RuntimeLibrary.futureNone
          else
            let fval := checkCertAt qy entry.epoch entry.kind entry.cert
            fun () =>
              let v := fval ()
              if fcheck () &&
                  v.isSome then some (v.get!, some entry.cert) else none
        else if ep.request.isNone then
          { get := fun () => if fcheck () then some (none, none) else none }
        else
          let fv := checks.unseal_ ep.request.get!
          { get := fun () =>
              let v := fv ()
              if fcheck () && v.isSome then some (v.get!, none) else none }

def unsealImpl (qy : Query) (epoch : Nat) (checks : SlotMultiviewAPI.Checks) :
    PreprepareAPI.UnsealQ :=
  fun (pay : ViewProof) => unsealAt qy epoch checks pay

def interruptImpl (epoch : Nat) (ctx : SlotMultiviewAPI.Context) :
    EphemeralBroadcastAPI.InterruptQ :=
  fun () =>
    if epoch = ctx.epoch then
      let p := ctx.interrupt ()
      match p with
      | .propose val pay =>
        EphemeralBroadcastAPI.InterruptR.send (val := val) (proof := pay)
            (ocert := none)
      | .noop => EphemeralBroadcastAPI.InterruptR.noop
    else
      EphemeralBroadcastAPI.InterruptR.noop

def stopImpl (epoch : Nat) (ctx : SlotMultiviewAPI.Context) : Future :=
  fun () => ctx.stop epoch

def retireImpl (ctx : SlotMultiviewAPI.Context) : Future :=
  fun () => ctx.retire

def holdImpl (epoch : Nat) (ctx : SlotMultiviewAPI.Context) : Future :=
  fun () => ctx.hold && decide (epoch = ctx.epoch)

def contextMap (qy : Query) (ctx : SlotMultiviewAPI.Context) (epoch : Nat) :
    EphemeralBroadcastAPI.Context :=
  { interrupt := interruptImpl epoch ctx,
    unseal_ := unsealImpl qy epoch ctx.checks,
    checkTimedOut := stopImpl epoch ctx,
    retire := retireImpl ctx,
    hold := holdImpl epoch ctx }

def context {Message : Type} (_codec : Codec.Bytes (Nat × Message))
    (evt : Event) (qy : Query) (ctx : SlotMultiviewAPI.Context) :
    JoinProgram.MapContext Nat EphemeralBroadcastAPI.Context :=
  let dfn : Nat → EphemeralBroadcastAPI.Context := contextMap qy ctx
  let iter : List Nat :=
    if (match evt with | .interrupt => true | _ => false) &&
        (match ctx.interrupt
            () with | .propose .. => true | .noop => false) then
      [ctx.epoch]
    else
      []
  let mctx : JoinProgram.MapContext Nat EphemeralBroadcastAPI.Context :=
    { iter := iter, kctx := dfn }
  mctx

def nowCommitHelper {Message : Type} (codec : Codec.Bytes (Nat × Message))
    (evt : Event) (qy : Query) (checks : SlotMultiviewAPI.Checks) :
    Option ViewValue :=
  match evt with
  | .message emsg _ =>
    let omsg := codec.dec emsg
    match omsg with
    | some msg =>
      let epoch := msg.1
      (qy.fn epoch).nowCommit
        (EphemeralBroadcastAPI.checkViewProof (unsealImpl qy epoch checks))
    | none => none
  | _ => none

def nowCommitImpl {Message : Type} (codec : Codec.Bytes (Nat × Message))
    (evt : Event) (qy : Query) (checks : SlotMultiviewAPI.Checks) :
    Option ViewValue :=
  nowCommitHelper codec evt qy checks

def nowEnteredHelper {Message : Type} (codec : Codec.Bytes (Nat × Message))
    (evt : Event) (qy : Query) (checks : SlotMultiviewAPI.Checks) :
    Option (Nat × ViewProof) :=
  match evt with
  | .message emsg _ =>
    let omsg := codec.dec emsg
    match omsg with
    | some msg =>
      let epoch := msg.1
      let res := (qy.fn epoch).nowEnterView (unsealImpl qy epoch checks)
        RuntimeLibrary.futureFalse
      match res with
      | some r => some (epoch, r.1)
      | none => none
    | none => none
  | _ => none

def nowEnteredImpl {Message : Type} (codec : Codec.Bytes (Nat × Message))
    (evt : Event) (qy : Query) (checks : SlotMultiviewAPI.Checks) :
    Option (Nat × ViewProof) :=
  nowEnteredHelper codec evt qy checks

def interface {Message : Type} (codec : Codec.Bytes (Nat × Message))
    (evt : Event) (qy : Query) : SlotMultiviewAPI.Query :=
  { nowCommit := nowCommitImpl codec evt qy,
    highest := SlotMultiviewImplementation.highest qy,
    commitCert := SlotMultiviewImplementation.commitCert qy,
    checkCert := checkCertImpl qy,
    nowEntered := nowEnteredImpl codec evt qy }

def interfaceImpl {Message : Type} (codec : Codec.Bytes (Nat × Message))
    (evt : Event) (qy : Query) : SlotMultiviewAPI.Query :=
  let qy := ProgramBuilder.memoAt qy (ProgramBuilder.evtKeyNat codec.dec evt)
  { nowCommit := nowCommitImpl codec evt qy,
    highest := SlotMultiviewImplementation.highest qy,
    commitCert := SlotMultiviewImplementation.commitCert qy,
    checkCert := checkCertImpl qy,
    nowEntered := nowEnteredImpl codec evt qy }

@[csimp] theorem interface_eq_impl : @interface = @interfaceImpl := by
  funext Message codec evt qy
  simp only [interface, interfaceImpl, ProgramBuilder.memoAt_eq]

def interfaceRaw {Message : Type} (codec : Codec.Bytes (Nat × Message))
    (evt : Event) (qy : Query) : SlotMultiviewAPI.Query :=
  { nowCommit := nowCommitImpl codec evt qy,
    highest := SlotMultiviewImplementation.highest qy,
    commitCert := SlotMultiviewImplementation.commitCert qy,
    checkCert := checkCertImpl qy,
    nowEntered := nowEnteredImpl codec evt qy }

def pp0 (params : EphemeralBroadcastAPI.Parameters) :
    SlotMultiviewAPI.Parameters :=
  { dir := params.dir, leader0 := params.leader0, id := params.id }

def pp (epoch : Nat) (params : SlotMultiviewAPI.Parameters) :
    EphemeralBroadcastAPI.Parameters :=
  { dir := params.dir, leader0 := params.leader0, id := params.id,
      view := epoch }

def edge {Message : Type} :
    ProgramBuilder.Edge (Nat × Message) SlotMultiviewAPI.Parameters
      SlotMultiviewAPI.Parameters
      (JoinProgram.MapContext Nat EphemeralBroadcastAPI.Context) Query
        SlotMultiviewAPI.Context SlotMultiviewAPI.Query :=
  { pp0 := { dir := default, leader0 := 0, id := 0 }, pp := Function_.identity,
      ctx := context,
    qy := interface }

instance instIds : ProofBuilder.Params.Ids SlotMultiviewAPI.Parameters :=
  ⟨SlotMultiviewAPI.Parameters.dir, SlotMultiviewAPI.Parameters.id⟩

theorem pp_ui {dir : Runtime.Directory}
    {params : List (Option SlotMultiviewAPI.Parameters)}
    (h : ProofBuilder.Params.UI dir params) :
    ProofBuilder.TreeOverNatParamsOk (ProofBuilder.Params.UI dir) pp
      (ProofBuilder.mapParams Function_.identity params) :=
  ProofBuilder.Params.UI.overNat Function_.identity pp (fun _ _ => rfl)
    (fun _ _ => rfl) h

end SlotMultiviewImplementation
