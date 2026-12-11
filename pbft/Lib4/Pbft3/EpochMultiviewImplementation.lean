import Framework.Std.Program.ProgramBuilder
import Lib4.Pbft3.EpochMultiviewAPI
import Lib4.Pbft3.ParamsQuorum
import Lib4.Pbft3.EpochVoteImplementation

open Runtime (Event Future)
open ProtocolDefinitions (ViewProof)

namespace EpochMultiviewImplementation

abbrev Query := ProgramBuilder.NatQuery EpochVoteAPI.Query

def interruptImpl (epoch : Nat) (ctx : EpochMultiviewAPI.Context) :
    EpochVoteAPI.InterruptQ :=
  fun () =>
    let w := ctx.wake ()
    if w.isSome && w.get! == epoch then
      EpochVoteAPI.InterruptR.wake (pay := ctx.summary epoch)
    else
      EpochVoteAPI.InterruptR.noop

def at_ (checkPayload : EpochMultiviewAPI.CheckPayloadAtQ) (epoch : Nat) :
    EpochVoteAPI.CheckPayloadQ :=
  fun (pay : Runtime.Message) => checkPayload epoch pay

def summaryAt (ctx : EpochMultiviewAPI.Context) (epoch : Nat) (_ : Unit) :
    Runtime.Message :=
  ctx.summary epoch

def contextMap (_qy : Query) (ctx : EpochMultiviewAPI.Context) (epoch : Nat) :
    EpochVoteAPI.Context :=
  { interrupt := interruptImpl epoch ctx,
    payload := summaryAt ctx epoch,
    checkPayload := at_ ctx.checkPayload epoch }

def context {Message : Type} (_codec : Codec.Bytes (Nat × Message))
    (evt : Event) (qy : Query) (ctx : EpochMultiviewAPI.Context) :
    JoinProgram.MapContext Nat EpochVoteAPI.Context :=
  let dfn : Nat → EpochVoteAPI.Context := contextMap qy ctx
  let default : JoinProgram.MapContext Nat EpochVoteAPI.Context :=
    { iter := [], kctx := dfn }
  match evt with
  | .interrupt =>
    let w := ctx.wake ()
    match w with
    | some v =>
      let mctx : JoinProgram.MapContext Nat EpochVoteAPI.Context :=
          { iter := [v], kctx := dfn }
      mctx
    | none => default
  | _ => default

def contextOf (evt : Event) (ctx : EpochMultiviewAPI.Context) :
    JoinProgram.MapContext Nat EpochVoteAPI.Context :=
  let dfn : Nat → EpochVoteAPI.Context := fun epoch =>
    { interrupt := interruptImpl epoch ctx,
      payload := summaryAt ctx epoch,
      checkPayload := at_ ctx.checkPayload epoch }
  let default : JoinProgram.MapContext Nat EpochVoteAPI.Context :=
    { iter := [], kctx := dfn }
  match evt with
  | .interrupt =>
    let w := ctx.wake ()
    match w with
    | some v =>
      let mctx : JoinProgram.MapContext Nat EpochVoteAPI.Context :=
          { iter := [v], kctx := dfn }
      mctx
    | none => default
  | _ => default

def contextIter (evt : Event) (ctx : EpochMultiviewAPI.Context) : List Nat :=
  match evt with
  | .interrupt =>
    match ctx.wake () with
    | some v => [v]
    | none => []
  | _ => []

def contextKeys (ctx : EpochMultiviewAPI.Context) (epoch : Nat) :
    EpochVoteAPI.Context :=
  { interrupt := interruptImpl epoch ctx,
    payload := summaryAt ctx epoch,
    checkPayload := at_ ctx.checkPayload epoch }

theorem contextOf_split (evt : Event) (ctx : EpochMultiviewAPI.Context) :
    contextOf evt ctx =
      { iter := contextIter evt ctx, kctx := contextKeys ctx } := by
  cases evt with
  | interrupt =>
    simp only [contextOf, contextIter]
    split <;> rfl
  | _ => rfl

def checkEpochHelper (qy : Query)
    (checkPayload : EpochMultiviewAPI.CheckPayloadAtQ)
    (epoch : Nat) (cert : ViewProof) : Future :=
  if epoch = 0 then
    fun () => cert == ByteArray.empty
  else
    (qy.fn (epoch-1)).checkReceivedMessage (at_ checkPayload (epoch-1)) cert

def checkEpochImpl (qy : Query) :
    EpochMultiviewAPI.CheckPayloadAtQ → EpochMultiviewAPI.CheckEpochQ :=
  fun (checkPayload : EpochMultiviewAPI.CheckPayloadAtQ) (epoch : Nat)
      (cert : ViewProof) =>
    checkEpochHelper qy checkPayload epoch cert

def decodeSummaries (pays : List Runtime.Message) :
    Option (List SummaryCodec.Summary) :=
  if h : pays.length = 0 then
    some []
  else
    let os := SummaryCodec.decode (pays[0]'(by omega))
    let rest := decodeSummaries (pays.drop 1)
    if os.isNone || rest.isNone then none else some ([os.get!] ++ rest.get!)
termination_by pays.length
decreasing_by simp; omega

def mergeHelper (qy : Query) (epoch : Nat)
    (cert : ViewProof) : Option SummaryCodec.Merged :=
  if epoch = 0 then
    if cert = ByteArray.empty then
      some { m := Dafny.Map.empty, hi := 0, low := 0, lowcert :=
              ByteArray.empty, limit := 0 }
    else
      none
  else
    let opays := (qy.fn (epoch-1)).payloads cert
    match opays with
    | none => none
    | some pays =>
      let oss := decodeSummaries pays
      match oss with
      | none => none
      | some ss => some (SummaryCodec.merge ss)

def mergeImpl (qy : Query) : EpochMultiviewAPI.MergeQ :=
  fun (epoch : Nat) (cert : ViewProof) => mergeHelper qy epoch cert

def nowCertificateHelper {Message : Type} (codec : Codec.Bytes (Nat × Message))
    (evt : Event) (qy : Query)
    (checkPayload : EpochMultiviewAPI.CheckPayloadAtQ) :
    Option (Nat × ViewProof) :=
  match evt with
  | .message emsg _ =>
    let omsg := codec.dec emsg
    match omsg with
    | some msg =>
      let epoch := msg.1
      let res := (qy.fn epoch).nowCertificate (at_ checkPayload epoch) ()
      match res with
      | some r => some (epoch + 1, r)
      | none => none
    | none => none
  | _ => none

def nowCertificateImpl {Message : Type} (codec : Codec.Bytes (Nat × Message))
    (evt : Event) (qy : Query)
    (checkPayload : EpochMultiviewAPI.CheckPayloadAtQ) :
    Option (Nat × ViewProof) :=
  nowCertificateHelper codec evt qy checkPayload

def nowVoteHelper {Message : Type} (codec : Codec.Bytes (Nat × Message))
    (evt : Event) (qy : Query)
    (checkPayload : EpochMultiviewAPI.CheckPayloadAtQ) : Option Nat :=
  match evt with
  | .message emsg _ =>
    let omsg := codec.dec emsg
    match omsg with
    | some msg =>
      let epoch := msg.1
      if (qy.fn epoch).nowVote (at_ checkPayload epoch)
          () then some epoch else none
    | none => none
  | _ => none

def nowVoteImpl {Message : Type} (codec : Codec.Bytes (Nat × Message))
    (evt : Event) (qy : Query)
    (checkPayload : EpochMultiviewAPI.CheckPayloadAtQ) : Option Nat :=
  nowVoteHelper codec evt qy checkPayload

def voted (qy : Query) (epoch : Nat) : Bool :=
  (qy.fn epoch).voted ()

def maxVotedHelper (qy : Query) (epoch : Nat) : Option Nat :=
  if (qy.fn epoch).voted () then
    some epoch
  else if h : epoch = 0 then
    none
  else
    maxVotedHelper qy (epoch - 1)
termination_by epoch
decreasing_by omega

def maxVoted (qy : Query) (bound : Nat) : Option Nat :=
  maxVotedHelper qy bound

@[inline]
def interface {Message : Type} (codec : Codec.Bytes (Nat × Message))
    (evt : Event) (qy : Query) : EpochMultiviewAPI.Query :=
  { nowCertificate := nowCertificateImpl codec evt qy,
    checkEpoch := checkEpochImpl qy,
    merge := mergeImpl qy,
    nowVote := nowVoteImpl codec evt qy,
    voted := EpochMultiviewImplementation.voted qy,
    maxVoted := EpochMultiviewImplementation.maxVoted qy }

def maxVotedBy (vF : Nat → Bool) (epoch : Nat) : Option Nat :=
  if vF epoch then
    some epoch
  else if h : epoch = 0 then
    none
  else
    maxVotedBy vF (epoch - 1)
termination_by epoch
decreasing_by omega

theorem maxVotedHelper_eq_by (qy : Query) :
    maxVotedHelper qy = maxVotedBy (voted qy) := by
  funext epoch
  induction epoch using Nat.strong_induction_on with
  | _ e ih =>
    rw [maxVotedHelper, maxVotedBy]
    simp only [voted]
    by_cases hv : (qy.fn e).voted () = true
    · simp only [hv, ite_true]
    · simp only [hv, Bool.false_eq_true, ite_false]
      by_cases h0 : e = 0
      · simp [h0]
      · simp only [h0, dite_false]
        exact ih (e - 1) (by omega)

@[inline]
def interfaceV {Message : Type} (codec : Codec.Bytes (Nat × Message))
    (evt : Event) (qy : Query) (vF : Nat → Bool) : EpochMultiviewAPI.Query :=
  { nowCertificate := nowCertificateImpl codec evt qy,
    checkEpoch := checkEpochImpl qy,
    merge := mergeImpl qy,
    nowVote := nowVoteImpl codec evt qy,
    voted := vF,
    maxVoted := maxVotedBy vF }

theorem interfaceV_eq {Message : Type} (codec : Codec.Bytes (Nat × Message))
    (evt : Event) (qy : Query) (vF : Nat → Bool) (h : vF = voted qy) :
    interfaceV codec evt qy vF = interface codec evt qy := by
  subst h
  have hm : maxVoted qy = maxVotedBy (voted qy) := by
    funext b
    simp only [maxVoted, maxVotedHelper_eq_by]
  simp only [interfaceV, interface, hm]

def votedAt {MPP : Type}
    (n : JoinProgram.MapNode MPP Nat EpochVoteImplementation.Node)
    (epoch : Nat) : Bool :=
  match n.kmap.getNat epoch with
  | some x => x.voted.isSome
  | none => false

def pp0 (params : EpochVoteAPI.Parameters) : EpochMultiviewAPI.Parameters :=
  { dir := params.dir, duration0 := params.duration0, id := params.id }

def pp (epoch : Nat) (params : EpochMultiviewAPI.Parameters) :
    EpochVoteAPI.Parameters :=
  { dir := params.dir, duration0 := params.duration0, id := params.id,
      view := epoch }

theorem votedAt_eq {LazySig : Type}
    (cd : Codec.Bytes (Nat × EpochVoteAPI.Message))
    (n : JoinProgram.MapNode EpochMultiviewAPI.Parameters Nat
      EpochVoteImplementation.Node) (i : ProgramQuery.Input LazySig) :
    voted (ProgramBuilder.natInterface pp EpochVoteImplementation.init
        EpochVoteImplementation.interface cd n i) = votedAt n := by
  funext epoch
  rw [ProgramBuilder.natInterface_eq_impl]
  simp only [voted, ProgramBuilder.natInterfaceImpl, votedAt]
  cases n.kmap.getNat epoch <;> rfl

def edge {Message : Type} :
    ProgramBuilder.Edge (Nat × Message) EpochMultiviewAPI.Parameters
      EpochMultiviewAPI.Parameters
      (JoinProgram.MapContext Nat EpochVoteAPI.Context) Query
        EpochMultiviewAPI.Context EpochMultiviewAPI.Query :=
  { pp0 := { dir := default, duration0 := 0, id := 0 }, pp :=
      Function_.identity, ctx := context,
    qy := interface }

instance instIds : ProofBuilder.Params.Ids EpochMultiviewAPI.Parameters :=
  ⟨EpochMultiviewAPI.Parameters.dir, EpochMultiviewAPI.Parameters.id⟩

theorem pp_ui {dir : Runtime.Directory}
    {params : List (Option EpochMultiviewAPI.Parameters)}
    (h : ProofBuilder.Params.UI dir params) :
    ProofBuilder.TreeOverNatParamsOk (ProofBuilder.Params.UI dir) pp
      (ProofBuilder.mapParams Function_.identity params) :=
  ProofBuilder.Params.UI.overNat Function_.identity pp (fun _ _ => rfl)
    (fun _ _ => rfl) h

end EpochMultiviewImplementation
