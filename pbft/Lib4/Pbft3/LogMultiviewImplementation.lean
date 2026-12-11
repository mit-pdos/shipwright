import Framework.Std.Program.JoinProgram2Sum
import Framework.Std.Program.ProgramBuilder
import Lib4.Pbft3.LogMultiviewAPI
import Lib4.Pbft3.LogViewAPI
import Lib4.Pbft3.JoinToView
import Lib4.Pbft3.ParamsQuorum
import Lib4.Pbft3.LogViewImplementation

open Runtime (Event Future)
open ProtocolDefinitions (SeqNum View ViewValue ViewProof ValueCertificate)

namespace LogMultiviewImplementation

abbrev Message2 (M1 M2 : Type) :=
    JoinToView.U2 (SeqNum × M1) M2

def checkEarlierPrepareCertificateHelper
    (qy : ProgramBuilder.NatQuery LogViewAPI.Query) (view : View)
    (cert : ValueCertificate) : RuntimeLibrary.FutureOption ViewValue :=
  if cert.view ≥ view then
    RuntimeLibrary.futureNone
  else
    (qy.fn cert.view).checkCurrentPrepareCertificate cert

def checkEarlierPrepareCertificateImpl
    (qy : ProgramBuilder.NatQuery LogViewAPI.Query) (view : View)
    (cert : ValueCertificate) : RuntimeLibrary.FutureOption ViewValue :=
  checkEarlierPrepareCertificateHelper qy view cert

def encodeEntryProof (vproof : ViewProof) (req : ViewProof) : ViewProof :=
  ProtocolDefinitions.encodePile { nums := [], data := [vproof, req] }

def decodeEntryProof (data : ViewProof) : Option (ViewProof × ViewProof) :=
  let pile := ProtocolDefinitions.decodePile data
  if pile.nums.length = 0 && pile.data.length = 2 then
    some (pile.data[0]!, pile.data[1]!)
  else
    none

theorem decodeNat_encodeNat_append (k : Nat) (s : Codec.BytesT) :
    StreamCodec.decodeNat (StreamCodec.encodeNat k ++ s) = (k, s) :=
  StreamCodec.decodeNat_encodeNat_append k s

theorem encodePileData_two (a b : Codec.BytesT) :
    ProtocolDefinitions.encodePileData [a, b] =
      (StreamCodec.encodeNat a.size ++ a) ++
        (StreamCodec.encodeNat b.size ++ b) := by
  rw [ProtocolDefinitions.encodePileData]
  simp only [List.length_cons, List.drop_succ_cons, List.drop_zero]
  rw [ProtocolDefinitions.encodePileData, ProtocolDefinitions.encodePileData]
  simp

theorem decodePileData_two (a b : Codec.BytesT) :
    ProtocolDefinitions.decodePileData ((StreamCodec.encodeNat a.size ++ a) ++
          (StreamCodec.encodeNat b.size ++ b)) 2 = [a, b] := by
  rw [ProtocolDefinitions.decodePileData]
  simp only [ByteArray.append_assoc, decodeNat_encodeNat_append]
  rw [ProtocolDefinitions.decodePileData]
  simp
  rw [ProtocolDefinitions.decodePileData]
  simp

theorem entry_proof_invertible (vproof req : ViewProof) :
    decodeEntryProof (encodeEntryProof vproof req) = some (vproof, req) := by
  unfold decodeEntryProof encodeEntryProof ProtocolDefinitions.encodePile
    ProtocolDefinitions.decodePile
  rw [encodePileData_two]
  simp only [List.length_nil, List.length_cons, ByteArray.append_assoc,
      decodeNat_encodeNat_append]
  rw [ProtocolDefinitions.decodePileNums]
  simp only [↓reduceIte]
  rw [show ProtocolDefinitions.encodePileNums [] = ByteArray.empty by
    rw [ProtocolDefinitions.encodePileNums]; simp]
  simp only [ByteArray.empty_append, decodeNat_encodeNat_append, Nat.reduceAdd]
  rw [← ByteArray.append_assoc, decodePileData_two]
  simp

theorem not_entry_proof_shape (data : ViewProof)
    (h : ProtocolDefinitions.NewViewProofShape data) :
    (decodeEntryProof data).isNone := by
  rcases h with h | ⟨hl, h1⟩
  · subst h
    unfold decodeEntryProof ProtocolDefinitions.decodePile
    simp [StreamCodec.decodeNat_toByteArray_cons]
    rw [ProtocolDefinitions.decodePileNums, ProtocolDefinitions.decodePileData]
    simp
  · rw [getElem!_pos data 0 hl] at h1
    rw [ByteArray.eq_cons data hl, h1]
    unfold decodeEntryProof ProtocolDefinitions.decodePile
    simp [StreamCodec.decodeNat_cons]
    rw [ProtocolDefinitions.decodePileNums]
    simp

def unsealHelper2 (x : Option (Option (ViewValue × ValueCertificate)))
      : Option (ViewValue × Option ValueCertificate) :=
  if x.isNone then
    none
  else
    let val := if x.get!.isNone then none else x.get!.get!.1
    let ocert := if x.get!.isNone then none else some x.get!.get!.2
    some (val, ocert)

def unsealImplHelper (qy : ProgramBuilder.NatQuery LogViewAPI.Query)
    (view : View) (unseal_ : LogMultiviewAPI.UnsealQ) (vproof : ViewProof) :
    Option (ViewValue × Option ValueCertificate) :=
  let check := checkEarlierPrepareCertificateImpl qy (view+1)
  let pair := decodeEntryProof vproof
  if pair.isSome then
    let admit := (qy.fn view).checkReceivedNewViewMessage check pair.get!.1 ()
    let oval := unseal_ pair.get!.2 ()
    if admit.isSome && oval.isSome && oval.get!.isSome then
      some (oval.get!, none)
    else
      none
  else
    unsealHelper2 ((qy.fn view).checkReceivedNewViewMessage check vproof ())

def unsealImplNonzero (qy : ProgramBuilder.NatQuery LogViewAPI.Query)
    (view : View) (unseal_ : LogMultiviewAPI.UnsealQ) (vproof : ViewProof) :
    RuntimeLibrary.FutureOption (ViewValue × Option ValueCertificate) :=
  fun () => unsealImplHelper qy view unseal_ vproof

def unsealImplZero (unseal_ : LogMultiviewAPI.UnsealQ) :
    PreprepareAPI.UnsealQ :=
  fun (vproof : ViewProof) =>
    let fok := unseal_ vproof
    { get := fun () =>
        let res := fok ()
        if res.isSome && res.get!.isSome then
          some (res.get!, none)
        else
          none }

def unsealImpl (qy : ProgramBuilder.NatQuery LogViewAPI.Query)
    (view : View) (unseal_ : LogMultiviewAPI.UnsealQ) :
    ViewProof → RuntimeLibrary.FutureOption (ViewValue × Option
          ValueCertificate) :=
  if view = 0 then
    unsealImplZero unseal_
  else
    unsealImplNonzero qy (view-1) unseal_

def checkViewProofImpl (qy : ProgramBuilder.NatQuery LogViewAPI.Query)
    (view : View) (unseal_ : LogMultiviewAPI.UnsealQ) : ViewProof → Future :=
  LogViewAPI.checkViewProof (unsealImpl qy view unseal_)

def interruptImpl {M1 M2 : Type} (_codec : Codec.Bytes (View × Message2 M1 M2))
    (qy : ProgramBuilder.NatQuery LogViewAPI.Query)
    (view : View) (ctx : LogMultiviewAPI.Context)
    (_ : Unit) : LogViewAPI.InterruptR :=
  let ctrl := ctx.interrupt ()
  if view = 0 then
    match ctrl with
    | .send val pay =>
      if val.isSome then
        LogViewAPI.InterruptR.send (num := (qy.fn view).nextUnused ())
          (val := val) (pay := pay) (ocert := none)
      else
        LogViewAPI.InterruptR.noop
    | .noop => LogViewAPI.InterruptR.noop
  else
    let res := (qy.fn (view-1)).checkSendableNewViewMessage
      (checkEarlierPrepareCertificateImpl qy (view-1))
      (checkViewProofImpl qy (view-1) ctx.unseal_) ()
    if res.isNone then
      LogViewAPI.InterruptR.noop

    else if res.get!.2.1.isSome && res.get!.1.isSome then
      LogViewAPI.InterruptR.send (num := (qy.fn view).nextUnused ())
        (val := res.get!.1) (pay := res.get!.2.2) (ocert := res.get!.2.1)

    else
      let req := ctx.request ()
      if req.isSome then
        LogViewAPI.InterruptR.send (num := (qy.fn view).nextUnused ())
          (val := some req.get!.1)
          (pay := encodeEntryProof res.get!.2.2 req.get!.2) (ocert := none)
      else
        LogViewAPI.InterruptR.wake (pay := res.get!.2.2) (val := res.get!.1)
          (ocert := res.get!.2.1)

def context {M1 M2 : Type} (codec : Codec.Bytes (View × Message2 M1 M2))
    (evt : Event) (qy : ProgramBuilder.NatQuery LogViewAPI.Query)
    (ctx : LogMultiviewAPI.Context) :
    JoinProgram.MapContext View LogViewAPI.Context :=
  let dfn : View → LogViewAPI.Context := fun (view : View) =>
      { interrupt := interruptImpl codec qy view ctx,
        unseal_ := unsealImpl qy view ctx.unseal_,
        checkEarlierPrepareCertificate :=
          checkEarlierPrepareCertificateImpl qy view }

  let default : JoinProgram.MapContext View LogViewAPI.Context := ⟨[], dfn⟩
  match evt with
  | .interrupt =>
    let mctx : JoinProgram.MapContext View LogViewAPI.Context := ⟨[0], dfn⟩
    mctx
  | .message emsg _ =>
    let omsg := codec.dec emsg
    match omsg with
    | some omsgv =>
      let idxs : List View := [omsgv.1, omsgv.1+1]
      let mctx : JoinProgram.MapContext View LogViewAPI.Context := ⟨idxs, dfn⟩
      mctx
    | none => default
  | .timeout _ => default

def nowCommitHelper {M1 M2 : Type} (codec : Codec.Bytes (View × Message2 M1 M2))
    (evt : Event) (qy : ProgramBuilder.NatQuery LogViewAPI.Query)
    (unseal_ : LogMultiviewAPI.UnsealQ) : Option (SeqNum × ViewValue) :=
  match evt with
  | .message emsg _ =>
    let omsg := codec.dec emsg
    match omsg with
    | some omsgv => (qy.fn omsgv.1).nowCommit (unsealImpl qy omsgv.1 unseal_)
    | none => none
  | _ => none

def nowCommitImpl {M1 M2 : Type} (codec : Codec.Bytes (View × Message2 M1 M2))
    (evt : Event) (qy : ProgramBuilder.NatQuery LogViewAPI.Query)
    (unseal_ : LogMultiviewAPI.UnsealQ) : Option (SeqNum × ViewValue) :=
  nowCommitHelper codec evt qy unseal_

def nowCommitViewImpl {M1 M2 : Type}
    (_codec : Codec.Bytes (View × Message2 M1 M2))
    (_evt : Event) (qy : ProgramBuilder.NatQuery LogViewAPI.Query)
    (view : View) (unseal_ : LogMultiviewAPI.UnsealQ) : Bool :=
  ((qy.fn view).nowCommit (unsealImpl qy view unseal_)).isSome

def interface {M1 M2 : Type} (codec : Codec.Bytes (View × Message2 M1 M2))
    (evt : Event) (qy : ProgramBuilder.NatQuery LogViewAPI.Query) :
    LogMultiviewAPI.Query :=
  { nowCommit := nowCommitImpl codec evt qy,
    nowCommitView := nowCommitViewImpl codec evt qy }

def pp0 (params : LogViewAPI.Parameters) : LogMultiviewAPI.Parameters :=
  { dir := params.dir, leader0 := params.leader0, duration0 := params.duration0,
    id := params.id }

def pp (view : View) (params : LogMultiviewAPI.Parameters) :
    LogViewAPI.Parameters :=
  { dir := params.dir, leader0 := params.leader0, duration0 := params.duration0,
    id := params.id, view := view }

def edge {M1 M2 : Type} : ProgramBuilder.Edge (View × Message2 M1 M2)
      LogMultiviewAPI.Parameters LogMultiviewAPI.Parameters
      (JoinProgram.MapContext View LogViewAPI.Context)
      (ProgramBuilder.NatQuery LogViewAPI.Query) LogMultiviewAPI.Context
        LogMultiviewAPI.Query :=
  ⟨{ dir := default, leader0 := 0, duration0 := 0, id := 0 },
      Function_.identity, context, interface⟩

instance instIds : ProofBuilder.Params.Ids LogMultiviewAPI.Parameters :=
  ⟨LogMultiviewAPI.Parameters.dir, LogMultiviewAPI.Parameters.id⟩

theorem pp_ui {dir : Runtime.Directory}
    {params : List (Option LogMultiviewAPI.Parameters)}
    (h : ProofBuilder.Params.UI dir params) :
    ProofBuilder.TreeOverNatParamsOk (ProofBuilder.Params.UI dir) pp
      (ProofBuilder.mapParams Function_.identity params) :=
  ProofBuilder.Params.UI.overNat Function_.identity pp (fun _ _ => rfl)
    (fun _ _ => rfl) h

end LogMultiviewImplementation
