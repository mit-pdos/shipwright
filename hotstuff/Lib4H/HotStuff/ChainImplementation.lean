import Framework.Std.Program.ProgramBuilder
import Lib4.Pbft3.ParamsQuorum
import Lib4H.HotStuff.Block
import Lib4H.HotStuff.ChainAPI
import Lib4H.HotStuff.HotStuffViewAPI

open Runtime (Event Future)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)

namespace ChainImplementation

def checkAny (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query)
    (cert : ValueCertificate) : RuntimeLibrary.FutureOption ViewValue :=
  (qy.fn cert.view).checkCertificate cert

def checkEarlier (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query)
    (view : View) (cert : ValueCertificate) :
    RuntimeLibrary.FutureOption ViewValue :=
  if cert.view = view then
    RuntimeLibrary.futureNone
  else
    checkAny qy cert

def certReads (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query)
    (u : View) : HotStuffViewAPI.Reads :=
  { unseal_ := fun _ => RuntimeLibrary.futureNone,
    checkEntry := fun _ => RuntimeLibrary.futureFalse,
    getPrepareCertificate := fun () => none,
    checkEarlierCertificate := checkEarlier qy u,
    left := RuntimeLibrary.futureFalse,
    failures := fun () => 0,
    mayVote := fun _ => false }

def checkEntryCommit (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query)
    (cert : ValueCertificate) : Future :=
  RuntimeLibrary.futureOptionBool
    ((qy.fn cert.view).checkCommitCertificate cert)

def checkEntry (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query)
    (w : View) (proof : ViewProof) : Future :=
  match HotStuffBlock.decodeEntry proof with
  | none => RuntimeLibrary.futureFalse
  | some .genesis => fun () => decide (w = 0)
  | some (.viewChange vc) =>
    if w = 0 then
      RuntimeLibrary.futureFalse
    else
      RuntimeLibrary.futureOptionBool
        ((qy.fn (w-1)).checkViewChangeCertificate (certReads qy (w-1)) vc)
  | some (.commit cert) =>
    if w = 0 || cert.view ≠ w-1 then
      RuntimeLibrary.futureFalse
    else
      checkEntryCommit qy cert

def highQCOf (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query)
    (w : View) (proof : ViewProof) :
    RuntimeLibrary.FutureOption (Option (ValueCertificate × ViewValue)) :=
  (qy.fn w).checkViewChangeCertificate (certReads qy w) proof

def extendsHighQC (w : View) (b : HotStuffBlock.Block)
    (highQC : Option ValueCertificate) : Bool :=
  match highQC with
  | none => b.parentView.isNone && b.height = 0
  | some c => decide (c.view < w) && b.parentView = some c.view

def parentOk (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query)
    (b : HotStuffBlock.Block) (highQC : Option ValueCertificate) : Bool :=
  match highQC with
  | none => true
  | some c =>
    match checkAny qy c () with
    | none => false
    | some v =>
      match HotStuffBlock.blockOfValue v with
      | none => false
      | some parent => b.height = parent.height + 1

def unsealProposal (ctx : ChainAPI.Reads)
    (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query) (w : View) :
    PreprepareAPI.UnsealQ :=
  fun (pay : ViewProof) =>
    match HotStuffBlock.decodeProposal pay with
    | none => RuntimeLibrary.futureNone
    | some p =>
      let b := p.block
      if !extendsHighQC w b p.highQC then
        RuntimeLibrary.futureNone
      else
        match b.request with
        | none => RuntimeLibrary.futureNone
        | some r =>
          fun () =>
            if checkEntry qy w p.entry () &&
                RuntimeLibrary.futureOptionBool (ctx.checkRequest r) () &&
                parentOk qy b p.highQC then
              some (some (HotStuffBlock.encodeBlock b), p.highQC)
            else
              none

def viewReads (ctx : ChainAPI.Reads)
    (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query) (w : View) :
    HotStuffViewAPI.Reads :=
  { unseal_ := unsealProposal ctx qy w,
    checkEntry := checkEntry qy w,
    getPrepareCertificate := ctx.prepareQC,
    checkEarlierCertificate := checkEarlier qy w,
    left := fun () => decide (ctx.curView () > w),
    failures := ctx.failures,
    mayVote := fun pay =>
      match HotStuffBlock.decodeProposal pay with
      | some p => HotStuffBlock.mayVote (ctx.lockedQC ()) p.highQC
      | none => false }

def viewInterrupt (ctx : ChainAPI.Context) (w : View) :
    HotStuffViewAPI.InterruptQ :=
  fun () =>
    match ctx.interrupt () with
    | .propose w' block highQC entry =>
      if w' = w then
        .propose (some (HotStuffBlock.encodeBlock block))
          (HotStuffBlock.encodeProposal
            { block := block, highQC := highQC, entry := entry })
          highQC
      else
        .noop
    | .wake w' entry => if w' = w then .wake entry else .noop
    | .noop => .noop

def context {Message : Type} (codec : Codec.Bytes (View × Message))
    (evt : Event) (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query)
    (ctx : ChainAPI.Context) :
    JoinProgram.MapContext View HotStuffViewAPI.Context :=
  let dfn : View → HotStuffViewAPI.Context := fun (w : View) =>
    { viewReads ctx.toReads qy w with interrupt := viewInterrupt ctx w }
  let cv := ctx.curView ()
  match evt with
  | .interrupt => ⟨[cv], dfn⟩
  | .message emsg _ =>
    match codec.dec emsg with
    | some omsgv =>
      let v := omsgv.1
      let idxs : List View :=
        [v, v+1] ++ (if cv = v || cv = v+1 then [] else [cv])
      ⟨idxs, dfn⟩
    | none => ⟨[], dfn⟩
  | .timeout _ => ⟨[], dfn⟩

def messageView {Message : Type} (codec : Codec.Bytes (View × Message))
    (evt : Event) : Option View :=
  match evt with
  | .message emsg _ => (codec.dec emsg).map (·.1)
  | _ => none

def nowPrepare {Message : Type} (codec : Codec.Bytes (View × Message))
    (evt : Event) (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query)
    (r : ChainAPI.Reads) : Option (View × ValueCertificate × ViewValue) :=
  (messageView codec evt).bind fun v =>
    ((qy.fn v).nowPrepare (viewReads r qy v)).map fun (c, val) => (v, c, val)

def nowPrecommit {Message : Type} (codec : Codec.Bytes (View × Message))
    (evt : Event) (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query)
    (r : ChainAPI.Reads) : Option (View × ValueCertificate × ViewValue) :=
  (messageView codec evt).bind fun v =>
    ((qy.fn v).nowPrecommit (viewReads r qy v)).map fun (c, val) => (v, c, val)

def nowCommitHelper {Message : Type} (codec : Codec.Bytes (View × Message))
    (evt : Event) (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query)
    (r : ChainAPI.Reads) : Option (View × ValueCertificate × ViewValue) :=
  (messageView codec evt).bind fun v =>
    ((qy.fn v).nowCommit (viewReads r qy v)).map fun (c, val) => (v, c, val)

def nowViewChangeCertificate {Message : Type}
    (codec : Codec.Bytes (View × Message)) (evt : Event)
    (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query) (r : ChainAPI.Reads) :
    Option (View × ViewProof × Option (ValueCertificate × ViewValue)) :=
  (messageView codec evt).bind fun v =>
    ((qy.fn v).nowViewChangeCertificate (viewReads r qy v)).map
      fun (proof, payload) => (v, proof, payload)

def nowEnterView {Message : Type} (codec : Codec.Bytes (View × Message))
    (evt : Event) (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query)
    (r : ChainAPI.Reads) : Option (View × ViewProof) :=
  (messageView codec evt).bind fun v =>
    ((qy.fn v).nowEnterView (viewReads r qy v)).map fun proof => (v, proof)

def nowProposal {Message : Type} (codec : Codec.Bytes (View × Message))
    (evt : Event) (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query)
    (r : ChainAPI.Reads) : Option (View × HotStuffBlock.Block ×
      Option (ValueCertificate × ViewValue)) :=
  (messageView codec evt).bind fun v =>
    ((qy.fn v).nowProposal (viewReads r qy v)).map
      fun (block, qc) => (v, block, qc)

def interface {Message : Type} (codec : Codec.Bytes (View × Message))
    (evt : Event) (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query) :
    ChainAPI.Query :=
  { nowPrepare := nowPrepare codec evt qy,
    nowPrecommit := nowPrecommit codec evt qy,
    nowCommit := nowCommitHelper codec evt qy,
    nowViewChangeCertificate := nowViewChangeCertificate codec evt qy,
    nowEnterView := nowEnterView codec evt qy,
    nowProposal := nowProposal codec evt qy,
    checkEntry := checkEntry qy,
    highQCOf := highQCOf qy,
    checkCertificate := checkAny qy }

def pp0 (params : HotStuffViewAPI.Parameters) : ChainAPI.Parameters :=
  { dir := params.dir, leader0 := params.leader0,
    duration0 := params.duration0, id := params.id }

def pp (view : View) (params : ChainAPI.Parameters) :
    HotStuffViewAPI.Parameters :=
  { dir := params.dir, leader0 := params.leader0,
    duration0 := params.duration0, id := params.id, view := view }

def edge {Message : Type} : ProgramBuilder.Edge (View × Message)
      ChainAPI.Parameters ChainAPI.Parameters
      (JoinProgram.MapContext View HotStuffViewAPI.Context)
      (ProgramBuilder.NatQuery HotStuffViewAPI.Query) ChainAPI.Context
      ChainAPI.Query :=
  ⟨{ dir := default, leader0 := 0, duration0 := 0, id := 0 },
      Function_.identity, context, interface⟩

instance instIds : ProofBuilder.Params.Ids ChainAPI.Parameters :=
  ⟨ChainAPI.Parameters.dir, ChainAPI.Parameters.id⟩

local instance instIdsView :
    ProofBuilder.Params.Ids HotStuffViewAPI.Parameters :=
  ⟨HotStuffViewAPI.Parameters.dir, HotStuffViewAPI.Parameters.id⟩

theorem pp_ui {dir : Runtime.Directory}
    {params : List (Option ChainAPI.Parameters)}
    (h : ProofBuilder.Params.UI dir params) :
    ProofBuilder.TreeOverNatParamsOk (ProofBuilder.Params.UI dir) pp
      (ProofBuilder.mapParams Function_.identity params) :=
  ProofBuilder.Params.UI.overNat Function_.identity pp (fun _ _ => rfl)
    (fun _ _ => rfl) h

end ChainImplementation
