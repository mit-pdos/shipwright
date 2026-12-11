import Framework.Linkaux.QueryShare
import Lib4.Pbft3.LogImplementation
import Lib4.Pbft3.SlotMultiviewImplementation
import Lib4.Pbft3.EphemeralBroadcastImplementation

open Runtime (Event)
open ProtocolDefinitions (SeqNum ViewValue ViewProof ValueCertificate)

namespace LogReaders

abbrev RMsg := JoinProgram3.U3 PreprepareImplementation.Message
  EphemeralVoteImplementation.Message EphemeralVoteImplementation.Message

abbrev RNode (LazySig : Type) :=
  (PreprepareImplementation.Node × EphemeralVoteImplementation.Node LazySig) ×
    EphemeralVoteImplementation.Node LazySig

structure RK (LazySig : Type) where
  cd : Codec.Bytes RMsg
  c1 : Codec.Bytes PreprepareImplementation.Message
  c2 : Codec.Bytes EphemeralVoteImplementation.Message
  c3 : Codec.Bytes EphemeralVoteImplementation.Message
  n : RNode LazySig
  i : ProgramQuery.Input LazySig

abbrev roundLeaf {Env LazySig : Type} :=
  ProgramBuilder.fold1 (ProgramBuilder.Tree1.mk
    (ProgramBuilderSum3.fold3 (ProgramBuilderSum3.Tree3.mk
      (PreprepareImplementation.leaf (Env := Env) (LazySig := LazySig))
      (EphemeralVoteImplementation.leaf (Env := Env) (LazySig := LazySig))
      (EphemeralVoteImplementation.leaf (Env := Env) (LazySig := LazySig))))
    (EphemeralBroadcastImplementation.edgeFast
      (V := EphemeralVoteImplementation.Message)))

@[inline]
def qs {LazySig : Type} (c1 : Codec.Bytes PreprepareImplementation.Message)
    (c2 c3 : Codec.Bytes EphemeralVoteImplementation.Message)
    (n : RNode LazySig) (i : ProgramQuery.Input LazySig) :
    EphemeralBroadcastImplementation.Query3 :=
  { pp := PreprepareImplementation.interface c1 n.1.1 i,
    p := EphemeralVoteImplementation.interface c2 n.1.2 i,
    c := EphemeralVoteImplementation.interface c3 n.2 i }

@[inline]
def hAt {Env LazySig : Type} (cd : Codec.Bytes RMsg)
    (c1 : Codec.Bytes PreprepareImplementation.Message)
    (c2 c3 : Codec.Bytes EphemeralVoteImplementation.Message)
    (n : RNode LazySig) (i : ProgramQuery.Input LazySig)
    (inp : Runtime.Input Env EphemeralBroadcastAPI.Context LazySig) :
    RNode LazySig × Env :=
  QueryShare.run3 PreprepareImplementation.handle
    EphemeralVoteImplementation.handle EphemeralVoteImplementation.handle cd
    c1 c2 c3 n (QueryShare.withCtx inp
      (EphemeralBroadcastImplementation.contextFast cd inp.evt
        (qs c1 c2 c3 n i) inp.ctx))

@[inline]
def enterVoteI {LazySig : Type} (unseal_ : PreprepareAPI.UnsealQ)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (node : EphemeralVoteImplementation.Node LazySig)
    (d : Runtime.Directory.Indexed) (v : Runtime.Verifier) (evt : Event) :
    Option (ViewProof × ViewValue × Option ValueCertificate) :=
  match evt with
  | .message emsg esigs =>
    match codec.dec emsg with
    | none => none
    | some msg =>
      match msg with
      | .vote src data proof =>
        if src ∈ node.votes then none
        else if src ≥ node.params.size then none
        else if esigs.length ≠ 1 then none
        else if proof.isNone then none
        else if node.cert.isSome then none
        else
          match codec.dec data with
          | some (.rawDigest _) =>
            let ok0 := unseal_ proof.get!
            let sig := esigs[0]!
            let ok := d.verifier v src data sig
            if ok () then
              match ok0 () with
              | some w => some (proof.get!, w.1, w.2)
              | none => none
            else none
          | _ => none
      | _ => none
  | _ => none

theorem enterVoteI_eq {LazySig : Type} (unseal_ : PreprepareAPI.UnsealQ)
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (node : EphemeralVoteImplementation.Node LazySig)
    (d : Runtime.Directory.Indexed) (v : Runtime.Verifier) (evt : Event) :
    enterVoteI unseal_ codec node d v evt =
      EphemeralVoteImplementation.processNewVoteHelper2 unseal_ codec node
        (d.verifier v) evt := rfl

@[inline]
def sendablePPI {LazySig : Type}
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (node : PreprepareImplementation.Node) (d : Runtime.Directory.Indexed)
    (i : ProgramQuery.Input LazySig) (unseal_ : PreprepareAPI.UnsealQ) :
    Option (ViewValue × Option ValueCertificate × ViewProof) :=
  match i.evt with
  | .message emsg esigs =>
    if node.recv.isNone && esigs.length == 1 &&
        (PreprepareImplementation.decodePay codec emsg).isSome then
      let msg := (PreprepareImplementation.decodePay codec emsg).get!
      let ok1 := d.verifier i.sys.verify (PreprepareImplementation.leader node)
        (PreprepareImplementation.ppData i.sys.hash codec msg) esigs[0]!
      let ores := unseal_ msg ()
      if ok1 () && ores.isSome then some (ores.get!.1, ores.get!.2, msg)
      else none
    else none
  | _ => none

theorem sendablePPI_eq {LazySig : Type}
    (codec : Codec.Bytes PreprepareImplementation.Message)
    (node : PreprepareImplementation.Node) (d : Runtime.Directory.Indexed)
    (i : ProgramQuery.Input LazySig) (unseal_ : PreprepareAPI.UnsealQ) :
    sendablePPI codec node d i unseal_ =
      PreprepareImplementation.checkSendableMessage codec node (i.atNodes d)
        unseal_ () := by
  obtain ⟨sys, evt⟩ := i
  cases evt with
  | message emsg esigs =>
    simp only [sendablePPI, PreprepareImplementation.checkSendableMessage,
      PreprepareImplementation.checkSendableMessageHelper,
      ProgramQuery.Input.atNodes]
    split <;> rfl
  | _ => rfl

@[inline]
def sendableVI {LazySig : Type}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (node : EphemeralVoteImplementation.Node LazySig)
    (d : Runtime.Directory.Indexed) (i : ProgramQuery.Input LazySig)
    (pf : EphemeralBroadcastAPI.CheckViewProofQ) :
    Option (ViewValue × ViewProof × ValueCertificate) :=
  if EphemeralVoteImplementation.voteMakesQuorum codec node i.evt then
    EphemeralVoteImplementation.checkSendableMessage codec node (i.atNodes d) pf
  else none

theorem sendableVI_eq {LazySig : Type}
    (codec : Codec.Bytes EphemeralVoteImplementation.Message)
    (node : EphemeralVoteImplementation.Node LazySig)
    (d : Runtime.Directory.Indexed) (i : ProgramQuery.Input LazySig)
    (pf : EphemeralBroadcastAPI.CheckViewProofQ) :
    sendableVI codec node d i pf =
      EphemeralVoteImplementation.checkSendableMessage codec node (i.atNodes d)
        pf := by
  rw [EphemeralVoteImplementation.checkSendableMessage_eq_impl]
  rfl

theorem enterViewI_eq {LazySig : Type}
    (c : Codec.Bytes EphemeralVoteImplementation.Message)
    (m : EphemeralVoteImplementation.Node LazySig) (i : ProgramQuery.Input LazySig)
    (u : PreprepareAPI.UnsealQ) :
    EphemeralVoteImplementation.checkEnterView c m (i.atNodes m.params.dir) u =
      if m.vproof.isNone then enterVoteI u c m m.params.dir i.sys.verify i.evt
      else none := by
  simp only [EphemeralVoteImplementation.checkEnterView, enterVoteI_eq]
  split <;> rfl

@[noinline]
def applyU (u : PreprepareAPI.UnsealQ) (p : ViewProof) :
    RuntimeLibrary.FutureOption (ViewValue × Option ValueCertificate) :=
  u p

open EphemeralBroadcastImplementation in
@[inline]
def prepareIntI {LazySig : Type} (c1 : Codec.Bytes PreprepareImplementation.Message)
    (c3 : Codec.Bytes EphemeralVoteImplementation.Message)
    (n : RNode LazySig) (i : ProgramQuery.Input LazySig)
    (ctx : EphemeralBroadcastAPI.Context) (evt : Event) :
    EphemeralVoteAPI.InterruptR :=
  let ctrl := ctx.interrupt ()
  let u := fun p => applyU ctx.unseal_ p
  let cview := if n.2.vproof.isNone then
      enterVoteI u c3 n.2 n.2.params.dir i.sys.verify i.evt
    else none
  if (match evt with | .interrupt => true | _ => false) &&
      (match ctrl with | .send .. => true | .wake _ =>
                        true | .noop => false) then
    interruptWake ctrl ctx.unseal_
  else if (match evt with | .message .. => true | _ => false) &&
        cview.isSome then
    EphemeralVoteAPI.InterruptR.wake (proof := cview.get!.1)
      (val := cview.get!.2.1) (ocert := cview.get!.2.2)
  else if !ctx.checkTimedOut () then
    let send := sendablePPI c1 n.1.1 n.1.1.params.dir i u
    if send.isSome then
      EphemeralVoteAPI.InterruptR.send send.get!.1 send.get!.2.2
    else
      EphemeralVoteAPI.InterruptR.noop
  else
    EphemeralVoteAPI.InterruptR.noop

open EphemeralBroadcastImplementation in
@[inline]
def commitIntI {LazySig : Type} (c1 : Codec.Bytes PreprepareImplementation.Message)
    (c2 : Codec.Bytes EphemeralVoteImplementation.Message)
    (n : RNode LazySig) (i : ProgramQuery.Input LazySig)
    (ctx : EphemeralBroadcastAPI.Context) (evt : Event) :
    EphemeralVoteAPI.InterruptR :=
  let ctrl := ctx.interrupt ()
  let u := fun p => applyU ctx.unseal_ p
  let pview := if n.1.2.vproof.isNone then
      enterVoteI u c2 n.1.2 n.1.2.params.dir i.sys.verify i.evt
    else none
  let ppsend := sendablePPI c1 n.1.1 n.1.1.params.dir i u
  if (match evt with | .interrupt => true | _ => false) &&
      (match ctrl with | .send .. => true | .wake _ =>
                        true | .noop => false) then
    interruptWake ctrl ctx.unseal_
  else if (match evt with | .message .. => true | _ => false) &&
        pview.isSome then
    EphemeralVoteAPI.InterruptR.wake (proof := pview.get!.1)
      (val := pview.get!.2.1) (ocert := pview.get!.2.2)
  else if !ctx.checkTimedOut () then
    let send := sendableVI c2 n.1.2 n.1.2.params.dir i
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

open EphemeralBroadcastImplementation in
@[inline]
def contextFastI {LazySig : Type} (cd : Codec.Bytes RMsg)
    (c1 : Codec.Bytes PreprepareImplementation.Message)
    (c2 c3 : Codec.Bytes EphemeralVoteImplementation.Message)
    (n : RNode LazySig) (i : ProgramQuery.Input LazySig) (evt : Event)
    (ctx0 : EphemeralBroadcastAPI.Context) : Context3 :=
  let box := memoUnseal ctx0.unseal_ (preprepareKey cd evt)
  let ctx := { ctx0 with unseal_ := box.fn }
  { pp := preprepareContext ctx evt,
    p := { interrupt := fun () => prepareIntI c1 c3 n i ctx evt,
           unseal_ := ctx.unseal_, retire := ctx.retire, hold := ctx.hold },
    c := { interrupt := fun () => commitIntI c1 c2 n i ctx evt,
           unseal_ := ctx.unseal_, retire := ctx.retire, hold := ctx.hold,
           dhint := EphemeralVoteImplementation.sendDigestOf c2 n.1.2 } }

theorem contextFastI_eq {LazySig : Type} (cd : Codec.Bytes RMsg)
    (c1 : Codec.Bytes PreprepareImplementation.Message)
    (c2 c3 : Codec.Bytes EphemeralVoteImplementation.Message)
    (n : RNode LazySig) (i : ProgramQuery.Input LazySig) (evt : Event)
    (ctx0 : EphemeralBroadcastAPI.Context) :
    contextFastI cd c1 c2 c3 n i evt ctx0 =
      EphemeralBroadcastImplementation.contextFast cd evt (qs c1 c2 c3 n i)
        ctx0 := by
  have hv : ∀ (c : Codec.Bytes EphemeralVoteImplementation.Message)
      (m : EphemeralVoteImplementation.Node LazySig) (u : PreprepareAPI.UnsealQ),
      (EphemeralVoteImplementation.interface c m i).nowEnterView u =
      (if m.vproof.isNone then
        enterVoteI u c m m.params.dir i.sys.verify i.evt else none) :=
    fun c m u => enterViewI_eq c m i u
  have hp : ∀ (m : PreprepareImplementation.Node) (u : PreprepareAPI.UnsealQ),
      (PreprepareImplementation.interface c1 m i).nowSendableMessage u () =
        sendablePPI c1 m m.params.dir i u :=
    fun m u => (sendablePPI_eq c1 m _ i u).symm
  have hs : ∀ (m : EphemeralVoteImplementation.Node LazySig) pf,
      (EphemeralVoteImplementation.interface c2 m i).nowSendableMessage pf =
        sendableVI c2 m m.params.dir i pf :=
    fun m pf => (sendableVI_eq c2 m _ i pf).symm
  unfold EphemeralBroadcastImplementation.contextFast
    EphemeralBroadcastImplementation.context
    EphemeralBroadcastImplementation.prepareContext
    EphemeralBroadcastImplementation.commitContext
    EphemeralBroadcastImplementation.prepareInterrupt
    EphemeralBroadcastImplementation.commitInterrupt
  simp only [contextFastI, EphemeralBroadcastImplementation.contextFast,
    EphemeralBroadcastImplementation.context,
    EphemeralBroadcastImplementation.prepareContext,
    EphemeralBroadcastImplementation.commitContext,
    EphemeralBroadcastImplementation.prepareInterrupt,
    EphemeralBroadcastImplementation.commitInterrupt,
    EphemeralBroadcastImplementation.prepareInterruptHelper,
    EphemeralBroadcastImplementation.commitInterruptHelper,
    prepareIntI, commitIntI, qs, hv, hp, hs, applyU]
  rfl

@[inline]
def hAtI {Env LazySig : Type} (cd : Codec.Bytes RMsg)
    (c1 : Codec.Bytes PreprepareImplementation.Message)
    (c2 c3 : Codec.Bytes EphemeralVoteImplementation.Message)
    (n : RNode LazySig) (i : ProgramQuery.Input LazySig)
    (inp : Runtime.Input Env EphemeralBroadcastAPI.Context LazySig) :
    RNode LazySig × Env :=
  QueryShare.run3 PreprepareImplementation.handle
    EphemeralVoteImplementation.handle EphemeralVoteImplementation.handle cd
    c1 c2 c3 n (QueryShare.withCtx inp
      (contextFastI cd c1 c2 c3 n i inp.evt inp.ctx))

@[csimp] theorem hAt_eq_I : @hAt = @hAtI := by
  funext Env LazySig cd c1 c2 c3 n i inp
  simp only [hAt, hAtI, contextFastI_eq]

def roundC {Env LazySig : Type} :
    QueryShare.Compiled (RNode LazySig) Env RMsg EphemeralBroadcastAPI.Context
      LazySig EphemeralBroadcastAPI.Query (RK LazySig) :=
  { q := fun cd n i =>
      { cd := cd, c1 := SumCodec3.codec1 cd, c2 := SumCodec3.codec2 cd,
        c3 := SumCodec3.codec3 cd, n := n, i := i },
    qOf := fun k => EphemeralBroadcastImplementation.interface k.cd k.i.evt
      (qs k.c1 k.c2 k.c3 k.n k.i),
    h := fun cd n inp ok =>
      match ok with
      | some k => hAt cd k.c1 k.c2 k.c3 n k.i inp
      | none => hAt cd (SumCodec3.codec1 cd) (SumCodec3.codec2 cd)
          (SumCodec3.codec3 cd) n (QueryShare.qin inp) inp }

theorem round_handle {Env LazySig : Type} (cd : Codec.Bytes RMsg)
    (n : RNode LazySig)
    (inp : Runtime.Input Env EphemeralBroadcastAPI.Context LazySig) :
    hAt cd (SumCodec3.codec1 cd) (SumCodec3.codec2 cd) (SumCodec3.codec3 cd) n
        (QueryShare.qin inp) inp =
      (roundLeaf (Env := Env) (LazySig := LazySig)).handle cd n inp := by
  rw [QueryShare.fold1_handle]
  simp only [hAt, ProgramBuilderSum3.fold3]
  rw [QueryShare.run3_eq]
  rfl

def roundK {Env LazySig : Type} :
    QueryShare.LeafK EphemeralBroadcastAPI.Parameters (RNode LazySig) Env RMsg
      EphemeralBroadcastAPI.Context LazySig EphemeralBroadcastAPI.Query
      (RK LazySig) :=
  { leaf := roundLeaf,
    c := roundC,
    ok := ⟨fun _ _ _ => rfl, fun cd n inp => round_handle cd n inp,
      fun cd n inp => round_handle cd n inp⟩ }

@[inline]
def nowCommitR {LazySig : Type} (k : RK LazySig)
    (pfcheck : EphemeralBroadcastAPI.CheckViewProofQ) : Option ViewValue :=
  EphemeralBroadcastImplementation.nowCommit
    (EphemeralVoteImplementation.checkSendableMessage k.c3 k.n.2
      (k.i.atNodes k.n.2.params.dir)) pfcheck

@[inline]
def nowEnterViewR {LazySig : Type} (k : RK LazySig)
    (unseal_ : PreprepareAPI.UnsealQ) (checkTimedOut : Runtime.Future) :
    Option (ViewProof × ViewValue × Option ValueCertificate) :=
  EphemeralBroadcastImplementation.nowEnterView
    (EphemeralVoteImplementation.getViewProof k.n.1.2)
    (PreprepareImplementation.checkSendableMessage k.c1 k.n.1.1
      (k.i.atNodes k.n.1.1.params.dir))
    (EphemeralVoteImplementation.checkEnterView k.c2 k.n.1.2
      (k.i.atNodes k.n.1.2.params.dir))
    (EphemeralVoteImplementation.checkEnterView k.c3 k.n.2
      (k.i.atNodes k.n.2.params.dir))
    unseal_ checkTimedOut

@[inline]
def nowCommitRI {LazySig : Type} (k : RK LazySig)
    (pfcheck : EphemeralBroadcastAPI.CheckViewProofQ) : Option ViewValue :=
  let res := sendableVI k.c3 k.n.2 k.n.2.params.dir k.i pfcheck
  if res.isSome then some res.get!.1 else none

@[csimp] theorem nowCommitR_eq_I : @nowCommitR = @nowCommitRI := by
  funext LazySig k pf
  simp only [nowCommitR, nowCommitRI, sendableVI_eq]
  rfl

@[inline]
def nowEnterViewRI {LazySig : Type} (k : RK LazySig)
    (unseal_ : PreprepareAPI.UnsealQ) (checkTimedOut : Runtime.Future) :
    Option (ViewProof × ViewValue × Option ValueCertificate) :=
  let pview := if k.n.1.2.vproof.isNone then
      enterVoteI unseal_ k.c2 k.n.1.2 k.n.1.2.params.dir k.i.sys.verify k.i.evt
    else none
  if pview.isSome then pview
  else
    let cview := if k.n.2.vproof.isNone then
        enterVoteI unseal_ k.c3 k.n.2 k.n.2.params.dir k.i.sys.verify k.i.evt
      else none
    if cview.isSome then cview
    else if (match k.n.1.2.vproof with | some v => some v.1 | none => none).isNone then
      let ppview := sendablePPI k.c1 k.n.1.1 k.n.1.1.params.dir k.i unseal_
      if ppview.isSome && !checkTimedOut () then
        some (ppview.get!.2.2, ppview.get!.1, ppview.get!.2.1)
      else none
    else none

@[csimp] theorem nowEnterViewR_eq_I : @nowEnterViewR = @nowEnterViewRI := by
  funext LazySig k u f
  simp only [nowEnterViewR, nowEnterViewRI,
    EphemeralBroadcastImplementation.nowEnterView, enterViewI_eq,
    ← sendablePPI_eq]
  rcases h2 : k.n.1.2.vproof with _ | ⟨w⟩ <;>
    simp [EphemeralVoteImplementation.getViewProof, h2] <;>
    split_ifs <;> simp_all

theorem routed_fn {MPP PP N E M C L Q K : Type}
    (c : QueryShare.Compiled N E M C L Q K) (init : PP → N)
    (empty : PP → N → Bool) (pre : N → Bool)
    (iface : Codec.Bytes M → N → ProgramQuery.Input L → Q)
    (pgen : Nat → MPP → PP) (cd : Codec.Bytes (Nat × M))
    (n : JoinProgram.MapNode MPP Nat N) (i : ProgramQuery.Input L)
    {q : ProgramBuilder.NatQuery Q} {km : Nat × M} {k : K} {cdk : Codec.Bytes M}
    (h : (QueryShare.foldNatC (E := E) (C := C) c init empty pre iface pgen).q
      cd n i = .routed q km k cdk) :
    (∃ msg sigs, i.evt = .message msg sigs ∧ cd.dec msg = some km) ∧
      q.fn km.1 = c.qOf k ∧
      ∃ cd' n' i', k = c.q cd' n' i' := by
  simp only [QueryShare.foldNatC] at h
  split at h
  · rename_i km' hkd
    simp only [QueryShare.KN.routed.injEq] at h
    obtain ⟨hq, hkm, hk, -⟩ := h
    subst hq hkm hk
    refine ⟨?_, by simp, _, _, _, rfl⟩
    cases he : i.evt with
    | message msg sigs =>
      rw [he] at hkd
      exact ⟨msg, sigs, rfl, hkd⟩
    | interrupt => rw [he] at hkd; cases hkd
    | timeout t => rw [he] at hkd; cases hkd
  · cases h

theorem plain_kd {MPP PP N E M C L Q K : Type}
    (c : QueryShare.Compiled N E M C L Q K) (init : PP → N)
    (empty : PP → N → Bool) (pre : N → Bool)
    (iface : Codec.Bytes M → N → ProgramQuery.Input L → Q)
    (pgen : Nat → MPP → PP) (cd : Codec.Bytes (Nat × M))
    (n : JoinProgram.MapNode MPP Nat N) (i : ProgramQuery.Input L)
    {q : ProgramBuilder.NatQuery Q}
    (h : (QueryShare.foldNatC (E := E) (C := C) c init empty pre iface pgen).q
      cd n i = .plain q) :
    ProgramBuilder.evtDecode cd.dec i.evt = none := by
  simp only [QueryShare.foldNatC] at h
  split at h
  · cases h
  · assumption

@[inline]
def nowCommitS {K M N : Type} (rd : K → EphemeralBroadcastAPI.CheckViewProofQ →
      Option ViewValue)
    (k : QueryShare.K1L (QueryShare.KN EphemeralBroadcastAPI.Query K M)
      (Nat × M) N) (checks : SlotMultiviewAPI.Checks) : Option ViewValue :=
  match k.k with
  | .routed q km kr _ =>
    rd kr (EphemeralBroadcastAPI.checkViewProof
      (SlotMultiviewImplementation.unsealImpl q km.1 checks))
  | .plain _ => none

@[inline]
def nowEnteredS {K M N : Type} (rd : K → PreprepareAPI.UnsealQ →
      Runtime.Future → Option (ViewProof × ViewValue × Option ValueCertificate))
    (k : QueryShare.K1L (QueryShare.KN EphemeralBroadcastAPI.Query K M)
      (Nat × M) N) (checks : SlotMultiviewAPI.Checks) :
    Option (Nat × ViewProof) :=
  match k.k with
  | .routed q km kr _ =>
    match rd kr (SlotMultiviewImplementation.unsealImpl q km.1 checks)
        RuntimeLibrary.futureFalse with
    | some r => some (km.1, r.1)
    | none => none
  | .plain _ => none

theorem nowCommitS_eq {MPP PP N E M C L K : Type}
    (c : QueryShare.Compiled N E M C L EphemeralBroadcastAPI.Query K)
    (init : PP → N) (empty : PP → N → Bool) (pre : N → Bool)
    (iface : Codec.Bytes M → N → ProgramQuery.Input L →
      EphemeralBroadcastAPI.Query) (pgen : Nat → MPP → PP)
    (rd : K → EphemeralBroadcastAPI.CheckViewProofQ → Option ViewValue)
    (hrd : ∀ cd n i pf, rd (c.q cd n i) pf = (c.qOf (c.q cd n i)).nowCommit pf)
    (cd : Codec.Bytes (Nat × M)) (n : JoinProgram.MapNode MPP Nat N)
    (i : ProgramQuery.Input L) (checks : SlotMultiviewAPI.Checks) :
    nowCommitS rd ⟨(QueryShare.foldNatC (E := E) (C := C) c init empty pre
        iface pgen).q cd n i, cd, i.evt, n⟩ checks =
      SlotMultiviewImplementation.nowCommitImpl cd i.evt
        ((QueryShare.foldNatC (E := E) (C := C) c init empty pre iface
          pgen).q cd n i).query checks := by
  cases h : (QueryShare.foldNatC (E := E) (C := C) c init empty pre iface
      pgen).q cd n i with
  | routed q km kr cdk =>
    obtain ⟨⟨msg, sigs, he, hd⟩, hfn, cd', n', i', hk⟩ := routed_fn c init empty
      pre iface pgen cd n i h
    subst hk
    simp only [nowCommitS, SlotMultiviewImplementation.nowCommitImpl,
      SlotMultiviewImplementation.nowCommitHelper, he, hd, QueryShare.KN.query,
      hfn, hrd]
  | plain q =>
    have hkd := plain_kd c init empty pre iface pgen cd n i h
    simp only [nowCommitS, SlotMultiviewImplementation.nowCommitImpl,
      SlotMultiviewImplementation.nowCommitHelper]
    cases he : i.evt with
    | message msg sigs =>
      rw [he] at hkd
      simp only [ProgramBuilder.evtDecode] at hkd
      simp only [hkd]
    | interrupt => rfl
    | timeout t => rfl

theorem nowEnteredS_eq {MPP PP N E M C L K : Type}
    (c : QueryShare.Compiled N E M C L EphemeralBroadcastAPI.Query K)
    (init : PP → N) (empty : PP → N → Bool) (pre : N → Bool)
    (iface : Codec.Bytes M → N → ProgramQuery.Input L →
      EphemeralBroadcastAPI.Query) (pgen : Nat → MPP → PP)
    (rd : K → PreprepareAPI.UnsealQ → Runtime.Future →
      Option (ViewProof × ViewValue × Option ValueCertificate))
    (hrd : ∀ cd n i u f,
      rd (c.q cd n i) u f = (c.qOf (c.q cd n i)).nowEnterView u f)
    (cd : Codec.Bytes (Nat × M)) (n : JoinProgram.MapNode MPP Nat N)
    (i : ProgramQuery.Input L) (checks : SlotMultiviewAPI.Checks) :
    nowEnteredS rd ⟨(QueryShare.foldNatC (E := E) (C := C) c init empty pre
        iface pgen).q cd n i, cd, i.evt, n⟩ checks =
      SlotMultiviewImplementation.nowEnteredImpl cd i.evt
        ((QueryShare.foldNatC (E := E) (C := C) c init empty pre iface
          pgen).q cd n i).query checks := by
  cases h : (QueryShare.foldNatC (E := E) (C := C) c init empty pre iface
      pgen).q cd n i with
  | routed q km kr cdk =>
    obtain ⟨⟨msg, sigs, he, hd⟩, hfn, cd', n', i', hk⟩ := routed_fn c init empty
      pre iface pgen cd n i h
    subst hk
    simp only [nowEnteredS, SlotMultiviewImplementation.nowEnteredImpl,
      SlotMultiviewImplementation.nowEnteredHelper, he, hd, QueryShare.KN.query,
      hfn, hrd]
    try rfl
  | plain q =>
    have hkd := plain_kd c init empty pre iface pgen cd n i h
    simp only [nowEnteredS, SlotMultiviewImplementation.nowEnteredImpl,
      SlotMultiviewImplementation.nowEnteredHelper]
    cases he : i.evt with
    | message msg sigs =>
      rw [he] at hkd
      simp only [ProgramBuilder.evtDecode] at hkd
      simp only [hkd]
    | interrupt => rfl
    | timeout t => rfl

@[inline]
def nowCommitL {K M N : Type}
    (rd : K → SlotMultiviewAPI.Checks → Option ViewValue)
    (k : QueryShare.K1L (QueryShare.KN SlotMultiviewAPI.Query K M)
      (SeqNum × M) N) (unseal_ : LogAPI.UnsealQ)
    (checkEpoch : LogAPI.CheckEpochQ) (merge : LogAPI.MergeQ) :
    Option (SeqNum × ViewValue) :=
  match k.k with
  | .routed _ km ks _ =>
    let res := rd ks (LogImplementation.checks km.1 unseal_ checkEpoch merge)
    if res.isSome then some (km.1, res.get!) else none
  | .plain _ => none

@[inline]
def nowEnteredL {K M N : Type}
    (rd : K → SlotMultiviewAPI.Checks → Option (Nat × ViewProof))
    (k : QueryShare.K1L (QueryShare.KN SlotMultiviewAPI.Query K M)
      (SeqNum × M) N) (unseal_ : LogAPI.UnsealQ)
    (checkEpoch : LogAPI.CheckEpochQ) (merge : LogAPI.MergeQ) :
    Option (SeqNum × Nat × ViewProof) :=
  match k.k with
  | .routed _ km ks _ =>
    match rd ks (LogImplementation.checks km.1 unseal_ checkEpoch merge) with
    | some r => some (km.1, r.1, r.2)
    | none => none
  | .plain _ => none

theorem nowCommitL_eq {MPP PP N E M C L K : Type}
    (c : QueryShare.Compiled N E M C L SlotMultiviewAPI.Query K)
    (init : PP → N) (empty : PP → N → Bool) (pre : N → Bool)
    (iface : Codec.Bytes M → N → ProgramQuery.Input L → SlotMultiviewAPI.Query)
    (pgen : Nat → MPP → PP)
    (rd : K → SlotMultiviewAPI.Checks → Option ViewValue)
    (hrd : ∀ cd n i ch, rd (c.q cd n i) ch = (c.qOf (c.q cd n i)).nowCommit ch)
    (cd : Codec.Bytes (Nat × M)) (n : JoinProgram.MapNode MPP Nat N)
    (i : ProgramQuery.Input L) (u : LogAPI.UnsealQ) (ce : LogAPI.CheckEpochQ)
    (mg : LogAPI.MergeQ) :
    nowCommitL rd ⟨(QueryShare.foldNatC (E := E) (C := C) c init empty pre
        iface pgen).q cd n i, cd, i.evt, n⟩ u ce mg =
      LogImplementation.nowCommitImpl cd i.evt
        ((QueryShare.foldNatC (E := E) (C := C) c init empty pre iface
          pgen).q cd n i).query u ce mg := by
  cases h : (QueryShare.foldNatC (E := E) (C := C) c init empty pre iface
      pgen).q cd n i with
  | routed q km kr cdk =>
    obtain ⟨⟨msg, sigs, he, hd⟩, hfn, cd', n', i', hk⟩ := routed_fn c init empty
      pre iface pgen cd n i h
    subst hk
    obtain ⟨num, m⟩ := km
    simp only [nowCommitL, LogImplementation.nowCommitImpl,
      LogImplementation.nowCommitHelper, he, hd, QueryShare.KN.query]
    simp only at hfn
    simp only [hfn, hrd]
  | plain q =>
    have hkd := plain_kd c init empty pre iface pgen cd n i h
    simp only [nowCommitL, LogImplementation.nowCommitImpl,
      LogImplementation.nowCommitHelper]
    cases he : i.evt with
    | message msg sigs =>
      rw [he] at hkd
      simp only [ProgramBuilder.evtDecode] at hkd
      simp only [hkd]
    | interrupt => rfl
    | timeout t => rfl

theorem nowEnteredL_eq {MPP PP N E M C L K : Type}
    (c : QueryShare.Compiled N E M C L SlotMultiviewAPI.Query K)
    (init : PP → N) (empty : PP → N → Bool) (pre : N → Bool)
    (iface : Codec.Bytes M → N → ProgramQuery.Input L → SlotMultiviewAPI.Query)
    (pgen : Nat → MPP → PP)
    (rd : K → SlotMultiviewAPI.Checks → Option (Nat × ViewProof))
    (hrd : ∀ cd n i ch, rd (c.q cd n i) ch = (c.qOf (c.q cd n i)).nowEntered ch)
    (cd : Codec.Bytes (Nat × M)) (n : JoinProgram.MapNode MPP Nat N)
    (i : ProgramQuery.Input L) (u : LogAPI.UnsealQ) (ce : LogAPI.CheckEpochQ)
    (mg : LogAPI.MergeQ) :
    nowEnteredL rd ⟨(QueryShare.foldNatC (E := E) (C := C) c init empty pre
        iface pgen).q cd n i, cd, i.evt, n⟩ u ce mg =
      LogImplementation.nowEnteredImpl cd i.evt
        ((QueryShare.foldNatC (E := E) (C := C) c init empty pre iface
          pgen).q cd n i).query u ce mg := by
  cases h : (QueryShare.foldNatC (E := E) (C := C) c init empty pre iface
      pgen).q cd n i with
  | routed q km kr cdk =>
    obtain ⟨⟨msg, sigs, he, hd⟩, hfn, cd', n', i', hk⟩ := routed_fn c init empty
      pre iface pgen cd n i h
    subst hk
    obtain ⟨num, m⟩ := km
    simp only [nowEnteredL, LogImplementation.nowEnteredImpl,
      LogImplementation.nowEnteredHelper, he, hd, QueryShare.KN.query]
    simp only at hfn
    simp only [hfn, hrd]
    try rfl
  | plain q =>
    have hkd := plain_kd c init empty pre iface pgen cd n i h
    simp only [nowEnteredL, LogImplementation.nowEnteredImpl,
      LogImplementation.nowEnteredHelper]
    cases he : i.evt with
    | message msg sigs =>
      rw [he] at hkd
      simp only [ProgramBuilder.evtDecode] at hkd
      simp only [hkd]
    | interrupt => rfl
    | timeout t => rfl

abbrev SlotK (LazySig N : Type) :=
  QueryShare.K1L (QueryShare.KN EphemeralBroadcastAPI.Query (RK LazySig) RMsg)
    (Nat × RMsg) N

abbrev LogK (LazySig N N' : Type) :=
  QueryShare.K1L (QueryShare.KN SlotMultiviewAPI.Query (SlotK LazySig N') (Nat ×
    RMsg)) (SeqNum × (Nat × RMsg)) N

@[inline]
def logQ {LazySig N N' : Type} (k : LogK LazySig N N') : LogAPI.Query :=
  let qy := k.k.query
  { nowCommit := nowCommitL (nowCommitS nowCommitR) k,
    summary := LogImplementation.summaryImpl qy,
    commitCert := LogImplementation.commitCertImpl qy,
    checkCert := LogImplementation.checkCertImpl qy,
    nowEntered := nowEnteredL (nowEnteredS nowEnterViewR) k }

theorem logQ_eq {Env LazySig MPP1 PP1 MPP2 PP2 SC LC LP LP' : Type}
    (init1 : PP1 → RNode LazySig) (empty1 : PP1 → RNode LazySig → Bool)
    (pre1 : RNode LazySig → Bool)
    (iface1 : Codec.Bytes RMsg → RNode LazySig → ProgramQuery.Input LazySig →
      EphemeralBroadcastAPI.Query) (pgen1 : Nat → MPP1 → PP1)
    (sme : ProgramBuilder.Edge (Nat × RMsg) MPP1 SC
      (JoinProgram.MapContext Nat EphemeralBroadcastAPI.Context)
      (ProgramBuilder.NatQuery EphemeralBroadcastAPI.Query)
      SlotMultiviewAPI.Context SlotMultiviewAPI.Query)
    (hs : ∀ cd evt qy, sme.qy cd evt qy =
      SlotMultiviewImplementation.interfaceRaw cd evt qy)
    (init2 : PP2 → JoinProgram.MapNode MPP1 Nat (RNode LazySig))
    (empty2 : PP2 → JoinProgram.MapNode MPP1 Nat (RNode LazySig) → Bool)
    (pre2 : JoinProgram.MapNode MPP1 Nat (RNode LazySig) → Bool)
    (iface2 : Codec.Bytes (Nat × RMsg) → JoinProgram.MapNode MPP1 Nat
      (RNode LazySig) → ProgramQuery.Input LazySig → SlotMultiviewAPI.Query)
    (pgen2 : Nat → MPP2 → PP2)
    (le : ProgramBuilder.Edge (SeqNum × (Nat × RMsg)) LP LP'
      (JoinProgram.MapContext Nat SlotMultiviewAPI.Context)
      (ProgramBuilder.NatQuery SlotMultiviewAPI.Query) LC LogAPI.Query)
    (hl : ∀ cd evt qy, le.qy cd evt qy =
      LogImplementation.interfaceRaw cd evt qy)
    (ctx0 : Codec.Bytes (SeqNum × (Nat × RMsg)) → Event → LC →
      JoinProgram.MapContext Nat SlotMultiviewAPI.Context)
    (cd : Codec.Bytes (SeqNum × (Nat × RMsg)))
    (n : JoinProgram.MapNode MPP2 Nat (JoinProgram.MapNode MPP1 Nat
      (RNode LazySig))) (i : ProgramQuery.Input LazySig) :
    let c := QueryShare.fold1NoQLazyC (QueryShare.foldNatC (E := Env)
      (QueryShare.fold1LazyC (QueryShare.foldNatC (roundC (Env := Env)) init1
        empty1 pre1 iface1 pgen1) sme) init2 empty2 pre2 iface2 pgen2) le ctx0
    logQ (c.q cd n i) = c.qOf (c.q cd n i) := by
  intro c
  simp only [c, QueryShare.fold1NoQLazyC, hl, LogImplementation.interfaceRaw,
    logQ]
  congr 1
  · funext u ce mg
    refine nowCommitL_eq _ _ _ _ _ _ _ (fun cd' n' i' ch => ?_) cd n i u ce mg
    simp only [QueryShare.fold1LazyC, hs,
      SlotMultiviewImplementation.interfaceRaw]
    exact nowCommitS_eq _ _ _ _ _ _ _ (fun _ _ _ _ => rfl) cd' n' i' ch
  · funext u ce mg
    refine nowEnteredL_eq _ _ _ _ _ _ _ (fun cd' n' i' ch => ?_) cd n i u ce mg
    simp only [QueryShare.fold1LazyC, hs,
      SlotMultiviewImplementation.interfaceRaw]
    exact nowEnteredS_eq _ _ _ _ _ _ _ (fun _ _ _ _ _ => rfl) cd' n' i' ch

theorem logQ_eqC {Env LazySig MPP1 PP1 MPP2 PP2 SC LC LP LP' : Type}
    (init1 : PP1 → RNode LazySig) (empty1 : PP1 → RNode LazySig → Bool)
    (pre1 : RNode LazySig → Bool)
    (iface1 : Codec.Bytes RMsg → RNode LazySig → ProgramQuery.Input LazySig →
      EphemeralBroadcastAPI.Query) (pgen1 : Nat → MPP1 → PP1)
    (sme : ProgramBuilder.Edge (Nat × RMsg) MPP1 SC
      (JoinProgram.MapContext Nat EphemeralBroadcastAPI.Context)
      (ProgramBuilder.NatQuery EphemeralBroadcastAPI.Query)
      SlotMultiviewAPI.Context SlotMultiviewAPI.Query)
    (hs : ∀ cd evt qy, sme.qy cd evt qy =
      SlotMultiviewImplementation.interfaceRaw cd evt qy)
    (init2 : PP2 → JoinProgram.MapNode MPP1 Nat (RNode LazySig))
    (empty2 : PP2 → JoinProgram.MapNode MPP1 Nat (RNode LazySig) → Bool)
    (pre2 : JoinProgram.MapNode MPP1 Nat (RNode LazySig) → Bool)
    (iface2 : Codec.Bytes (Nat × RMsg) → JoinProgram.MapNode MPP1 Nat
      (RNode LazySig) → ProgramQuery.Input LazySig → SlotMultiviewAPI.Query)
    (pgen2 : Nat → MPP2 → PP2)
    (c2 : QueryShare.Compiled (JoinProgram.MapNode MPP2 Nat
      (JoinProgram.MapNode MPP1 Nat (RNode LazySig))) Env
      (SeqNum × (Nat × RMsg))
      (JoinProgram.MapContext Nat SlotMultiviewAPI.Context) LazySig
      (ProgramBuilder.NatQuery SlotMultiviewAPI.Query)
      (QueryShare.KN SlotMultiviewAPI.Query
        (QueryShare.K1L (QueryShare.KN EphemeralBroadcastAPI.Query
          (RK LazySig) RMsg) (Nat × RMsg)
          (JoinProgram.MapNode MPP1 Nat (RNode LazySig))) (Nat × RMsg)))
    (hq : c2.q = (QueryShare.foldNatC (E := Env)
      (QueryShare.fold1LazyC (QueryShare.foldNatC (roundC (Env := Env)) init1
        empty1 pre1 iface1 pgen1) sme) init2 empty2 pre2 iface2 pgen2).q)
    (hqOf : c2.qOf = (QueryShare.foldNatC (E := Env)
      (QueryShare.fold1LazyC (QueryShare.foldNatC (roundC (Env := Env)) init1
        empty1 pre1 iface1 pgen1) sme) init2 empty2 pre2 iface2 pgen2).qOf)
    (le : ProgramBuilder.Edge (SeqNum × (Nat × RMsg)) LP LP'
      (JoinProgram.MapContext Nat SlotMultiviewAPI.Context)
      (ProgramBuilder.NatQuery SlotMultiviewAPI.Query) LC LogAPI.Query)
    (hl : ∀ cd evt qy, le.qy cd evt qy =
      LogImplementation.interfaceRaw cd evt qy)
    (ctx0 : Codec.Bytes (SeqNum × (Nat × RMsg)) → Event → LC →
      JoinProgram.MapContext Nat SlotMultiviewAPI.Context)
    (cd : Codec.Bytes (SeqNum × (Nat × RMsg)))
    (n : JoinProgram.MapNode MPP2 Nat (JoinProgram.MapNode MPP1 Nat
      (RNode LazySig))) (i : ProgramQuery.Input LazySig) :
    let c := QueryShare.fold1NoQLazyC c2 le ctx0
    logQ (c.q cd n i) = c.qOf (c.q cd n i) := by
  obtain ⟨q2, qOf2, h2⟩ := c2
  subst hq hqOf
  exact logQ_eq init1 empty1 pre1 iface1 pgen1 sme hs init2 empty2 pre2
    iface2 pgen2 le hl ctx0 cd n i

end LogReaders
