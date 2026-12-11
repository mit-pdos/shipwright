import Framework.Link.TopLevel
import Framework.Linkaux.Spec
import Framework.Linkaux.Spec2
import Framework.Linkaux.QueryShare
import Framework.Linkaux.DecAt
import Framework.GenCodec
import Framework.GenCached
import Lib4.Pbft3.EphemeralBroadcastImplementation
import Lib4.Pbft3.EphemeralVoteImplementation
import Lib4.Pbft3.EpochMultiviewImplementation
import Lib4.Pbft3.PreprepareImplementation
import Lib4.Pbft3.RSMImplementation
import Lib4.Pbft3.SlotMultiviewImplementation
import Lib4.Pbft3.LogReaders
import Lib4.Pbft3.ProgramBuilderSum2Example
import Lib4.Pbft3.LogManagerImplementation
import Lib4.Pbft3.CoreReqImplementation
import Lib4.Pbft3.ReplicatedLogServiceJoin
import Lib4.Pbft3.LogTree

open Runtime (NodeID PublicKey Time Event Signature Verifier)
open ProtocolDefinitions (SeqNum)

namespace RSMCore

abbrev Node := LogManagerImplementation.Node × CoreReqImplementation.NodeD

abbrev Message := ReplicatedLogServiceAPI.SplitMessage

@[inline]
def leaf {Env LazySig : Type} :=
  ProgramBuilderSum2.fold2 (ProgramBuilderSum2.Tree2.mk
    (LogManagerImplementation.leaf (Env := Env) (LazySig := LazySig))
    (CoreReqImplementation.leaf (Env := Env) (LazySig := LazySig)))

@[inline]
def handleIL {Env LazySig : Type} (codec : Codec.Bytes Message) (n : Node)
    (inp : Runtime.Input Env
      (JoinProgram2Sum.X2 LogManagerAPI.Context CoreReqAPI.Context) LazySig)
    (ledger : ExecutionLedger.Ledger) : Node × Env :=
  let r1 := LogManagerImplementation.handleHelperL (SumCodec2.codec1 codec) n.1
    (Runtime.Input.atNodes n.1.params.dir
      ⟨inp.sys, inp.env, inp.ctx.first, .interrupt⟩) ledger
  let r2 := CoreReqImplementation.handleD (SumCodec2.codec2 codec) n.2
    ⟨inp.sys, r1.2, inp.ctx.second, .interrupt⟩
  ((r1.1, r2.1), r2.2)

theorem handle_L {Env LazySig : Type} (codec : Codec.Bytes Message) (n : Node)
    (inp : Runtime.Input Env
      (JoinProgram2Sum.X2 LogManagerAPI.Context CoreReqAPI.Context) LazySig)
    (h : inp.evt = .interrupt) :
    (leaf (Env := Env) (LazySig := LazySig)).handle codec n inp =
      handleIL codec n inp
        (ExecutionLedger.step inp.ctx.first.wellformed n.1.params.issuers
          n.1.params.period n.1.ledger (inp.ctx.first.record)
          (inp.ctx.first.run)).1 := by
  obtain ⟨sys, env, ctx, evt⟩ := inp
  subst h
  rfl

theorem passLeaf_eq {PP N E M C L Q : Type} (t : ProgramBuilder.Leaf PP N E M C L Q) :
    ProgramBuilder.fold1 (ProgramBuilder.Tree1.mk t
      (ProgramBuilder.Edge.mk t.pp0 (fun p => p) (fun _ _ _ c => c) (fun _ _ q => q))) = t :=
  rfl

end RSMCore

namespace RSMMainI

open ReplicatedLogServiceImplementation (Query3 Context3)

@[inline]
def qyFnI (_codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (_evt : Event)
    (q : JoinProgram2Sum.X2 LogManagerAPI.Query CoreReqAPI.Query) : CoreAPI.Query :=
  let l := q.first
  let c := q.second
  { epoch := c.epoch, ecert := c.ecert, suspected := c.suspected, top := c.top,
    slots := c.slots, leads := c.leads, woken := c.woken, pending := c.pending,
    heldBatch := c.heldBatch, holds := c.holds, relayed := c.relayed,
    admitting := c.admitting, delivered := l.delivered, executed := l.executed,
    expected := l.expected, expectedAfter := l.expectedAfter,
    progress := l.progress, recorded := l.recorded,
    recordedCount := l.recordedCount, hi := l.hi, low := l.low,
    stableCert := l.stableCert, stableState := l.stableState,
    checkCheckpoint := l.checkCheckpoint, window := l.window,
    nowStable := l.nowStable, progressAfter := l.progressAfter,
    self := c.self, ppspeculate := c.ppspeculate, maxBatch := c.maxBatch, wm := c.wm, wmCert := c.wmCert,
    runs := c.runs, runs_ok := c.runs_ok }

@[inline]
def viewQueryI {M : Type} (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M))
    (evt : Event) (qy : ReplicatedLogServiceAPI.QueryJ) : Query3 :=
  { first := { first := qy.first.first,
               second := qyFnI (ReplicatedLogServiceImplementation.coreCodecJ codec) evt
                 qy.first.second },
    second := qy.second }

@[csimp] theorem viewQuery_eq_I :
    @ReplicatedLogServiceImplementation.viewQuery = @viewQueryI := rfl

@[inline]
def lmCtxI (cq : CoreReqAPI.Query) (ctx : CoreAPI.Context) : LogManagerAPI.Context :=
  { wellformed := ctx.wellformed, record := ctx.record, run := ctx.run,
    snapshot := ctx.snapshot, stable := ctx.stable,
    decisionOf := ctx.decisionOf, fetched := ctx.fetched, base := ctx.base,
    behind := ctx.behind, holding := cq.holding,
    peerInitial := cq.initial,
    wm := cq.wm, wmCert := cq.wmCert }

@[inline]
def crCtxI (lq : LogManagerAPI.Query) (evt : Event) (ctx : CoreAPI.Context) :
    CoreReqAPI.Context :=
  { incoming := match evt with
      | .message _ _ => fun _ => none
      | _ => ctx.incoming,
    readRequest := ctx.readRequest, expected := ctx.expected,
    wellformed := ctx.wellformed, executed := ctx.executed,
    decided := ctx.decided, proposed := ctx.proposed,
    newCertificate := ctx.newCertificate, checkEpoch := ctx.checkEpoch,
    entered := ctx.entered, voting := ctx.voting,
    installed := fun _ => lq.installedAt ctx.wellformed ctx.record
      ctx.run ctx.stable,
    peerQuiet := lq.quiet, peerInitial := lq.initial, behind := ctx.behind,
    certified := ctx.certified }

@[inline]
def ctxFnI (_codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (evt : Event)
    (q : JoinProgram2Sum.X2 LogManagerAPI.Query CoreReqAPI.Query)
    (ctx : CoreAPI.Context) :
    JoinProgram2Sum.X2 LogManagerAPI.Context CoreReqAPI.Context :=
  { first := lmCtxI q.second ctx, second := crCtxI q.first evt ctx }

@[csimp] theorem ctxFn_eq_I : @ReplicatedLogServiceImplementation.ctxFn = @ctxFnI := rfl

@[inline]
def offerI (mc : CoreAPI.Query) (ctx : ReplicatedLogServiceAPI.Context) :
    Option CoreAPI.Candidate :=
  match ctx.incoming () with
  | some c => some c
  | none =>
    match mc.relayed () with
    | some p => ctx.readRequest p
    | none => none

theorem offerI_eq : offerI = ReplicatedLogServiceImplementation.offer := rfl

@[inline]
def heldCopyI (mc : CoreAPI.Query) (ctx : ReplicatedLogServiceAPI.Context) :
    Bool :=
  match offerI mc ctx with
  | some c => mc.holds c.key
  | none => false

theorem heldCopyI_eq : heldCopyI = ReplicatedLogServiceImplementation.heldCopy := rfl

@[inline]
def selfFetchI {M : Type}
    (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M))
    (mc : CoreAPI.Query) (evt : Event) : Bool :=
  match ReplicatedLogServiceImplementation.clientMessage codec evt with
  | some (.first (.fetch asker _)) => asker == mc.self ()
  | _ => false

theorem selfFetchI_eq :
    @selfFetchI = @ReplicatedLogServiceImplementation.selfFetch := rfl

@[inline]
def underCapI (mc : CoreAPI.Query) (om : Option SummaryCodec.Merged)
    (base fslot : SeqNum) (copy : Bool) : Bool :=
  !ReplicatedLogServiceImplementation.atLeastIn
      (ReplicatedLogServiceImplementation.undecidedAt mc om) base
      (mc.ppspeculate ()) (fslot - base) || copy

theorem underCapI_eq :
    underCapI = ReplicatedLogServiceImplementation.underCap := by
  funext mc om base fslot copy
  simp only [underCapI, ReplicatedLogServiceImplementation.underCap,
    ReplicatedLogServiceImplementation.depthBlocked_eq_impl,
    ReplicatedLogServiceImplementation.depthBlockedImpl]

open ReplicatedLogServiceImplementation in
@[inline]
def contextHelperWithSI {M : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M)) (evt : Event) (qy : Query3)
    (ctx : ReplicatedLogServiceAPI.Context)
    (decision : ExecutionLedger.Decision) (unseal_ : LogAPI.UnsealQ)
    (checkPayload : EpochMultiviewAPI.CheckPayloadAtQ)
    (checkEpoch : EpochMultiviewAPI.CheckEpochQ)
    (checkWithin : LogAPI.CheckEpochQ) (mergeWithin : LogAPI.MergeQ) :
    Context3 :=
  let log := qy.first.first
  let mc := qy.first.second
  let ep := qy.second
  let merge := ep.merge

  let epoch0 := mc.epoch ()
  let ecert0 := mc.ecert ()
  let adopting := ReplicatedLogServiceImplementation.adopting codec evt mc ep
      checkPayload checkEpoch
  let epoch := if adopting.isSome then adopting.get!.1 else epoch0
  let ecert := if adopting.isSome then adopting.get!.2 else ecert0
  let top := if epoch > mc.top () then epoch else mc.top ()

  let suspected := mc.suspected ()
  let wake :=
      if !(match evt with | .timeout _ => true | _ => false) &&
      adopting.isNone &&
      suspected > epoch0 && !ep.voted epoch0 then some epoch0 else none
  let voting :=
      if wake.isSome &&
      !epochMessage codec evt then wake else ep.nowVote checkPayload
  let mv := ep.maxVoted top
  let stop := ReplicatedLogServiceImplementation.stopWith mv voting
  let summary := ReplicatedLogServiceImplementation.summary log mc

  let run := match evt with | .message .. => true | _ => false
  let expected := ReplicatedLogServiceImplementation.expected wf mc run decision

  let leads :=
    !(match evt with | .timeout _ => true | _ => false) && mc.leads epoch &&
    !stop epoch
  let om := if leads || adopting.isSome then merge epoch ecert else none
  let kraise := om.isSome && decide (om.get!.low > mc.low ())
  let klead := if kraise then om.get!.low else mc.low ()
  let kcert := if kraise then om.get!.lowcert else mc.stableCert ()
  let limit := klead + mc.window ()
  let base := mc.progress ()
  let start := if om.isSome then max_ base om.get!.low else base
  let woken := wokenOrMerged mc om
  let repro := if leads && om.isSome then reproposalsLRuns log om.get! (mc.runs ())
      start limit (ReplicatedLogServiceImplementation.woken mc) epoch
      (fun () => payCert ecert klead kcert)
    else []
  let fill :=
      if om.isSome && om.get!.hi > mc.hi () then om.get!.hi else mc.hi ()
  let dropped := (slotOf codec evt).isSome &&
    (LogImplementation.proposalAt repro (slotOf codec evt).get!).isSome
  let (freshp, reqat, extra) :=
    if leads && adopting.isNone && !kraise && !dropped then
      let fslot := freshFromRuns woken (mc.runs ()) start (budgetWithin mc om)
      freshAndReqat (decide (fslot < limit) &&
          underCapI mc om base fslot (heldCopyI mc ctx || selfFetchI codec mc evt)) (fun () =>
          let hb := mc.heldBatch expected
          let held0 := hb.head?
          (if held0.isSome then held0 else mc.admitting expected wf (offerI mc ctx),
            capRest (mc.maxBatch ()) (hb.drop 1)))
        fslot fill epoch (fun () => payCert ecert klead kcert)
    else ([], none, [])
  let props := repro ++ freshp
  let marks :=
      ReplicatedLogServiceImplementation.marks props (slotOf codec evt) reqat ++
        extraMarks (slotOf codec evt) reqat extra
  let leading := mc.leads epoch && !stop epoch
  let omb := if om.isSome || !leading then om else merge epoch ecert
  let lag := match evt with
    | .timeout _ => decide (mc.wm () > mc.low ())
    | _ => false
  let behind := decide (mc.hi () > base) || lag ||
      (leading && omb.isSome && decide (omb.get!.hi ≥ limit))
  let ent := log.nowEntered unseal_ checkWithin mergeWithin
  let sc := stableCertOf codec evt mc om adopting.isSome ent
  let stable := sc.1
  let certified := sc.2

  { first := { first := {
                          proposals :=
                           ReplicatedLogServiceImplementation.proposals props,
                          epoch := epoch,
                          unseal_ := unseal_,
                          checkEpoch := checkWithin,
                          merge := mergeWithin,
                          stop := stop,
                          low := mc.low (),
                          high := mc.wm () + mc.window () },
                          second := { incoming := ctx.incoming,
                                      readRequest := ctx.readRequest,
                                      expected := expected,
                                      wellformed := wf,
                                      executed :=
                                        ReplicatedLogServiceImplementation.executed wf
                                        mc run decision,
                                      decided := ReplicatedLogServiceImplementation.decided
                                        decision,
                                      proposed := marks,
                                      newCertificate := adopting,
                                      checkEpoch := checkEpoch,
                                      entered := if ent.isSome then
                                          some (ent.get!.1, ent.get!.2.1) else none,
                                      voting := voting,
                                      base := base,
                                      behind := behind,
                                      decisionOf :=
                                        ReplicatedLogServiceImplementation.decisionOf log
                                        top,
                                      fetched := fetchedCert codec evt log,
                                      record := decision,
                                      run := run,
                                      snapshot := ctx.snapshot,
                                      stable := stable,
                                      certified := certified } },
               second :=
                 { wake := const wake, summary := summary, checkPayload := checkPayload } }

theorem contextHelperWithSI_eq :
    @contextHelperWithSI = @ReplicatedLogServiceImplementation.contextHelperWithS := by
  funext M wf codec evt qy ctx decision unseal_ checkPayload checkEpoch
    checkWithin mergeWithin
  delta contextHelperWithSI ReplicatedLogServiceImplementation.contextHelperWithS
  rw [heldCopyI_eq, selfFetchI_eq, offerI_eq, underCapI_eq]
  rfl

@[inline]
def contextHelperWithI {M : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M)) (evt : Event) (qy : Query3)
    (ctx : ReplicatedLogServiceAPI.Context)
    (decision : ExecutionLedger.Decision) : Context3 :=
  let log := qy.first.first
  let mc := qy.first.second
  let ep := qy.second
  let unseal_ :=
      ReplicatedLogServiceImplementation.unseal_ ctx.checkRequest
  let checkPayload := ReplicatedLogServiceImplementation.checkSummary log mc
  let checkEpoch := ep.checkEpoch checkPayload
  let merge := ep.merge
  let checkWithin := ReplicatedLogServiceImplementation.checkWithin checkEpoch
      mc.checkCheckpoint
  let mergeWithin :=
      ReplicatedLogServiceImplementation.mergeWithin merge (mc.window ())
  contextHelperWithSI wf codec evt qy ctx decision unseal_ checkPayload
    checkEpoch checkWithin mergeWithin

@[csimp] theorem contextHelperWith_eq_I :
    @ReplicatedLogServiceImplementation.contextHelperWith = @contextHelperWithI := by
  funext M wf codec evt qy ctx decision
  simp only [ReplicatedLogServiceImplementation.contextHelperWith, contextHelperWithI,
    contextHelperWithSI_eq]

@[inline]
def stepEpochI {M : Type}
    (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M)) (evt : Event)
    (qy : Query3) (_ : Unit) : Nat :=
  let log := qy.first.first
  let mc := qy.first.second
  let ep := qy.second
  let checkPayload := ReplicatedLogServiceImplementation.checkSummary log mc
  let checkEpoch := ep.checkEpoch checkPayload
  let adopting := ReplicatedLogServiceImplementation.adopting codec evt mc ep
      checkPayload checkEpoch
  if adopting.isSome then adopting.get!.1 else mc.epoch ()

@[csimp] theorem stepEpoch_eq_I :
    @ReplicatedLogServiceImplementation.stepEpoch = @stepEpochI := rfl

@[inline]
def installNowDI {M : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M)) (evt : Event) (qy : Query3)
    (d : ExecutionLedger.Decision) (chk : ReplicatedLogServiceAPI.CheckQ) :
    Option (SeqNum × List ExecutionLedger.Counter × Runtime.Message) :=
  match evt with
  | .message .. =>
    let log := qy.first.first
    let mc := qy.first.second
    let ep := qy.second
    let checkPayload := ReplicatedLogServiceImplementation.checkSummary log mc
    let checkEpoch := ep.checkEpoch checkPayload
    let a := ReplicatedLogServiceImplementation.adopting codec evt mc ep checkPayload
      checkEpoch
    let om := if a.isSome then ep.merge a.get!.1 a.get!.2 else none
    match ReplicatedLogServiceImplementation.stableOfP evt (mc.nowStable ()) (mc.low ())
        mc.checkCheckpoint om a.isSome
        (log.nowEntered (ReplicatedLogServiceImplementation.unseal_ chk)
          (ReplicatedLogServiceImplementation.checkWithin checkEpoch mc.checkCheckpoint)
          (ReplicatedLogServiceImplementation.mergeWithin ep.merge (mc.window ()))) with
    | some (num, _, state) =>
      if num > mc.progressAfter wf d then
        let cs := CheckpointCodec.decodeState state
        some (num, cs.cnts, cs.snapshot)
      else none
    | none => none
  | _ => none

@[csimp] theorem installNowD_eq_I :
    @ReplicatedLogServiceImplementation.installNowD = @installNowDI := rfl

@[csimp] theorem contextHelperWithS_eq_I :
    @ReplicatedLogServiceImplementation.contextHelperWithS = @contextHelperWithSI :=
  contextHelperWithSI_eq.symm

@[inline]
def installNowDSI {M : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M)) (evt : Event) (qy : Query3)
    (d : ExecutionLedger.Decision)
    (sP : EpochMultiviewAPI.CheckPayloadAtQ) (sE : EpochMultiviewAPI.CheckEpochQ)
    (sU : LogAPI.UnsealQ) (sW : LogAPI.CheckEpochQ) (sM : LogAPI.MergeQ) :
    Option (SeqNum × List ExecutionLedger.Counter × Runtime.Message) :=
  match evt with
  | .message .. =>
    let log := qy.first.first
    let mc := qy.first.second
    let ep := qy.second
    let a := ReplicatedLogServiceImplementation.adopting codec evt mc ep sP sE
    let om := if a.isSome then ep.merge a.get!.1 a.get!.2 else none
    match ReplicatedLogServiceImplementation.stableOfP evt (mc.nowStable ()) (mc.low ())
        mc.checkCheckpoint om a.isSome (log.nowEntered sU sW sM) with
    | some (num, _, state) =>
      if num > mc.progressAfter wf d then
        let cs := CheckpointCodec.decodeState state
        some (num, cs.cnts, cs.snapshot)
      else none
    | none => none
  | _ => none

@[csimp] theorem installNowDS_eq_I :
    @ReplicatedLogServiceImplementation.installNowDS = @installNowDSI := rfl

@[inline]
def stepEpochS {M : Type}
    (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M)) (evt : Event)
    (qy : Query3) (sP : EpochMultiviewAPI.CheckPayloadAtQ)
    (sE : EpochMultiviewAPI.CheckEpochQ) (_ : Unit) : Nat :=
  let mc := qy.first.second
  let a := ReplicatedLogServiceImplementation.adopting codec evt mc qy.second sP sE
  if a.isSome then a.get!.1 else mc.epoch ()

def coreEventImpl {M : Type}
    (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M)) (evt : Event) :
    Event :=
  match evt with
  | .message msg _ =>
    match codec.dec msg with
    | some (.first (.second _)) => evt
    | _ => .interrupt
  | .interrupt => .interrupt
  | .timeout t => .timeout t

@[csimp] theorem coreEvent_eq_impl :
    @ReplicatedLogServiceImplementation.coreEvent = @coreEventImpl := by
  funext M codec evt
  cases evt with
  | message msg sigs =>
    simp only [ReplicatedLogServiceImplementation.coreEvent, coreEventImpl,
      ProgramBuilderSum2.eventFor, SumCodec2.codec1, SumCodec2.decode1]
    cases h : codec.dec msg with
    | none => simp
    | some u =>
      cases u with
      | first v => cases v <;> simp [h, ProgramBuilderSum2.tagOf]
      | second v => simp [ProgramBuilderSum2.tagOf]
  | interrupt => rfl
  | timeout t => rfl

end RSMMainI

namespace RSMRootFused

abbrev FELeaf (NF E L : Type) :=
  ProgramBuilder.Leaf FrontendAPI.Parameters NF E FrontendAPI.Message
    FrontendAPI.Context L FrontendAPI.Query

abbrev LSLeaf (NL E M L : Type) :=
  ProgramBuilder.Leaf ReplicatedLogServiceAPI.ParametersJ NL E
    (ReplicatedLogServiceAPI.Message3 M) ReplicatedLogServiceAPI.ContextJ L
    ReplicatedLogServiceAPI.QueryJ

abbrev XCLeaf (NX E L Machine Result : Type) :=
  ProgramBuilder.Leaf (ExecutorAPI.Parameters Machine) NX E
    ExecutorAPI.Message
    ExecutorAPI.Context L (ExecutorAPI.Query Result)

abbrev RootLeaf (NF NL NX E M L Machine Operation Result : Type) :=
  ProgramBuilder.Leaf (RSMImplementation.ImplParameters Machine)
    (NF × ZeroExtensionProgram.Node (NL × NX)) E (RSMImplementation.Message2 M)
    (ReplicationServiceAPI.Context Operation) L
    (ReplicationServiceAPI.Query Operation Result)

abbrev Query2F (Result : Type) :=
  JoinToExample.X2 FrontendAPI.Query (ReplicaImplementation.Query2 Result)

abbrev Context2F :=
  JoinToExample.X2 FrontendAPI.Context ReplicaImplementation.Context2

@[inline]
def contextS {M Operation Result : Type} (opcodec : Codec.Bytes Operation)
    (codec : Codec.Bytes (RSMImplementation.Message2 M)) (evt : Event)
    (qy : Query2F Result) (ctx : ReplicationServiceAPI.Context Operation) :
    Context2F :=
  let fe := qy.first
  let ls := qy.second.first
  let xc := qy.second.second
  let run := RSMImplementation.logMessage codec evt
  { first :=
      { interrupt := RSMImplementation.issue opcodec evt ctx,
        results := fun _ =>
          ReplicaImplementation.results ls xc run fe.checkRequest,
        epoch := ls.epoch },
    second :=
      { first :=
          { incoming := fe.ingress, readRequest := fe.readRequest,
            checkRequest := fe.checkRequest,
            snapshot := ReplicaImplementation.snapshot ls fe.checkRequest xc
              run },
        second :=
          { cmds := ReplicaImplementation.cmds ls fe.checkRequest run,
            install := ReplicaImplementation.install ls fe.checkRequest run } } }

def orig {NF NL E M L NX Machine Operation Result : Type}
    (fep : FELeaf NF E L) (lmce : LSLeaf NL E M L)
    (xcp : XCLeaf NX E L Machine Result) (wf : Runtime.Message → Bool)
    (init0 : Machine) (opcodec : Codec.Bytes Operation)
    (rcodec : Codec.Bytes Result) :
    RootLeaf NF NL NX E M L Machine Operation Result :=
  let lse := ReplicatedLogServiceImplementation.edgeJ wf
  let lsp := ProgramBuilder.fold1 (ProgramBuilder.Tree1.mk lmce lse)
  let lsx :=
    ProgramBuilderSum2Example.fold2 (ProgramBuilderSum2Example.Tree2.mk lsp xcp)
  let rpe := ReplicaImplementation.edge
    (LM := ReplicatedLogServiceAPI.Message3 M) (Result := Result) init0
  let rpp := ProgramBuilder.fold1 (ProgramBuilder.Tree1.mk lsx rpe)
  let lsz := ZeroExtensionProgram.leaf (Pub := Unit) rpp
  let fx :=
    ProgramBuilderSum2Example.fold2 (ProgramBuilderSum2Example.Tree2.mk fep lsz)
  let re := RSMImplementation.edge init0 opcodec rcodec
  ProgramBuilder.fold1 (ProgramBuilder.Tree1.mk fx re)

@[inline]
def zwrap {NF NS E C L Q : Type}
    (stepS : Finset PublicKey → NF × NS → Runtime.Input E C L →
      ((NF × NS) × E) × Q)
    (stepZ : NF → Runtime.Input E C L → (NF × E) × Q)
    (node : NF × ZeroExtensionProgram.Node NS) (input : Runtime.Input E C L) :
    ((NF × ZeroExtensionProgram.Node NS) × E) × Q :=
  match node.2 with
  | some (d, n) =>
    let r := stepS d.keys (node.1, n) input
    (((r.1.1.1, some (d, r.1.1.2)), r.1.2), r.2)
  | none =>
    let r := stepZ node.1 input
    (((r.1.1, none), r.1.2), r.2)

theorem zwrap_congr {NF NS E C L Q : Type}
    (stepS stepS' : Finset PublicKey → NF × NS → Runtime.Input E C L →
      ((NF × NS) × E) × Q)
    (stepZ stepZ' : NF → Runtime.Input E C L → (NF × E) × Q)
    (node : NF × ZeroExtensionProgram.Node NS) (input : Runtime.Input E C L)
    (hS : ∀ F n, stepS F n input = stepS' F n input)
    (hZ : ∀ n, stepZ n input = stepZ' n input) :
    zwrap stepS stepZ node input = zwrap stepS' stepZ' node input := by
  obtain ⟨nf, ns⟩ := node
  cases ns with
  | none => simp only [zwrap, hZ]
  | some p => obtain ⟨d, n⟩ := p; simp only [zwrap, hS]

@[inline]
def zeroStep {NF E M L Operation Result : Type}
    (fep : FELeaf NF E L) (opcodec : Codec.Bytes Operation)
    (rcodec : Codec.Bytes Result)
    (codec : Codec.Bytes (RSMImplementation.Message2 M)) (nf : NF)
    (input : Runtime.Input E (ReplicationServiceAPI.Context Operation) L) :
    (NF × E) × ReplicationServiceAPI.Query Operation Result :=
  let evt := input.evt
  let sysq : ProgramQuery.Cryptography L :=
    { sign := input.sys.sign, verify := input.sys.verify, hash := input.sys.hash }
  let cF := SumCodec2Example.codec1 codec
  let eF := ProgramBuilderSum2Example.eventFor codec.dec 1 evt
  let qF := fep.iface cF nf { sys := sysq, evt := evt }
  let ctxF := (RSMImplementation.contextZero opcodec evt input.ctx).first
  let rF := fep.handle cF nf
    { sys := input.sys, env := input.env, ctx := ctxF, evt := eF }
  (rF, RSMImplementation.interface rcodec codec evt ⟨qF, none⟩)

def origStepQ {NF NL E M L NX Machine Operation Result : Type}
    (fep : FELeaf NF E L) (lmce : LSLeaf NL E M L)
    (xcp : XCLeaf NX E L Machine Result)
    (wf : Runtime.Message → Bool) (opcodec : Codec.Bytes Operation)
    (rcodec : Codec.Bytes Result) (F : Finset PublicKey)
    (codec : Codec.Bytes (RSMImplementation.Message2 M)) (node : NF × (NL × NX))
    (input : Runtime.Input E (ReplicationServiceAPI.Context Operation) L) :
    ((NF × (NL × NX)) × E) × ReplicationServiceAPI.Query Operation Result :=
  let evt := input.evt
  let sysq : ProgramQuery.Cryptography L :=
    { sign := input.sys.sign, verify := input.sys.verify, hash := input.sys.hash }
  let sysS := ZeroExtensionProgram.filterSys F input.sys
  let sysqS : ProgramQuery.Cryptography _ :=
    { sign := sysS.sign, verify := sysS.verify, hash := sysS.hash }
  let cF := SumCodec2Example.codec1 codec
  let cR := SumCodec2Example.codec2 codec
  let c1 := SumCodec2Example.codec1 cR
  let c2 := SumCodec2Example.codec2 cR
  let eF := ProgramBuilderSum2Example.eventFor codec.dec 1 evt
  let eR := ProgramBuilderSum2Example.eventFor codec.dec 2 evt
  let e1 := ProgramBuilderSum2Example.eventFor cR.dec 1 eR
  let e2 := ProgramBuilderSum2Example.eventFor cR.dec 2 eR
  let qF := fep.iface cF node.1 { sys := sysq, evt := evt }
  let qL := lmce.iface c1 node.2.1 { sys := sysqS, evt := evt }
  let qX := xcp.iface c2 node.2.2 { sys := sysqS, evt := evt }
  let q2 : RSMRootFused.Query2F Result :=
    { first := qF,
      second := { first := ReplicatedLogServiceImplementation.interfaceJ wf c1
                    evt qL,
                  second := qX } }
  let ctxR := RSMRootFused.contextS opcodec codec evt q2 input.ctx
  let rF := fep.handle cF node.1
    { sys := input.sys, env := input.env, ctx := ctxR.first, evt := eF }
  let qL1 := lmce.iface c1 node.2.1 { sys := sysqS, evt := e1 }
  let ctxL := ReplicatedLogServiceImplementation.contextJ wf c1
    e1 qL1 ctxR.second.first
  let r1 := lmce.handle c1 node.2.1
    { sys := sysS, env := rF.2, ctx := ctxL, evt := e1 }
  let r2 := xcp.handle c2 node.2.2
    { sys := sysS, env := r1.2, ctx := ctxR.second.second, evt := e2 }
  (((rF.1, (r1.1, r2.1)), r2.2), RSMImplementation.interface rcodec codec evt ⟨q2.first, some (ReplicaImplementation.interface
    (SumCodec2Example.codec2 codec) evt q2.second)⟩)

def origStepQR {NF NL E M L NX Machine Operation Result : Type}
    (fep : FELeaf NF E L) (lmce : LSLeaf NL E M L)
    (xcp : XCLeaf NX E L Machine Result)
    (wf : Runtime.Message → Bool) (opcodec : Codec.Bytes Operation)
    (rcodec : Codec.Bytes Result) (F : Finset PublicKey)
    (codec : Codec.Bytes (RSMImplementation.Message2 M)) (node : NF × (NL × NX))
    (input : Runtime.Input E (ReplicationServiceAPI.Context Operation) L) :
    ((NF × (NL × NX)) × E) × ReplicationServiceAPI.Query Operation Result :=
  let evt := input.evt
  let sysq : ProgramQuery.Cryptography L :=
    { sign := input.sys.sign, verify := input.sys.verify, hash := input.sys.hash }
  let sysS := ZeroExtensionProgram.filterSys F input.sys
  let sysqS : ProgramQuery.Cryptography _ :=
    { sign := sysS.sign, verify := sysS.verify, hash := sysS.hash }
  let cF := SumCodec2Example.codec1 codec
  let cR := SumCodec2Example.codec2 codec
  let c1 := SumCodec2Example.codec1 cR
  let c2 := SumCodec2Example.codec2 cR
  let eF := ProgramBuilderSum2Example.eventFor codec.dec 1 evt
  let eR := ProgramBuilderSum2Example.eventFor codec.dec 2 evt
  let e1 := ProgramBuilderSum2Example.eventFor cR.dec 1 eR
  let e2 := ProgramBuilderSum2Example.eventFor cR.dec 2 eR
  let qF := fep.iface cF node.1 { sys := sysq, evt := evt }
  let qR := ReplicaImplementation.interface cR evt
    { first := ReplicatedLogServiceImplementation.interfaceJ wf c1 evt
        (lmce.iface c1 node.2.1 { sys := sysqS, evt := evt }),
      second := xcp.iface c2 node.2.2 { sys := sysqS, evt := evt } }
  let ctxR := RSMImplementation.contextHelperS opcodec codec evt
    { first := qF, second := qR } input.ctx
  let rF := fep.handle cF node.1
    { sys := input.sys, env := input.env, ctx := ctxR.first, evt := eF }
  let ctxP := ReplicaImplementation.contextHelper cR eR
    { first := ReplicatedLogServiceImplementation.interfaceJ wf c1 eR
        (lmce.iface c1 node.2.1 { sys := sysqS, evt := eR }),
      second := xcp.iface c2 node.2.2 { sys := sysqS, evt := eR } }
    ctxR.second
  let qL1 := lmce.iface c1 node.2.1 { sys := sysqS, evt := e1 }
  let ctxL := ReplicatedLogServiceImplementation.contextJ wf c1
    e1 qL1 ctxP.first
  let r1 := lmce.handle c1 node.2.1
    { sys := sysS, env := rF.2, ctx := ctxL, evt := e1 }
  let r2 := xcp.handle c2 node.2.2
    { sys := sysS, env := r1.2, ctx := ctxP.second, evt := e2 }
  (((rF.1, (r1.1, r2.1)), r2.2),
    RSMImplementation.interface rcodec codec evt ⟨qF, some qR⟩)

theorem replica_ctx {NL NX E M L Machine Result : Type}
    (lmce : LSLeaf NL E M L) (xcp : XCLeaf NX E L Machine Result)
    (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (RSMImplementation.Message2 M)) (evt : Event)
    (n : NL × NX) (s : ProgramQuery.Cryptography L) (c : ReplicaAPI.Context)
    (hX : ∀ cd nx (i i' : ProgramQuery.Input L), xcp.iface cd nx i =
      xcp.iface cd nx i') :
    let cR := SumCodec2Example.codec2 codec
    let c1 := SumCodec2Example.codec1 cR
    let c2 := SumCodec2Example.codec2 cR
    let eR := ProgramBuilderSum2Example.eventFor codec.dec 2 evt
    let run := RSMImplementation.logMessage codec evt
    let ls := ReplicatedLogServiceImplementation.interfaceJ wf c1 evt
      (lmce.iface c1 n.1 { sys := s, evt := evt })
    let xc := xcp.iface c2 n.2 { sys := s, evt := evt }
    ReplicaImplementation.contextHelper cR eR
        { first := ReplicatedLogServiceImplementation.interfaceJ wf c1 eR
            (lmce.iface c1 n.1 { sys := s, evt := eR }),
          second := xcp.iface c2 n.2 { sys := s, evt := eR } } c =
      { first :=
          { incoming := c.incoming, readRequest := c.readRequest,
            checkRequest := c.checkRequest,
            snapshot := ReplicaImplementation.snapshot ls c.checkRequest xc
              run },
        second :=
          { cmds := ReplicaImplementation.cmds ls c.checkRequest run,
            install := ReplicaImplementation.install ls c.checkRequest run } } := by
  dsimp only
  simp only [ReplicaImplementation.contextHelper]
  by_cases hr : RSMImplementation.logMessage codec evt = true
  · rw [RSMImplementation.eventFor_run codec evt hr, RSMImplementation.logMessage_codec2]
  · have hf : RSMImplementation.logMessage codec evt = false := by
      simpa using hr
    rw [RSMImplementation.logMessage_eventFor, hf, hX _ n.2
      ⟨s, ProgramBuilderSum2Example.eventFor codec.dec 2 evt⟩ ⟨s, evt⟩]
    rfl

theorem origStepQR_eq {NF NL E M L NX Machine Operation Result : Type}
    (fep : FELeaf NF E L) (lmce : LSLeaf NL E M L)
    (xcp : XCLeaf NX E L Machine Result)
    (wf : Runtime.Message → Bool) (opcodec : Codec.Bytes Operation)
    (rcodec : Codec.Bytes Result) (F : Finset PublicKey)
    (codec : Codec.Bytes (RSMImplementation.Message2 M)) (node : NF × (NL × NX))
    (input : Runtime.Input E (ReplicationServiceAPI.Context Operation) L)
    (hX : ∀ cd nx (i i' : ProgramQuery.Input L), xcp.iface cd nx i =
      xcp.iface cd nx i') :
    origStepQR fep lmce xcp wf opcodec rcodec F codec node input =
      origStepQ fep lmce xcp wf opcodec rcodec F codec node input := by
  simp only [origStepQR, origStepQ, replica_ctx lmce xcp wf codec input.evt
    node.2 _ _ hX]
  simp only [RSMImplementation.contextHelperS, RSMRootFused.contextS,
    ReplicaImplementation.interface, RSMImplementation.logMessage_codec2]

theorem origStepQ_eq {NF NL E M L NX Machine Operation Result : Type}
    (fep : FELeaf NF E L) (lmce : LSLeaf NL E M L)
    (xcp : XCLeaf NX E L Machine Result)
    (wf : Runtime.Message → Bool) (init0 : Machine)
    (opcodec : Codec.Bytes Operation) (rcodec : Codec.Bytes Result)
    (codec : Codec.Bytes (RSMImplementation.Message2 M))
    (node : NF × ZeroExtensionProgram.Node (NL × NX))
    (input : Runtime.Input E (ReplicationServiceAPI.Context Operation) L)
    (hX : ∀ cd nx (i i' : ProgramQuery.Input L), xcp.iface cd nx i =
      xcp.iface cd nx i') :
    zwrap (fun F => origStepQ fep lmce xcp wf opcodec rcodec F codec)
        (zeroStep fep opcodec rcodec codec) node input =
      ((orig fep lmce xcp wf init0 opcodec rcodec).handle codec node input,
       (orig fep lmce xcp wf init0 opcodec rcodec).iface codec node
         { sys := { sign := input.sys.sign, verify := input.sys.verify, hash := input.sys.hash }, evt :=
             input.evt }) := by
  obtain ⟨nf, ns⟩ := node
  cases ns with
  | none => rfl
  | some p =>
    obtain ⟨d, n⟩ := p
    have e : zwrap (fun F => origStepQR fep lmce xcp wf opcodec rcodec F codec)
        (zeroStep fep opcodec rcodec codec) (nf, some (d, n)) input =
      ((orig fep lmce xcp wf init0 opcodec rcodec).handle codec
          (nf, some (d, n)) input,
       (orig fep lmce xcp wf init0 opcodec rcodec).iface codec
          (nf, some (d, n))
         { sys := { sign := input.sys.sign, verify := input.sys.verify, hash := input.sys.hash }, evt :=
             input.evt }) := rfl
    rw [← e]
    simp only [zwrap, origStepQR_eq fep lmce xcp wf opcodec rcodec _ codec _
      input hX]

@[inline]
def lsQuery {M : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M))
    (evt : Event)
    (qy : ReplicatedLogServiceImplementation.Query3)
    (d : ExecutionLedger.Decision) : ReplicatedLogServiceAPI.Query :=
  let del := ReplicatedLogServiceImplementation.delivered wf
    qy.first.second
    (match evt with | .message .. => true | _ => false) d ()
  { delivered := fun _ => del,
    install := ReplicatedLogServiceImplementation.installNowD wf codec evt qy d,
    epoch := ReplicatedLogServiceImplementation.stepEpoch codec evt qy }

@[inline]
def lsQueryS {M : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M))
    (evt : Event)
    (qy : ReplicatedLogServiceImplementation.Query3)
    (d : ExecutionLedger.Decision)
    (sP : EpochMultiviewAPI.CheckPayloadAtQ) (sE : EpochMultiviewAPI.CheckEpochQ)
    (sW : LogAPI.CheckEpochQ) (sM : LogAPI.MergeQ) : ReplicatedLogServiceAPI.Query :=
  let del := ReplicatedLogServiceImplementation.delivered wf
    qy.first.second
    (match evt with | .message .. => true | _ => false) d ()
  { delivered := fun _ => del,
    install := fun chk => ReplicatedLogServiceImplementation.installNowDS wf codec evt qy d
      sP sE (ReplicatedLogServiceImplementation.unseal_ chk) sW sM,
    epoch := RSMMainI.stepEpochS codec evt qy sP sE }

theorem lsQueryS_eq {M : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M))
    (evt : Event) (qy : ReplicatedLogServiceImplementation.Query3)
    (d : ExecutionLedger.Decision) :
    lsQueryS wf codec evt qy d
        (ReplicatedLogServiceImplementation.checkSummary qy.first.first qy.first.second)
        (qy.second.checkEpoch (ReplicatedLogServiceImplementation.checkSummary
          qy.first.first qy.first.second))
        (ReplicatedLogServiceImplementation.checkWithin
          (qy.second.checkEpoch (ReplicatedLogServiceImplementation.checkSummary
            qy.first.first qy.first.second)) qy.first.second.checkCheckpoint)
        (ReplicatedLogServiceImplementation.mergeWithin qy.second.merge
          (qy.first.second.window ())) =
      lsQuery wf codec evt qy d := rfl

theorem lsQuery_ctx {M Operation Result : Type}
    (wf : Runtime.Message → Bool) (opcodec : Codec.Bytes Operation)
    (codec : Codec.Bytes (RSMImplementation.Message2 M)) (evt : Event)
    (c : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M))
    (qF : FrontendAPI.Query) (qL : ReplicatedLogServiceAPI.QueryJ)
    (qX : ExecutorAPI.Query Result)
    (ctx : ReplicationServiceAPI.Context Operation) :
    RSMRootFused.contextS opcodec codec evt
        { first := qF,
          second := { first := lsQuery wf c evt
                        (ReplicatedLogServiceImplementation.viewQuery c evt qL)
                        (ReplicatedLogServiceImplementation.stepDecision c evt
                          (ReplicatedLogServiceImplementation.viewQuery c evt qL)
                          qF.checkRequest),
                      second := qX } } ctx =
      RSMRootFused.contextS opcodec codec evt
        { first := qF,
          second := { first := ReplicatedLogServiceImplementation.interfaceJ wf
                        c evt qL,
                      second := qX } } ctx :=
  rfl

@[inline]
def splitJ {M : Type} (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M))
    (evt : Event) (qy : ReplicatedLogServiceAPI.QueryJ)
    (c : ReplicatedLogServiceImplementation.Context3) :
    ReplicatedLogServiceAPI.ContextJ :=
  { first := { first := c.first.first,
               second := ReplicatedLogServiceImplementation.ctxFn
                 (ReplicatedLogServiceImplementation.coreCodecJ codec)
                 (ReplicatedLogServiceImplementation.coreEvent codec evt)
                 qy.first.second c.first.second },
    second := c.second }

theorem contextJ_eq {M : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M)) (evt : Event)
    (qy : ReplicatedLogServiceAPI.QueryJ) (ctx : ReplicatedLogServiceAPI.Context) :
    ReplicatedLogServiceImplementation.contextJ wf codec evt qy ctx =
      splitJ codec evt qy (ReplicatedLogServiceImplementation.contextHelperWith wf
        codec evt (ReplicatedLogServiceImplementation.viewQuery codec evt qy) ctx
        (ReplicatedLogServiceImplementation.stepDecision codec evt
          (ReplicatedLogServiceImplementation.viewQuery codec evt qy)
          ctx.checkRequest)) := by
  simp only [ReplicatedLogServiceImplementation.contextJ,
    ReplicatedLogServiceImplementation.context,
    ReplicatedLogServiceImplementation.contextHelper_eq_with]
  rfl

theorem ctx_check {M Operation Result : Type}
    (opcodec : Codec.Bytes Operation)
    (codec : Codec.Bytes (RSMImplementation.Message2 M)) (evt : Event)
    (q2 : RSMRootFused.Query2F Result)
    (ctx : ReplicationServiceAPI.Context Operation) :
    (RSMRootFused.contextS opcodec codec evt q2
      ctx).second.first.checkRequest = q2.first.checkRequest :=
  rfl

def sameEvent {M : Type} (codec : Codec.Bytes (RSMImplementation.Message2 M))
    (evt : Event) : Bool :=
  match evt with
  | .message .. => RSMImplementation.logMessage codec evt
  | _ => true

theorem sameEvent_spec {M : Type}
    (codec : Codec.Bytes (RSMImplementation.Message2 M))
    (evt : Event) (h : sameEvent codec evt = true) :
    ProgramBuilderSum2Example.eventFor (SumCodec2Example.codec2 codec).dec 1
      (ProgramBuilderSum2Example.eventFor codec.dec 2 evt) = evt := by
  cases evt with
  | timeout t => rfl
  | interrupt => rfl
  | message msg sigs =>
    simp only [sameEvent, RSMImplementation.logMessage] at h
    cases hd : codec.dec msg with
    | none => simp [hd] at h
    | some u =>
      cases u with
      | first v => simp [hd] at h
      | second c =>
        cases c with
        | first v =>
          simp [ProgramBuilderSum2Example.eventFor, hd,
            ProgramBuilderSum2Example.tagOf, SumCodec2Example.codec2,
            SumCodec2.codec2, SumCodec2.decode2]
        | second w => simp [hd] at h

def childQuery {NL E M L : Type} (lmce : LSLeaf NL E M L)
    (codec : Codec.Bytes (RSMImplementation.Message2 M)) (n : NL)
    (sysq : ProgramQuery.Cryptography L) (evt : Event)
    (chk : ReplicatedLogServiceAPI.CheckQ)
    (qL : ReplicatedLogServiceAPI.QueryJ)
    (qV : ReplicatedLogServiceImplementation.Query3)
    (d : ExecutionLedger.Decision) :
    ReplicatedLogServiceAPI.QueryJ × ReplicatedLogServiceImplementation.Query3 ×
      ExecutionLedger.Decision :=
  if sameEvent codec evt then (qL, qV, d)
  else
    let cR := SumCodec2Example.codec2 codec
    let c1 := SumCodec2Example.codec1 cR
    let e1 := ProgramBuilderSum2Example.eventFor cR.dec 1
      (ProgramBuilderSum2Example.eventFor codec.dec 2 evt)
    let q := lmce.iface c1 n { sys := sysq, evt := e1 }
    let v := ReplicatedLogServiceImplementation.viewQuery c1 e1 q
    (q, v, ReplicatedLogServiceImplementation.stepDecision c1 e1 v chk)

theorem childQuery_eq {NL E M L : Type} (lmce : LSLeaf NL E M L)
    (codec : Codec.Bytes (RSMImplementation.Message2 M)) (n : NL)
    (sysq : ProgramQuery.Cryptography L) (evt : Event)
    (chk : ReplicatedLogServiceAPI.CheckQ) :
    let c1 := SumCodec2Example.codec1 (SumCodec2Example.codec2 codec)
    let e1 := ProgramBuilderSum2Example.eventFor
      (SumCodec2Example.codec2 codec).dec 1
      (ProgramBuilderSum2Example.eventFor codec.dec 2 evt)
    childQuery lmce codec n sysq evt chk
        (lmce.iface c1 n { sys := sysq, evt := evt })
        (ReplicatedLogServiceImplementation.viewQuery c1 evt
          (lmce.iface c1 n { sys := sysq, evt := evt }))
        (ReplicatedLogServiceImplementation.stepDecision c1 evt
          (ReplicatedLogServiceImplementation.viewQuery c1 evt
            (lmce.iface c1 n { sys := sysq, evt := evt })) chk) =
      (lmce.iface c1 n { sys := sysq, evt := e1 },
       ReplicatedLogServiceImplementation.viewQuery c1 e1
         (lmce.iface c1 n { sys := sysq, evt := e1 }),
       ReplicatedLogServiceImplementation.stepDecision c1 e1
         (ReplicatedLogServiceImplementation.viewQuery c1 e1
           (lmce.iface c1 n { sys := sysq, evt := e1 })) chk) := by
  intro c1 e1
  unfold childQuery
  by_cases h : sameEvent codec evt = true
  · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]
    simp only [e1, sameEvent_spec codec evt h]
  · rw [ite_eq_right_iff.mpr (fun hn => absurd hn h)]

def fusedStepQ {NF NL E M L NX Machine Operation Result : Type}
    (fep : FELeaf NF E L) (lmce : LSLeaf NL E M L)
    (xcp : XCLeaf NX E L Machine Result)
    (wf : Runtime.Message → Bool) (opcodec : Codec.Bytes Operation)
    (rcodec : Codec.Bytes Result) (F : Finset PublicKey)
    (codec : Codec.Bytes (RSMImplementation.Message2 M)) (node : NF × (NL × NX))
    (input : Runtime.Input E (ReplicationServiceAPI.Context Operation) L) :
    ((NF × (NL × NX)) × E) × ReplicationServiceAPI.Query Operation Result :=
  let evt := input.evt
  let sysq : ProgramQuery.Cryptography L :=
    { sign := input.sys.sign, verify := input.sys.verify, hash := input.sys.hash }
  let sysS := ZeroExtensionProgram.filterSys F input.sys
  let sysqS : ProgramQuery.Cryptography _ :=
    { sign := sysS.sign, verify := sysS.verify, hash := sysS.hash }
  let cF := SumCodec2Example.codec1 codec
  let cR := SumCodec2Example.codec2 codec
  let c1 := SumCodec2Example.codec1 cR
  let c2 := SumCodec2Example.codec2 cR
  let eF := ProgramBuilderSum2Example.eventFor codec.dec 1 evt
  let eR := ProgramBuilderSum2Example.eventFor codec.dec 2 evt
  let e1 := ProgramBuilderSum2Example.eventFor cR.dec 1 eR
  let e2 := ProgramBuilderSum2Example.eventFor cR.dec 2 eR
  let qF := fep.iface cF node.1 { sys := sysq, evt := evt }
  let qL := lmce.iface c1 node.2.1 { sys := sysqS, evt := evt }
  let qV := ReplicatedLogServiceImplementation.viewQuery c1 evt qL
  let qX := xcp.iface c2 node.2.2 { sys := sysqS, evt := evt }
  let chk := qF.checkRequest
  let d := ReplicatedLogServiceImplementation.stepDecision c1 evt qV chk
  let q2 : RSMRootFused.Query2F Result :=
    { first := qF, second := { first := lsQuery wf c1 evt qV d, second := qX } }
  let ctxR := RSMRootFused.contextS opcodec codec evt q2 input.ctx
  let rF := fep.handle cF node.1
    { sys := input.sys, env := input.env, ctx := ctxR.first, evt := eF }
  let p := childQuery lmce codec node.2.1 sysqS evt chk qL qV d
  let ctxL := splitJ c1 e1 p.1
    (ReplicatedLogServiceImplementation.contextHelperWith wf c1 e1
      p.2.1 ctxR.second.first p.2.2)
  let r1 := lmce.handle c1 node.2.1
    { sys := sysS, env := rF.2, ctx := ctxL, evt := e1 }
  let r2 := xcp.handle c2 node.2.2
    { sys := sysS, env := r1.2, ctx := ctxR.second.second, evt := e2 }
  (((rF.1, (r1.1, r2.1)), r2.2), RSMImplementation.interface rcodec codec evt ⟨q2.first, some (ReplicaImplementation.interface
    (SumCodec2Example.codec2 codec) evt q2.second)⟩)

theorem fusedStepQ_eq {NF NL E M L NX Machine Operation Result : Type}
    (fep : FELeaf NF E L) (lmce : LSLeaf NL E M L)
    (xcp : XCLeaf NX E L Machine Result)
    (wf : Runtime.Message → Bool)
    (opcodec : Codec.Bytes Operation)
    (rcodec : Codec.Bytes Result) (F : Finset PublicKey)
    (codec : Codec.Bytes (RSMImplementation.Message2 M)) (node : NF × (NL × NX))
    (input : Runtime.Input E (ReplicationServiceAPI.Context Operation) L) :
    fusedStepQ fep lmce xcp wf opcodec rcodec F codec node input =
      origStepQ fep lmce xcp wf opcodec rcodec F codec node input := by
  simp only [fusedStepQ, origStepQ, lsQuery_ctx, childQuery_eq, ctx_check,
    contextJ_eq]
  rfl

theorem orig_handle_eq {NF NL E M L NX Machine Operation Result : Type}
    (fep : FELeaf NF E L) (lmce : LSLeaf NL E M L)
    (xcp : XCLeaf NX E L Machine Result)
    (wf : Runtime.Message → Bool) (init0 : Machine)
    (opcodec : Codec.Bytes Operation) (rcodec : Codec.Bytes Result)
    (stepS : Codec.Bytes (RSMImplementation.Message2 M) → Finset PublicKey →
      NF × (NL × NX) →
      Runtime.Input E (ReplicationServiceAPI.Context Operation) L →
      ((NF × (NL × NX)) × E) × ReplicationServiceAPI.Query Operation Result)
    (h : ∀ codec F n input, stepS codec F n input =
      origStepQ fep lmce xcp wf opcodec rcodec F codec n input)
    (hX : ∀ cd nx (i i' : ProgramQuery.Input L), xcp.iface cd nx i =
      xcp.iface cd nx i') :
    { orig fep lmce xcp wf init0 opcodec rcodec with
      handle := fun codec node input =>
        (zwrap (stepS codec) (zeroStep fep opcodec rcodec codec) node
          input).1 } = orig fep lmce xcp wf init0 opcodec rcodec := by
  have h' : (fun codec node input =>
      (zwrap (stepS codec) (zeroStep fep opcodec rcodec codec) node
          input).1) =
      (orig fep lmce xcp wf init0 opcodec rcodec).handle := by
    funext codec node input
    rw [zwrap_congr _ (fun F => origStepQ fep lmce xcp wf opcodec rcodec F codec)
      _ _ _ _ (fun F n => h codec F n input) (fun _ => rfl),
      origStepQ_eq (init0 := init0) (hX := hX)]
  rw [h']

def pin (wf : Runtime.Message → Bool)
    (q : ReplicatedLogServiceImplementation.Query3)
    (d : ExecutionLedger.Decision) :
    ReplicatedLogServiceImplementation.Query3 :=
  { q with first := { q.first with
      second := { q.first.second with
      delivered := fun _ _ => q.first.second.delivered wf d,
      executed := fun _ _ => q.first.second.executed wf d,
      expectedAfter := fun _ _ => q.first.second.expectedAfter wf d,
      progressAfter := fun _ _ =>
        q.first.second.progressAfter wf d } } }

@[inline]
def pinLedger (wf : Runtime.Message → Bool) (n : RSMCore.Node)
    (q : ReplicatedLogServiceImplementation.Query3)
    (d : ExecutionLedger.Decision) :
    ReplicatedLogServiceImplementation.Query3 :=
  let r : Thunk (ExecutionLedger.Ledger × List ExecutionLedger.Command ×
      List ExecutionLedger.Key) := Thunk.mk fun _ =>
    ExecutionLedger.step wf n.1.params.issuers n.1.params.period n.1.ledger d true
  { q with first := { q.first with
      second := { q.first.second with
      delivered := fun _ _ => r.get.2.1,
      executed := fun _ _ => r.get.2.2,
      expectedAfter := fun _ _ src => ExecutionLedger.expected r.get.1 src,
      progressAfter := fun _ _ => r.get.1.exec } } }

theorem pinLedger_eq {Env LazySig : Type} (wf : Runtime.Message → Bool)
    (n : RSMCore.Node)
    (q : ReplicatedLogServiceImplementation.Query3)
    (h : ∃ (cd : Codec.Bytes RSMCore.Message) (e : Event)
        (c : Codec.Bytes RSMCore.Message) (inp : ProgramQuery.Input LazySig),
      q.first.second = ReplicatedLogServiceImplementation.qyFn cd e
        ((RSMCore.leaf (Env := Env) (LazySig := LazySig)).iface c n inp))
    (d : ExecutionLedger.Decision) : pinLedger wf n q d = pin wf q d := by
  obtain ⟨cd, e, c, inp, h⟩ := h
  simp only [pinLedger, pin, h]
  rfl

@[inline]
def pinLedgerE (wf : Runtime.Message → Bool) (evt : Event)
    (n : RSMCore.Node)
    (q : ReplicatedLogServiceImplementation.Query3)
    (d : ExecutionLedger.Decision) :
    ReplicatedLogServiceImplementation.Query3 :=
  let r := match evt with
    | .message .. => some (ExecutionLedger.step wf n.1.params.issuers
        n.1.params.period n.1.ledger d true)
    | _ => none
  { q with first := { q.first with
      second := { q.first.second with
      delivered := fun _ _ => match r with
        | some r => r.2.1
        | none => q.first.second.delivered wf d,
      executed := fun _ _ => match r with
        | some r => r.2.2
        | none => q.first.second.executed wf d,
      expectedAfter := fun _ _ src => match r with
        | some r => ExecutionLedger.expected r.1 src
        | none => q.first.second.expectedAfter wf d src,
      progressAfter := fun _ _ => match r with
        | some r => r.1.exec
        | none => q.first.second.progressAfter wf d } } }

theorem pinLedgerE_eq {Env LazySig : Type} (wf : Runtime.Message → Bool)
    (evt : Event) (n : RSMCore.Node)
    (q : ReplicatedLogServiceImplementation.Query3)
    (h : ∃ (cd : Codec.Bytes RSMCore.Message) (e : Event)
        (c : Codec.Bytes RSMCore.Message) (inp : ProgramQuery.Input LazySig),
      q.first.second = ReplicatedLogServiceImplementation.qyFn cd e
        ((RSMCore.leaf (Env := Env) (LazySig := LazySig)).iface c n inp))
    (d : ExecutionLedger.Decision) : pinLedgerE wf evt n q d = pin wf q d := by
  cases evt with
  | message msg sigs =>
    obtain ⟨cd, e, c, inp, h⟩ := h
    simp only [pinLedgerE, pin, h]
    rfl
  | interrupt => rfl
  | timeout t => rfl

@[inline]
def ledgerAt (wf : Runtime.Message → Bool) (n : RSMCore.Node)
    (d : ExecutionLedger.Decision) (evt : Event) :
    Option (ExecutionLedger.Ledger × List ExecutionLedger.Command ×
      List ExecutionLedger.Key) :=
  match evt with
  | .message .. => some (ExecutionLedger.step wf n.1.params.issuers
      n.1.params.period n.1.ledger d true)
  | _ => none

@[inline]
def pinLedgerR (wf : Runtime.Message → Bool)
    (r : Option (ExecutionLedger.Ledger × List ExecutionLedger.Command ×
      List ExecutionLedger.Key)) (q : ReplicatedLogServiceImplementation.Query3)
    (d : ExecutionLedger.Decision) :
    ReplicatedLogServiceImplementation.Query3 :=
  { q with first := { q.first with
      second := { q.first.second with
      delivered := fun _ _ => match r with
        | some r => r.2.1
        | none => q.first.second.delivered wf d,
      executed := fun _ _ => match r with
        | some r => r.2.2
        | none => q.first.second.executed wf d,
      expectedAfter := fun _ _ src => match r with
        | some r => ExecutionLedger.expected r.1 src
        | none => q.first.second.expectedAfter wf d src,
      progressAfter := fun _ _ => match r with
        | some r => r.1.exec
        | none => q.first.second.progressAfter wf d } } }

theorem pinLedgerE_R (wf : Runtime.Message → Bool) (evt : Event)
    (n : RSMCore.Node)
    (q : ReplicatedLogServiceImplementation.Query3)
    (d : ExecutionLedger.Decision) :
    pinLedgerE wf evt n q d = pinLedgerR wf (ledgerAt wf n d evt) q d := by
  cases evt <;> rfl

theorem lsQuery_pin {M : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M))
    (evt : Event)
    (q : ReplicatedLogServiceImplementation.Query3)
    (d : ExecutionLedger.Decision) :
    lsQuery wf codec evt (pin wf q d) d = lsQuery wf codec evt q d :=
  rfl

theorem contextHelperWith_pin {M : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M))
    (evt : Event) (q : ReplicatedLogServiceImplementation.Query3)
    (ctx : ReplicatedLogServiceAPI.Context) (d : ExecutionLedger.Decision) :
    ReplicatedLogServiceImplementation.contextHelperWith wf codec evt
        (pin wf q d) ctx d =
      ReplicatedLogServiceImplementation.contextHelperWith wf codec evt q ctx
        d :=
  rfl

def fusedStepQP {NF NL E M L NX Machine Operation Result : Type}
    (fep : FELeaf NF E L) (lmce : LSLeaf NL E M L)
    (xcp : XCLeaf NX E L Machine Result)
    (wf : Runtime.Message → Bool) (opcodec : Codec.Bytes Operation)
    (pinQ : NL → ReplicatedLogServiceImplementation.Query3 →
      ExecutionLedger.Decision → ReplicatedLogServiceImplementation.Query3)
    (rcodec : Codec.Bytes Result) (F : Finset PublicKey)
    (codec : Codec.Bytes (RSMImplementation.Message2 M)) (node : NF × (NL × NX))
    (input : Runtime.Input E (ReplicationServiceAPI.Context Operation) L) :
    ((NF × (NL × NX)) × E) × ReplicationServiceAPI.Query Operation Result :=
  let evt := input.evt
  let sysq : ProgramQuery.Cryptography L :=
    { sign := input.sys.sign, verify := input.sys.verify, hash := input.sys.hash }
  let sysS := ZeroExtensionProgram.filterSys F input.sys
  let sysqS : ProgramQuery.Cryptography _ :=
    { sign := sysS.sign, verify := sysS.verify, hash := sysS.hash }
  let cF := SumCodec2Example.codec1 codec
  let cR := SumCodec2Example.codec2 codec
  let c1 := SumCodec2Example.codec1 cR
  let c2 := SumCodec2Example.codec2 cR
  let eF := ProgramBuilderSum2Example.eventFor codec.dec 1 evt
  let eR := ProgramBuilderSum2Example.eventFor codec.dec 2 evt
  let e1 := ProgramBuilderSum2Example.eventFor cR.dec 1 eR
  let e2 := ProgramBuilderSum2Example.eventFor cR.dec 2 eR
  let qF := fep.iface cF node.1 { sys := sysq, evt := evt }
  let qL := lmce.iface c1 node.2.1 { sys := sysqS, evt := evt }
  let qV := ReplicatedLogServiceImplementation.viewQuery c1 evt qL
  let qX := xcp.iface c2 node.2.2 { sys := sysqS, evt := evt }
  let chk := qF.checkRequest
  let d := ReplicatedLogServiceImplementation.stepDecision c1 evt qV chk
  let qP := pinQ node.2.1 qV d
  let q2 : RSMRootFused.Query2F Result :=
    { first := qF, second := { first := lsQuery wf c1 evt qP d, second := qX } }
  let ctxR := RSMRootFused.contextS opcodec codec evt q2 input.ctx
  let rF := fep.handle cF node.1
    { sys := input.sys, env := input.env, ctx := ctxR.first, evt := eF }
  let p := childQuery lmce codec node.2.1 sysqS evt chk qL qP d
  let ctxL := splitJ c1 e1 p.1
    (ReplicatedLogServiceImplementation.contextHelperWith wf c1 e1
      p.2.1 ctxR.second.first p.2.2)
  let r1 := lmce.handle c1 node.2.1
    { sys := sysS, env := rF.2, ctx := ctxL, evt := e1 }
  let r2 := xcp.handle c2 node.2.2
    { sys := sysS, env := r1.2, ctx := ctxR.second.second, evt := e2 }
  (((rF.1, (r1.1, r2.1)), r2.2), RSMImplementation.interface rcodec codec evt ⟨q2.first, some (ReplicaImplementation.interface
    (SumCodec2Example.codec2 codec) evt q2.second)⟩)

theorem fusedStepQP_eq {NF NL E M L NX Machine Operation Result : Type}
    (fep : FELeaf NF E L) (lmce : LSLeaf NL E M L)
    (xcp : XCLeaf NX E L Machine Result)
    (wf : Runtime.Message → Bool) (opcodec : Codec.Bytes Operation)
    (pinQ : NL → ReplicatedLogServiceImplementation.Query3 →
      ExecutionLedger.Decision → ReplicatedLogServiceImplementation.Query3)
    (rcodec : Codec.Bytes Result) (F : Finset PublicKey)
    (codec : Codec.Bytes (RSMImplementation.Message2 M)) (node : NF × (NL × NX))
    (input : Runtime.Input E (ReplicationServiceAPI.Context Operation) L)
    (hpin : ∀ (e : Event) (inp : ProgramQuery.Input L) d,
      pinQ node.2.1 (ReplicatedLogServiceImplementation.viewQuery
          (SumCodec2Example.codec1 (SumCodec2Example.codec2 codec)) e
          (lmce.iface (SumCodec2Example.codec1
            (SumCodec2Example.codec2 codec)) node.2.1 inp)) d =
        pin wf (ReplicatedLogServiceImplementation.viewQuery
          (SumCodec2Example.codec1 (SumCodec2Example.codec2 codec)) e
          (lmce.iface (SumCodec2Example.codec1
            (SumCodec2Example.codec2 codec)) node.2.1 inp)) d) :
    fusedStepQP fep lmce xcp wf opcodec pinQ rcodec F codec node input =
      fusedStepQ fep lmce xcp wf opcodec rcodec F codec node input := by
  simp only [fusedStepQP, fusedStepQ, hpin, lsQuery_pin]
  by_cases h : sameEvent codec input.evt = true
  · simp only [childQuery, h, ↓reduceIte, contextHelperWith_pin]
  · simp only [childQuery, h, Bool.false_eq_true, ↓reduceIte]

structure VerifyBox where
  fn : Verifier
  dummy : Nat := 0

def memoVerify (v : Verifier) (dir : Runtime.Directory.Indexed) :
    Event → VerifyBox
  | .message msg0 (sig0 :: _) =>
    let ts : Array (Thunk Runtime.Future) :=
      dir.entries.map fun e => Thunk.mk fun _ => v e.1 msg0 sig0
    { fn := fun (pk : Runtime.PublicKey) (msg : Runtime.Message)
          (sig : Signature) =>
        if ProgramBuilder.sameBytes sig sig0 &&
            ProgramBuilder.sameBytes msg msg0 then
          match dir.idOfKey? pk with
          | some i =>
            if h : i < ts.size then (ts[i]'h).get
            else v pk msg sig
          | none => v pk msg sig
        else v pk msg sig }
  | .message _ [] => { fn := v }
  | .interrupt => { fn := v }
  | .timeout _ => { fn := v }

theorem memoVerify_fn (v : Verifier) (dir : Runtime.Directory.Indexed)
    (evt : Event) :
    (memoVerify v dir evt).fn = v := by
  match evt with
  | .message msg0 (sig0 :: _) =>
    funext pk msg sig
    simp only [memoVerify]
    by_cases hs : ProgramBuilder.sameBytes sig sig0 = true ∧
        ProgramBuilder.sameBytes msg msg0 = true
    · obtain ⟨h1, h2⟩ := hs
      have e1 := (ProgramBuilder.sameBytes_iff _ _).mp h1
      have e2 := (ProgramBuilder.sameBytes_iff _ _).mp h2
      subst e1 e2
      simp only [h1, h2, Bool.and_self, ite_true]
      split
      · rename_i i hi
        split
        · rename_i h
          ext u
          cases u
          have hf := Array.findIdx?_eq_some_iff_getElem.mp
            (show dir.entries.findIdx? (·.1 == pk) = some i from hi)
          have hi' : i < dir.entries.size := by simpa using h
          have he : (dir.entries[i]'hi').1 = pk := by
            obtain ⟨_, he, _⟩ := hf
            simpa using he
          simp only [Array.getElem_map]
          rw [← he]
          rfl
        · rfl
      · rfl
    · have hb : (ProgramBuilder.sameBytes sig sig0 &&
          ProgramBuilder.sameBytes msg msg0) = false := by
        simpa [Bool.and_eq_true] using hs
      simp only [hb, Bool.false_eq_true, ite_false]
  | .message _ [] => rfl
  | .interrupt => rfl
  | .timeout _ => rfl

structure HashBox where
  fn : Runtime.Hasher
  dummy : Nat := 0

def memoHash (h : Runtime.Hasher) (pay0 : Runtime.Message) : HashBox :=
  let t := Thunk.mk fun _ => h pay0
  { fn := fun m => if ProgramBuilder.sameBytes m pay0 then t.get else h m }

theorem memoHash_fn (h : Runtime.Hasher) (pay0 : Runtime.Message) :
    (memoHash h pay0).fn = h := by
  funext m
  simp only [memoHash]
  by_cases hs : ProgramBuilder.sameBytes m pay0 = true
  · have e := (ProgramBuilder.sameBytes_iff _ _).mp hs
    subst e
    simp only [hs, ite_true]
    rfl
  · simp only [hs, Bool.false_eq_true, ite_false]

abbrev MemoKey := Option Runtime.Message

def memoVerifyK (v : Verifier) (dir : Runtime.Directory.Indexed)
    (msg0 : Thunk Runtime.Message) : Event → VerifyBox
  | .message _ (sig0 :: _) =>
    let ts : Array (Thunk Runtime.Future) :=
      dir.entries.map fun e => Thunk.mk fun _ => v e.1 msg0.get sig0
    { fn := fun (pk : Runtime.PublicKey) (msg : Runtime.Message)
          (sig : Signature) =>
        if ProgramBuilder.sameBytes sig sig0 &&
            ProgramBuilder.sameBytes msg msg0.get then
          match dir.idOfKey? pk with
          | some i =>
            if h : i < ts.size then (ts[i]'h).get
            else v pk msg sig
          | none => v pk msg sig
        else v pk msg sig }
  | .message _ [] => { fn := v }
  | .interrupt => { fn := v }
  | .timeout _ => { fn := v }

theorem memoVerifyK_fn (v : Verifier) (dir : Runtime.Directory.Indexed)
    (msg0 : Thunk Runtime.Message) (evt : Event) :
    (memoVerifyK v dir msg0 evt).fn = v := by
  match evt with
  | .message m (sig0 :: rest) =>
    have h := memoVerify_fn v dir (.message msg0.get (sig0 :: rest))
    simp only [memoVerify] at h
    simp only [memoVerifyK]
    exact h
  | .message _ [] => rfl
  | .interrupt => rfl
  | .timeout _ => rfl

def ppDigestForm (msg0 pay0 d : Runtime.Message) : Runtime.Message :=
  (msg0.extract 0 (msg0.size - pay0.size - 1)).push 1 ++ d

def memoSys {E C L : Type} (dir : Runtime.Directory.Indexed) (gate : MemoKey)
    (input : Runtime.Input E C L) : Runtime.Input E C L :=
  match gate, input.evt with
  | some pay0, .message msg0 _ =>
    let hb := memoHash input.sys.hash pay0
    let key := Thunk.mk fun _ => ppDigestForm msg0 pay0 (hb.fn pay0)
    { input with sys := { input.sys with hash := hb.fn, verify :=
        (memoVerifyK input.sys.verify dir key input.evt).fn } }
  | _, _ => input

theorem memoSys_eq {E C L : Type} (dir : Runtime.Directory.Indexed)
    (gate : MemoKey)
    (input : Runtime.Input E C L) : memoSys dir gate input = input := by
  unfold memoSys
  split
  · simp only [memoVerifyK_fn, memoHash_fn]
  · rfl

def gateOf {M : Type} (gate : Option M → MemoKey) (codec : Codec.Bytes M) :
    Event → MemoKey
  | .message msg _ => gate (codec.dec msg)
  | _ => none

def fusedStepL {NF X Y E M L NX Machine Operation Result : Type}
    (fep : FELeaf NF E L)
    (lmce : LSLeaf ((X × RSMCore.Node) × Y) E M L)
    (xcp : XCLeaf NX E L Machine Result)
    (wf : Runtime.Message → Bool) (opcodec : Codec.Bytes Operation)
    (gate : Option (RSMImplementation.Message2 M) → RSMRootFused.MemoKey)
    (rcodec : Codec.Bytes Result) (F : Finset PublicKey)
    (codec : Codec.Bytes (RSMImplementation.Message2 M))
    (node : NF × (((X × RSMCore.Node) × Y) × NX))
    (input : Runtime.Input E (ReplicationServiceAPI.Context Operation) L) :
    ((NF × (((X × RSMCore.Node) × Y) × NX)) × E) ×
      ReplicationServiceAPI.Query Operation Result :=
  fusedStepQP fep lmce xcp wf opcodec (fun n q d => pinLedger wf n.1.2 q d)
    rcodec F codec node
    (memoSys node.2.1.1.2.1.params.dir (gateOf gate codec input.evt) input)

theorem fusedStepL_eq {NF X Y E M L NX Machine Operation Result : Type}
    (fep : FELeaf NF E L)
    (lmce : LSLeaf ((X × RSMCore.Node) × Y) E M L)
    (xcp : XCLeaf NX E L Machine Result)
    (wf : Runtime.Message → Bool) (opcodec : Codec.Bytes Operation)
    (rcodec : Codec.Bytes Result) (F : Finset PublicKey)
    (codec : Codec.Bytes (RSMImplementation.Message2 M))
    (node : NF × (((X × RSMCore.Node) × Y) × NX))
    (input : Runtime.Input E (ReplicationServiceAPI.Context Operation) L)
    (gate : Option (RSMImplementation.Message2 M) → RSMRootFused.MemoKey)
    (hmc : ∀ inp : ProgramQuery.Input L, ∃
        (c : Codec.Bytes RSMCore.Message),
      (lmce.iface (SumCodec2Example.codec1 (SumCodec2Example.codec2 codec))
        node.2.1 inp).first.second =
        (RSMCore.leaf (Env := E) (LazySig := L)).iface c node.2.1.1.2 inp) :
    fusedStepL fep lmce xcp wf opcodec gate rcodec F codec node input =
      fusedStepQ fep lmce xcp wf opcodec rcodec F codec node input := by
  simp only [fusedStepL, memoSys_eq]
  exact fusedStepQP_eq _ _ _ _ _ _ _ _ _ _ _ (fun e inp d =>
    pinLedger_eq (LazySig := L) _ _ _ (by
      obtain ⟨c, h⟩ := hmc inp
      exact ⟨_, e, c, inp, congrArg (ReplicatedLogServiceImplementation.qyFn
        (ReplicatedLogServiceImplementation.coreCodecJ
          (SumCodec2Example.codec1 (SumCodec2Example.codec2 codec))) e) h⟩) d)

def fusedL {NF X Y E M L NX Machine Operation Result : Type}
    (fep : FELeaf NF E L)
    (lmce : LSLeaf ((X × RSMCore.Node) × Y) E M L)
    (xcp : XCLeaf NX E L Machine Result) (wf : Runtime.Message → Bool)
    (init0 : Machine) (opcodec : Codec.Bytes Operation)
    (rcodec : Codec.Bytes Result)
    (gate : Option (RSMImplementation.Message2 M) → RSMRootFused.MemoKey) :
    RootLeaf NF ((X × RSMCore.Node) × Y) NX E M L Machine
      Operation Result :=
  { orig fep lmce xcp wf init0 opcodec rcodec with
    handle := fun codec node input =>
        (zwrap (fun F => fusedStepL fep lmce xcp wf opcodec gate rcodec F codec)
          (zeroStep fep opcodec rcodec codec) node input).1 }

theorem fusedL_eq {NF X Y E M L NX Machine Operation Result : Type}
    (fep : FELeaf NF E L)
    (lmce : LSLeaf ((X × RSMCore.Node) × Y) E M L)
    (xcp : XCLeaf NX E L Machine Result) (wf : Runtime.Message → Bool)
    (init0 : Machine) (opcodec : Codec.Bytes Operation)
    (rcodec : Codec.Bytes Result)
    (gate : Option (RSMImplementation.Message2 M) → RSMRootFused.MemoKey)
    (hmc : ∀ codec n (inp : ProgramQuery.Input L), ∃
        (c : Codec.Bytes RSMCore.Message),
      (lmce.iface codec n inp).first.second =
        (RSMCore.leaf (Env := E) (LazySig := L)).iface c n.1.2 inp)
    (hX : ∀ cd nx (i i' : ProgramQuery.Input L), xcp.iface cd nx i =
      xcp.iface cd nx i') :
    fusedL fep lmce xcp wf init0 opcodec rcodec gate =
      orig fep lmce xcp wf init0 opcodec rcodec :=
  orig_handle_eq fep lmce xcp wf init0 opcodec rcodec _ (fun codec F n input => by
    rw [fusedStepL_eq _ _ _ _ _ _ _ _ _ _ _ (fun inp => hmc _ _ inp),
      fusedStepQ_eq]) hX

abbrev LSLeafK (NL E M L K : Type) :=
  QueryShare.LeafK ReplicatedLogServiceAPI.ParametersJ NL E
    (ReplicatedLogServiceAPI.Message3 M) ReplicatedLogServiceAPI.ContextJ L
    ReplicatedLogServiceAPI.QueryJ K

def proj1 {M1 M2 : Type} (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (evt : Event) : Codec.Bytes M1 :=
  match evt with
  | .message msg _ => SumCodec2.spec1 codec msg
      (SumCodec2.decode1 codec.dec msg)
  | _ => SumCodec2Example.codec1 codec

def proj2 {M1 M2 : Type} (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (evt : Event) : Codec.Bytes M2 :=
  match evt with
  | .message msg _ => SumCodec2.spec2 codec msg
      (SumCodec2.decode2 codec.dec msg)
  | _ => SumCodec2Example.codec2 codec

theorem proj1_eq {M1 M2 : Type} (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (evt : Event) : proj1 codec evt = SumCodec2Example.codec1 codec := by
  cases evt with
  | message msg sigs =>
    simp only [proj1, SumCodec2.spec1_eq]
    exact ProgramBuilder.specOf_eq _ _ _ rfl
  | interrupt => rfl
  | timeout t => rfl

theorem proj2_eq {M1 M2 : Type} (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (evt : Event) : proj2 codec evt = SumCodec2Example.codec2 codec := by
  cases evt with
  | message msg sigs =>
    simp only [proj2, SumCodec2.spec2_eq]
    exact ProgramBuilder.specOf_eq _ _ _ rfl
  | interrupt => rfl
  | timeout t => rfl

@[inline]
def proj1E {M1 M2 : Type} (e : Codec.Encoder M1 Codec.BytesT)
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (evt : Event) :
    Codec.Bytes M1 :=
  match evt with
  | .message msg _ =>
    let res := SumCodec2.decode1 codec.dec msg
    { enc := e,
      dec := fun (data : Codec.BytesT) =>
        if ProgramBuilder.sameBytes data msg then res
        else SumCodec2.decode1 codec.dec data }
  | _ => { enc := e, dec := SumCodec2.decode1 codec.dec }

@[inline]
def proj2E {M1 M2 : Type} (e : Codec.Encoder M2 Codec.BytesT)
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (evt : Event) :
    Codec.Bytes M2 :=
  match evt with
  | .message msg _ =>
    let res := SumCodec2.decode2 codec.dec msg
    { enc := e,
      dec := fun (data : Codec.BytesT) =>
        if ProgramBuilder.sameBytes data msg then res
        else SumCodec2.decode2 codec.dec data }
  | _ => { enc := e, dec := SumCodec2.decode2 codec.dec }

theorem proj1E_eq {M1 M2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (evt : Event) :
    proj1E (SumCodec2.encode1 codec.enc) codec evt = proj1 codec evt := by
  cases evt <;> rfl

theorem proj2E_eq {M1 M2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2)) (evt : Event) :
    proj2E (SumCodec2.encode2 codec.enc) codec evt = proj2 codec evt := by
  cases evt <;> rfl

theorem projR1E_eq {M0 M1 M2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M0 (JoinProgram2Sum.U2 M1 M2)))
    (evt : Event) :
    proj1E (SumCodec2.encode1 (SumCodec2.encode2 codec.enc))
        (proj2 codec evt) evt =
      proj1 (proj2 codec evt) evt := by
  cases evt <;> rfl

theorem projR2E_eq {M0 M1 M2 : Type}
    (codec : Codec.Bytes (JoinProgram2Sum.U2 M0 (JoinProgram2Sum.U2 M1 M2)))
    (evt : Event) :
    proj2E (SumCodec2.encode2 (SumCodec2.encode2 codec.enc))
        (proj2 codec evt) evt =
      proj2 (proj2 codec evt) evt := by
  cases evt <;> rfl

@[inline]
def fusedStepQPK {NF NL E M L NX Machine Operation Result K : Type}
    (fep : FELeaf NF E L) (lK : LSLeafK NL E M L K)
    (qOfF : K → ReplicatedLogServiceAPI.QueryJ)
    (hF : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M) → NL →
      Runtime.Input E ReplicatedLogServiceAPI.ContextJ L →
        Option K → NL × E) (xcp : XCLeaf NX E L Machine Result)
    (wf : Runtime.Message → Bool) (opcodec : Codec.Bytes Operation)
    (pinQ : NL → ReplicatedLogServiceImplementation.Query3 →
      ExecutionLedger.Decision → ReplicatedLogServiceImplementation.Query3)
    (rcodec : Codec.Bytes Result) (F : Finset PublicKey)
    (codec : Codec.Bytes (RSMImplementation.Message2 M)) (node : NF × (NL × NX))
    (input : Runtime.Input E (ReplicationServiceAPI.Context Operation) L) :
    ((NF × (NL × NX)) × E) × ReplicationServiceAPI.Query Operation Result :=
  let evt := input.evt
  let sysq : ProgramQuery.Cryptography L :=
    { sign := input.sys.sign, verify := input.sys.verify, hash := input.sys.hash }
  let sysS := ZeroExtensionProgram.filterSys F input.sys
  let sysqS : ProgramQuery.Cryptography _ :=
    { sign := sysS.sign, verify := sysS.verify, hash := sysS.hash }
  let cF := proj1 codec evt
  let cR := proj2 codec evt
  let c1 := proj1 cR evt
  let c2 := proj2 cR evt
  let eF := ProgramBuilderSum2Example.eventFor codec.dec 1 evt
  let eR := ProgramBuilderSum2Example.eventFor codec.dec 2 evt
  let e1 := ProgramBuilderSum2Example.eventFor cR.dec 1 eR
  let e2 := ProgramBuilderSum2Example.eventFor cR.dec 2 eR
  let qF := fep.iface cF node.1 { sys := sysq, evt := evt }
  let chk := qF.checkRequest
  let kL := lK.c.q c1 node.2.1 { sys := sysqS, evt := evt }
  let qL := qOfF kL
  let qV := ReplicatedLogServiceImplementation.viewQuery c1 evt qL
  let qX := xcp.iface c2 node.2.2 { sys := sysqS, evt := evt }
  let d := ReplicatedLogServiceImplementation.stepDecision c1 evt qV chk
  let qP := pinQ node.2.1 qV d
  let q2 : RSMRootFused.Query2F Result :=
    { first := qF, second := { first := lsQuery wf c1 evt qP d, second := qX } }
  let ctxR := RSMRootFused.contextS opcodec codec evt q2 input.ctx
  let rF := fep.handle cF node.1
    { sys := input.sys, env := input.env, ctx := ctxR.first, evt := eF }
  let r1 :=
    if sameEvent codec evt then
      hF c1 node.2.1 ⟨sysS, rF.2, splitJ c1 e1 qL
        (ReplicatedLogServiceImplementation.contextHelperWith wf c1 e1 qP
          ctxR.second.first d), e1⟩ (some kL)
    else
      let k1 := lK.c.q c1 node.2.1 { sys := sysqS, evt := e1 }
      let q1 := lK.c.qOf k1
      let v1 := ReplicatedLogServiceImplementation.viewQuery c1 e1 q1
      lK.c.h c1 node.2.1 ⟨sysS, rF.2, splitJ c1 e1 q1
        (ReplicatedLogServiceImplementation.contextHelperWith wf c1 e1 v1
          ctxR.second.first (ReplicatedLogServiceImplementation.stepDecision c1
            e1 v1 chk)), e1⟩ (some k1)
  let r2 := xcp.handle c2 node.2.2
    { sys := sysS, env := r1.2, ctx := ctxR.second.second, evt := e2 }
  (((rF.1, (r1.1, r2.1)), r2.2), RSMImplementation.interface rcodec codec evt ⟨q2.first, some (ReplicaImplementation.interface
    (SumCodec2Example.codec2 codec) evt q2.second)⟩)

theorem fusedStepQPK_eq {NF NL E M L NX Machine Operation Result K : Type}
    (fep : FELeaf NF E L) (lK : LSLeafK NL E M L K)
    (qOfF : K → ReplicatedLogServiceAPI.QueryJ)
    (hq : ∀ cd n i, qOfF (lK.c.q cd n i) = lK.c.qOf (lK.c.q cd n i))
    (hF : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M) → NL →
      Runtime.Input E ReplicatedLogServiceAPI.ContextJ L →
        Option K → NL × E) (hh : hF = lK.c.h)
    (xcp : XCLeaf NX E L Machine Result)
    (wf : Runtime.Message → Bool) (opcodec : Codec.Bytes Operation)
    (pinQ : NL → ReplicatedLogServiceImplementation.Query3 →
      ExecutionLedger.Decision → ReplicatedLogServiceImplementation.Query3)
    (rcodec : Codec.Bytes Result) (F : Finset PublicKey)
    (codec : Codec.Bytes (RSMImplementation.Message2 M)) (node : NF × (NL × NX))
    (input : Runtime.Input E (ReplicationServiceAPI.Context Operation) L) :
    fusedStepQPK fep lK qOfF hF xcp wf opcodec pinQ rcodec F codec node input =
      fusedStepQP fep lK.leaf xcp wf opcodec pinQ rcodec F codec node input := by
  obtain ⟨sys, env, ctx, evt⟩ := input
  subst hh
  simp only [fusedStepQPK, proj1_eq, proj2_eq, hq]
  by_cases h : sameEvent codec evt = true
  · have he := sameEvent_spec codec evt h
    simp only [fusedStepQP, childQuery, h, ite_true, lK.ok.iface]
    rw [he, QueryShare.cached']
  · simp only [fusedStepQP, childQuery, h, Bool.false_eq_true,
      ite_false, lK.ok.iface, QueryShare.cached']

@[inline]
def fusedStepLK {NF X Y E M L NX Machine Operation Result K : Type}
    (fep : FELeaf NF E L)
    (lK : LSLeafK ((X × RSMCore.Node) × Y) E M L K)
    (qOfF : K → ReplicatedLogServiceAPI.QueryJ)
    (hF : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M) →
      (X × RSMCore.Node) × Y →
      Runtime.Input E ReplicatedLogServiceAPI.ContextJ L →
        Option K → ((X × RSMCore.Node) × Y) × E)
    (xcp : XCLeaf NX E L Machine Result)
    (wf : Runtime.Message → Bool) (opcodec : Codec.Bytes Operation)
    (gate : Option (RSMImplementation.Message2 M) → RSMRootFused.MemoKey)
    (rcodec : Codec.Bytes Result) (F : Finset PublicKey)
    (codec : Codec.Bytes (RSMImplementation.Message2 M))
    (node : NF × (((X × RSMCore.Node) × Y) × NX))
    (input : Runtime.Input E (ReplicationServiceAPI.Context Operation) L) :
    ((NF × (((X × RSMCore.Node) × Y) × NX)) × E) ×
      ReplicationServiceAPI.Query Operation Result :=
  fusedStepQPK fep lK qOfF hF xcp wf opcodec
    (fun n q d => pinLedgerE wf input.evt n.1.2 q d) rcodec F codec node
    (memoSys node.2.1.1.2.1.params.dir (gateOf gate codec input.evt) input)

theorem fusedStepLK_eq {NF X Y E M L NX Machine Operation Result K : Type}
    (fep : FELeaf NF E L)
    (lK : LSLeafK ((X × RSMCore.Node) × Y) E M L K)
    (qOfF : K → ReplicatedLogServiceAPI.QueryJ)
    (hq : ∀ cd n i, qOfF (lK.c.q cd n i) = lK.c.qOf (lK.c.q cd n i))
    (hF : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M) →
      (X × RSMCore.Node) × Y →
      Runtime.Input E ReplicatedLogServiceAPI.ContextJ L →
        Option K → ((X × RSMCore.Node) × Y) × E)
    (hh : hF = lK.c.h) (xcp : XCLeaf NX E L Machine Result)
    (wf : Runtime.Message → Bool) (opcodec : Codec.Bytes Operation)
    (gate : Option (RSMImplementation.Message2 M) → RSMRootFused.MemoKey)
    (rcodec : Codec.Bytes Result) (F : Finset PublicKey)
    (codec : Codec.Bytes (RSMImplementation.Message2 M))
    (node : NF × (((X × RSMCore.Node) × Y) × NX))
    (input : Runtime.Input E (ReplicationServiceAPI.Context Operation) L)
    (hmc : ∀ inp : ProgramQuery.Input L, ∃
        (c : Codec.Bytes RSMCore.Message),
      (lK.leaf.iface (SumCodec2Example.codec1 (SumCodec2Example.codec2 codec))
        node.2.1 inp).first.second =
        (RSMCore.leaf (Env := E) (LazySig := L)).iface c node.2.1.1.2 inp) :
    fusedStepLK fep lK qOfF hF xcp wf opcodec gate rcodec F codec node input =
      fusedStepQ fep lK.leaf xcp wf opcodec rcodec F codec node input := by
  simp only [fusedStepLK, fusedStepQPK_eq _ _ _ hq _ hh]
  rw [fusedStepQP_eq fep lK.leaf xcp wf opcodec
    (fun n q d => pinLedgerE wf input.evt n.1.2 q d) rcodec F codec node _
    (fun e inp d => pinLedgerE_eq (LazySig := L) _ _ _ _ (by
      obtain ⟨c, h⟩ := hmc inp
      exact ⟨_, e, c, inp, congrArg (ReplicatedLogServiceImplementation.qyFn
        (ReplicatedLogServiceImplementation.coreCodecJ
          (SumCodec2Example.codec1 (SumCodec2Example.codec2 codec))) e) h⟩) d), memoSys_eq]

end RSMRootFused

namespace RSMMain

abbrev Parameters (Machine : Type) := RSMImplementation.ImplParameters Machine

abbrev EBNode (LazySig : Type) :=
  (PreprepareImplementation.Node × EphemeralVoteImplementation.Node LazySig) ×
    EphemeralVoteImplementation.Node LazySig

abbrev SlotNode (LazySig : Type) :=
  JoinProgram.MapNode SlotMultiviewAPI.Parameters Nat (EBNode LazySig)

abbrev LogNode (LazySig : Type) :=
  JoinProgram.MapNode LogAPI.Parameters SeqNum (SlotNode LazySig)

abbrev EpochNode :=
  JoinProgram.MapNode EpochMultiviewAPI.Parameters Nat
    EpochVoteImplementation.Node

abbrev LogServiceNode (LazySig : Type) :=
  (LogNode LazySig × RSMCore.Node) × EpochNode

abbrev Node (LazySig Machine Result : Type) :=
  FrontendImplementation.Node ×
    ZeroExtensionProgram.Node
      (LogServiceNode LazySig × ExecutorAPI.Node Machine Result)

abbrev Initializer (LazySig Machine Result : Type) :=
  Runtime.Initializer (Parameters Machine) (Node LazySig Machine Result)

abbrev Handler (Env LazySig Machine Operation Result : Type) :=
  Runtime.Handler (Node LazySig Machine Result) Env
    (ReplicationServiceAPI.Context Operation) LazySig

abbrev Program (Env LazySig Machine Operation Result : Type) :=
  Runtime.Program (Parameters Machine) (Node LazySig Machine Result) Env
    (ReplicationServiceAPI.Context Operation) LazySig

abbrev QueryHandler (LazySig Machine Operation Result : Type) :=
  Runtime.QueryHandler (Node LazySig Machine Result) LazySig
    (ReplicationServiceAPI.Query Operation Result)

structure PrivConfig where
  leader : NodeID
  cduration : Time
  vduration : Time
  capacity : SeqNum
  allotment : SeqNum
  period : SeqNum
  window : SeqNum
  ppspeculate : Nat
  maxBatch : Nat := 0

abbrev Priv := PrivConfig

structure Config (Machine Priv : Type) where
  directory : Runtime.Directory.Indexed
  replicas : Runtime.Directory.Indexed
  init : Machine
  priv : Priv

def makeRecord {Machine : Type} (c : Config Machine Priv) :
    PublicKey →
      Option (ReplicationServiceAPI.Parameters RSMImplementation.Private Machine) :=
  fun k =>
    match c.directory.idOfKey? k with
    | some id =>
      some ({ dir := c.directory,
              priv := { leader := c.priv.leader, cduration := c.priv.cduration,
                        vduration := c.priv.vduration,
                        capacity := c.priv.capacity,
                        allotment := c.priv.allotment, period := c.priv.period,
                        window := c.priv.window,
                        ppspeculate := c.priv.ppspeculate,
                        maxBatch := c.priv.maxBatch, replicas := c.replicas },
              init := c.init,
              id := id } : RSMImplementation.ImplParameters Machine)
    | none => none

def checkReplicas {Machine : Type} (c : Config Machine PrivConfig) : Bool :=
  c.replicas.entries.all
      (fun e => decide (c.directory.dir.address? e.1 = some e.2)) &&
    decide (c.priv.leader < c.replicas.size)

def replicaIds {Machine Priv : Type} (c : Config Machine Priv) :
    Finset NodeID :=
  (Finset.range c.directory.size).filter
    (fun i => (c.replicas.idOfKey? (c.directory.key! i)).isSome = true)

def checkParameters {Machine : Type} (c : Config Machine Priv) : Bool :=
  decide (0 < c.priv.capacity) &&
    decide (0 < c.priv.allotment) &&
    decide (c.priv.allotment * c.directory.size < c.priv.capacity) &&
    decide (0 < c.priv.period) && decide (c.priv.period < c.priv.window) &&
    decide (0 < c.priv.ppspeculate) &&
    decide (c.priv.leader < c.directory.size) && checkReplicas c

def Environment {Machine Priv : Type} (c : Config Machine Priv)
    (honest : PublicKey → Bool) : Prop :=
  Quorum.supermajority (replicaIds c).card
    ((replicaIds c).filter (fun i => honest (c.directory.key! i) = true)).card =
    true

def conditions {Machine Priv : Type} :
    ProofBuilderImplementation.DeploymentConditions (Config Machine Priv)
      (ReplicationServiceAPI.PublicParameters Machine) :=
  { NodeAssumptions := Environment, directoryOf := fun c => c.directory.dir,
    publicOf := fun c => { init := c.init } }

def testAllotment : SeqNum := 16

def testCapacity (n : Nat) : SeqNum := 2 * testAllotment * n

def testConfig {Machine : Type} (directory : Runtime.Directory.Indexed)
    (init : Machine) : Config Machine PrivConfig :=
  { directory, replicas := directory, init := init,
    priv :=
      { leader := 0, cduration := 1000 * 1000000,
        vduration := 100000 * 1000000,
        capacity := testCapacity directory.size, allotment := testAllotment,
        period := 8, window := 24, ppspeculate := 1 } }

@[inline]
def treeBuild {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) :
    Program Env LazySig A.Machine A.Operation A.Result × QueryHandler LazySig
      A.Machine A.Operation A.Result :=
  let lp := LogTree.logTree (Env := Env) (LazySig := LazySig)

  let evp := EpochVoteImplementation.leaf (Env := Env) (LazySig := LazySig)
  let epx := ProgramBuilder.foldNat
    (ProgramBuilder.TreeNat.mk (EpochMultiviewImplementation.pp0 evp.pp0)
      EpochMultiviewImplementation.pp evp)
  let epe := ProgramBuilder.Edge.mk (EpochMultiviewImplementation.pp0 evp.pp0)
    Function_.identity
    EpochMultiviewImplementation.context EpochMultiviewImplementation.interface
  let epp := ProgramBuilder.fold1 (ProgramBuilder.Tree1.mk epx epe)

  let lmp := LogManagerImplementation.leaf (Env := Env) (LazySig := LazySig)
  let crp := CoreReqImplementation.leaf (Env := Env) (LazySig := LazySig)
  let corep := ProgramBuilderSum2.fold2
    (ProgramBuilderSum2Example.Tree2.mk lmp crp)

  let lmce := ProgramBuilderSum2Example.fold2
      (ProgramBuilderSum2Example.Tree2.mk (ProgramBuilderSum2Example.fold2
        (ProgramBuilderSum2Example.Tree2.mk lp corep)) epp)
  let lce := ProgramBuilder.Edge.mk lmce.pp0 (fun p => p) (fun _ _ _ c => c)
    (fun _ _ q => q)
  let lcp := ProgramBuilder.fold1 (ProgramBuilder.Tree1.mk lmce lce)

  let lse := ReplicatedLogServiceImplementation.edgeJ
      (RSMImplementation.wellformed A.opcodec)
  let lsp := ProgramBuilder.fold1 (ProgramBuilder.Tree1.mk lcp lse)

  let xcp :=
      ExecutorImplementation.leaf (Env := Env) (LazySig := LazySig) A init0
  let lsx := ProgramBuilderSum2Example.fold2
      (ProgramBuilderSum2Example.Tree2.mk lsp xcp)
  let rpe := ReplicaImplementation.edge (LM := ReplicatedLogServiceAPI.Message3
      (Nat × JoinProgram3.U3 PreprepareImplementation.Message
        EphemeralVoteImplementation.Message
        EphemeralVoteImplementation.Message))
    (Result := A.Result) init0
  let rpp := ProgramBuilder.fold1 (ProgramBuilder.Tree1.mk lsx rpe)
  let lsz := ZeroExtensionProgram.leaf (Pub := Unit) rpp
  let fep := FrontendImplementation.leaf (Env := Env) (LazySig := LazySig)
  let fx := ProgramBuilderSum2Example.fold2
      (ProgramBuilderSum2Example.Tree2.mk fep lsz)

  let re := RSMImplementation.edge init0 A.opcodec A.rcodec
  let rp := ProgramBuilder.fold1 (ProgramBuilder.Tree1.mk fx re)

  ProgramBuilder.build rp

derive_fused buildL1 from treeBuild unfolding [LogTree.logTree,
  ProgramBuilder.fold1, ProgramBuilderSum3.fold3, ProgramBuilderSum3.init3,
  ProgramBuilderSum3.empty3, ProgramBuilderSum3.interface3,
  ProgramBuilderSum2.fold2, ProgramBuilderSum2.init2, ProgramBuilderSum2.empty2,
  RestrictProgram.handle, RestrictProgram.input,
  ProgramQuery.instantiateContext, ProgramQuery.instantiateInterface,
  Function_.compose, Function_.identity,
  PreprepareImplementation.leaf, PreprepareImplementation.interface,
  PreprepareImplementation.interfaceHelper,
  EphemeralVoteImplementation.leaf, EphemeralVoteImplementation.interface,
  EphemeralVoteImplementation.interfaceHelper,
  EphemeralBroadcastImplementation.edge, EphemeralBroadcastImplementation.context,
  EphemeralBroadcastImplementation.interface,
  SlotMultiviewImplementation.pp0, SlotMultiviewImplementation.pp,
  SlotMultiviewImplementation.context, LogImplementation.pp0, LogImplementation.pp,
  LogImplementation.context,
  EpochVoteImplementation.leaf, EpochMultiviewImplementation.pp0,
  EpochMultiviewImplementation.pp, EpochMultiviewImplementation.context,
  EpochMultiviewImplementation.interface,
  LogManagerImplementation.leaf, CoreReqImplementation.leaf,
  ReplicatedLogServiceImplementation.edgeJ, ReplicatedLogServiceImplementation.contextJ,
  ReplicatedLogServiceImplementation.interfaceJ, ReplicatedLogServiceImplementation.ppJ,
  ReplicatedLogServiceImplementation.pp0,
  ExecutorImplementation.leaf, ReplicaImplementation.edge, ReplicaImplementation.context,
  ReplicaImplementation.interface, ReplicaImplementation.pp0, ReplicaImplementation.pp,
  ZeroExtensionProgram.leaf, ZeroExtensionProgram.restrict,
  FrontendImplementation.leaf, RSMImplementation.edge, RSMImplementation.context,
  RSMImplementation.interface, RSMImplementation.pp0, RSMImplementation.pp]

derive_fused buildL2 from treeBuild unfolding [LogTree.logTree,
  ProgramBuilder.fold1, ProgramBuilderSum3.fold3, ProgramBuilderSum3.init3,
  ProgramBuilderSum3.empty3, ProgramBuilderSum3.interface3,
  ProgramBuilderSum2.fold2, ProgramBuilderSum2.init2, ProgramBuilderSum2.empty2,
  RestrictProgram.handle, RestrictProgram.input,
  ProgramQuery.instantiateContext, ProgramQuery.instantiateInterface,
  Function_.compose, Function_.identity,
  PreprepareImplementation.leaf, PreprepareImplementation.interface,
  PreprepareImplementation.interfaceHelper,
  EphemeralVoteImplementation.leaf, EphemeralVoteImplementation.interface,
  EphemeralVoteImplementation.interfaceHelper,
  EphemeralBroadcastImplementation.edge, EphemeralBroadcastImplementation.context,
  EphemeralBroadcastImplementation.interface,
  SlotMultiviewImplementation.pp0, SlotMultiviewImplementation.pp,
  SlotMultiviewImplementation.context, LogImplementation.pp0, LogImplementation.pp,
  LogImplementation.context,
  EpochVoteImplementation.leaf, EpochMultiviewImplementation.pp0,
  EpochMultiviewImplementation.pp, EpochMultiviewImplementation.context,
  EpochMultiviewImplementation.interface,
  LogManagerImplementation.leaf, CoreReqImplementation.leaf,
  ReplicatedLogServiceImplementation.edgeJ, ReplicatedLogServiceImplementation.contextJ,
  ReplicatedLogServiceImplementation.interfaceJ, ReplicatedLogServiceImplementation.ppJ,
  ReplicatedLogServiceImplementation.pp0,
  ExecutorImplementation.leaf, ReplicaImplementation.edge, ReplicaImplementation.context,
  ReplicaImplementation.interface, ReplicaImplementation.pp0, ReplicaImplementation.pp,
  ZeroExtensionProgram.leaf, ZeroExtensionProgram.restrict,
  FrontendImplementation.leaf, RSMImplementation.edge, RSMImplementation.context,
  RSMImplementation.interface, RSMImplementation.pp0, RSMImplementation.pp] cse

attribute [csimp] buildL1.eq

def leaves {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) :=
  let ppp := PreprepareImplementation.leaf (Env := Env) (LazySig := LazySig)
  let ep := EphemeralVoteImplementation.leaf (Env := Env) (LazySig := LazySig)
  let pppcp := ProgramBuilderSum3.fold3 (ProgramBuilderSum3.Tree3.mk ppp ep ep)

  let ebe := EphemeralBroadcastImplementation.edgeFast
  let ebp := ProgramBuilder.fold1 (ProgramBuilder.Tree1.mk pppcp ebe)

  let smx := ProgramBuilder.foldNat
    (ProgramBuilder.TreeNat.mk (SlotMultiviewImplementation.pp0 ebp.pp0)
      SlotMultiviewImplementation.pp ebp)
  let sme := ProgramBuilder.Edge.mk (SlotMultiviewImplementation.pp0 ebp.pp0)
    Function_.identity
    SlotMultiviewImplementation.context SlotMultiviewImplementation.interface
  let smp := ProgramBuilder.fold1 (ProgramBuilder.Tree1.mk smx sme)

  let lx := ProgramBuilder.foldNat
    (ProgramBuilder.TreeNat.mk (LogImplementation.pp0 smp.pp0)
        LogImplementation.pp smp)
  let lp := LogImplementation.fold1Fast lx (LogImplementation.pp0 smp.pp0)

  let evp := EpochVoteImplementation.leaf (Env := Env) (LazySig := LazySig)
  let epx := ProgramBuilder.foldNat
    (ProgramBuilder.TreeNat.mk (EpochMultiviewImplementation.pp0 evp.pp0)
      EpochMultiviewImplementation.pp evp)
  let epe := ProgramBuilder.Edge.mk (EpochMultiviewImplementation.pp0 evp.pp0)
    Function_.identity
    EpochMultiviewImplementation.context EpochMultiviewImplementation.interface
  let epp := ProgramBuilder.fold1 (ProgramBuilder.Tree1.mk epx epe)

  let corep := RSMCore.leaf (Env := Env) (LazySig := LazySig)
  let lmce := ProgramBuilderSum2Example.fold2
      (ProgramBuilderSum2Example.Tree2.mk (ProgramBuilderSum2Example.fold2
        (ProgramBuilderSum2Example.Tree2.mk lp corep)) epp)

  let xcp :=
      ExecutorImplementation.leaf (Env := Env) (LazySig := LazySig) A init0
  let fep := FrontendImplementation.leaf (Env := Env) (LazySig := LazySig)
  (fep, lmce, xcp)

theorem treeBuild_eq_orig {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) :
    treeBuild (Env := Env) (LazySig := LazySig) A init0 =
      let lv := leaves (Env := Env) (LazySig := LazySig) A init0
      ProgramBuilder.build
        (RSMRootFused.orig lv.1 lv.2.1 lv.2.2
            (RSMImplementation.wellformed A.opcodec) init0 A.opcodec
            A.rcodec) := by
  simp only [treeBuild, leaves, EphemeralBroadcastImplementation.edgeFast_eq,
    LogImplementation.fold1Fast_eq]
  rw [RSMCore.passLeaf_eq]
  rfl

def ppGate {V : Type} : Option (RSMImplementation.Message2
      (Nat × JoinProgram3.U3 PreprepareImplementation.Message V V)) →
    RSMRootFused.MemoKey
  | some (.second (.first (.first (.first (_, (_, .preprepare (.proposal pay))))))) =>
    some pay
  | _ => none

def buildImpl {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) :
    Program Env LazySig A.Machine A.Operation A.Result × QueryHandler LazySig
      A.Machine A.Operation A.Result :=
  let lv := leaves (Env := Env) (LazySig := LazySig) A init0
  ProgramBuilder.build
    (RSMRootFused.fusedL lv.1 lv.2.1 lv.2.2
        (RSMImplementation.wellformed A.opcodec) init0 A.opcodec A.rcodec
        ppGate)

theorem leaves_mc {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) :
    ∀ codec n inp, ∃ (c : Codec.Bytes RSMCore.Message),
      ((leaves (Env := Env) (LazySig := LazySig) A init0).2.1.iface codec n
          inp).first.second =
        (RSMCore.leaf (Env := Env) (LazySig := LazySig)).iface c n.1.2 inp :=
  fun _ _ _ => ⟨_, rfl⟩

theorem leaves_x {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) :
    ∀ cd nx (i i' : ProgramQuery.Input LazySig),
      (leaves (Env := Env) (LazySig := LazySig) A init0).2.2.iface cd nx i =
        (leaves (Env := Env) (LazySig := LazySig) A init0).2.2.iface cd nx i' :=
  fun _ _ _ _ => rfl

theorem treeBuild_eq_impl : @treeBuild = @buildImpl := by
  funext Env LazySig A _ _ init0
  rw [treeBuild_eq_orig]
  simp only [buildImpl, RSMRootFused.fusedL_eq _ _ _ _ _ _ _ _ (leaves_mc A init0)
    (leaves_x A init0)]

def buildConstructor {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) :
    Initializer LazySig A.Machine A.Result :=
  (treeBuild (Env := Env) (LazySig := LazySig) A init0).1.init

def buildHandler {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) :
    Handler Env LazySig A.Machine A.Operation A.Result :=
  (treeBuild (Env := Env) (LazySig := LazySig) A init0).1.handle

def buildQueries {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) :
    QueryHandler LazySig A.Machine A.Operation A.Result :=
  (treeBuild (Env := Env) (LazySig := LazySig) A init0).2

theorem slotPre {Env LazySig : Type} (p : EphemeralBroadcastAPI.Parameters)
    (n : (PreprepareImplementation.Node × EphemeralVoteImplementation.Node
      LazySig) × EphemeralVoteImplementation.Node LazySig) :
    (LogReaders.roundK (Env := Env) (LazySig := LazySig)).leaf.empty p n =
        true → (n.1.1.send.isNone && n.1.1.recv.isNone) = true := by
  intro h
  simp only [LogReaders.roundK, LogReaders.roundLeaf, ProgramBuilder.fold1,
    ProgramBuilderSum3.fold3, ProgramBuilderSum3.empty3, Bool.and_eq_true] at h
  obtain ⟨⟨h1, -⟩, -⟩ := h
  simp only [PreprepareImplementation.leaf, PreprepareImplementation.empty,
    beq_iff_eq] at h1
  rw [h1]
  rfl

theorem logPre {MPP PP N E M C L Q PP' C' Q' : Type} [DecidableEq MPP]
    [DecidableEq N] (t : ProgramBuilder.TreeNat MPP PP N E M C L Q)
    (e : ProgramBuilder.Edge (Nat × M) MPP PP' (JoinProgram.MapContext Nat C)
      (ProgramBuilder.NatQuery Q) C' Q')
    (p : PP') (n : JoinProgram.MapNode MPP Nat N) :
    (ProgramBuilder.fold1 ⟨ProgramBuilder.foldNat t, e⟩).empty p n = true →
      (n.knode.size == 0) = true := by
  intro h
  simp only [ProgramBuilder.fold1, ProgramBuilder.foldNat, beq_iff_eq] at h
  rw [h]
  simp only [Dafny.Map.size, Dafny.Map.empty, beq_iff_eq, Finset.card_eq_zero]
  exact Finmap.keys_empty

abbrev EbpNode (LazySig : Type) :=
  (PreprepareImplementation.Node × EphemeralVoteImplementation.Node LazySig) ×
    EphemeralVoteImplementation.Node LazySig

abbrev ebpK (Env LazySig : Type) :=
  QueryShare.fold1K (QueryShare.fold3K
    (PreprepareImplementation.leaf (Env := Env) (LazySig := LazySig))
    (EphemeralVoteImplementation.leaf (Env := Env) (LazySig := LazySig))
    (EphemeralVoteImplementation.leaf (Env := Env) (LazySig := LazySig)))
    EphemeralBroadcastImplementation.edgeFast

def epochsStill {LazySig : Type} (Env : Type) (p : @& SlotMultiviewAPI.Parameters) :
    @& List (Σ _ : Nat, EbpNode LazySig) → Bool
  | [] => true
  | e :: t => !(e.2.1.1.send.isNone && e.2.1.1.recv.isNone &&
        (ebpK Env LazySig).leaf.empty (SlotMultiviewImplementation.pp e.1 p)
          e.2) && epochsStill Env p t

theorem allNat_toMap {V : Type} (p : Nat → V → Bool) (m : Dafny.DescMap Nat V) :
    QueryShare.allNat p m.toMap = m.entries.all (fun e => p e.1 e.2) := rfl

theorem size_toMap_eq_zero {V : Type} (m : Dafny.DescMap Nat V) :
    (m.toMap.size == 0) = m.entries.isEmpty := by
  rw [Dafny.Map.size_eq_impl]
  show (m.entries.length == 0) = m.entries.isEmpty
  cases m.entries <;> rfl

theorem epochsStill_all {Env LazySig : Type} (p : SlotMultiviewAPI.Parameters)
    (l : List (Σ _ : Nat, EbpNode LazySig)) :
    epochsStill Env p l = l.all (fun e =>
      !(e.2.1.1.send.isNone && e.2.1.1.recv.isNone &&
        (ebpK Env LazySig).leaf.empty (SlotMultiviewImplementation.pp e.1 p)
          e.2)) := by
  induction l with
  | nil => rfl
  | cons e t ih => simp only [epochsStill, List.all_cons, ih]

theorem epochsStill_eq {Env LazySig : Type} (p : SlotMultiviewAPI.Parameters)
    (m : Dafny.DescMap Nat (EbpNode LazySig)) :
    epochsStill Env p m.entries = QueryShare.allNat (fun k' e =>
      !(e.1.1.send.isNone && e.1.1.recv.isNone &&
        (ebpK Env LazySig).leaf.empty (SlotMultiviewImplementation.pp k' p) e))
      m.toMap := by
  rw [allNat_toMap, epochsStill_all]

def keepSlot {Env LazySig : Type} (_mp : LogAPI.Parameters)
    (mc : JoinProgram.MapContext Nat SlotMultiviewAPI.Context) (k : Nat)
    (v : JoinProgram.MapNode SlotMultiviewAPI.Parameters Nat
        (EbpNode LazySig)) : Bool :=
  !(mc.kctx k).retire && !v.kmap.entries.isEmpty &&
    epochsStill Env v.params v.kmap.entries

theorem keepSlot_eq {Env LazySig : Type} (mp : LogAPI.Parameters)
    (mc : JoinProgram.MapContext Nat SlotMultiviewAPI.Context) (k : Nat)
    (v : JoinProgram.MapNode SlotMultiviewAPI.Parameters Nat
        (EbpNode LazySig)) : keepSlot (Env := Env) mp mc k v =
      (!(mc.kctx k).retire && !(v.knode.size == 0) && QueryShare.allNat
        (fun k' e => !(e.1.1.send.isNone && e.1.1.recv.isNone &&
          (ebpK Env LazySig).leaf.empty (SlotMultiviewImplementation.pp k'
            v.params) e)) v.knode) := by
  simp only [keepSlot, JoinProgram.MapNode.knode, size_toMap_eq_zero,
    epochsStill_eq]

theorem ebp_timeout {Env LazySig : Type} (q : SlotMultiviewImplementation.Query)
    (c : SlotMultiviewAPI.Context) (hc : c.retire = false) (k : Nat)
    (cd : Codec.Bytes (JoinProgram3.U3 PreprepareImplementation.Message
      EphemeralVoteImplementation.Message EphemeralVoteImplementation.Message))
    (e : EbpNode LazySig) (sys : Runtime.Procedures Env LazySig) (env : Env)
    (tm : Runtime.Time) : (ebpK Env LazySig).leaf.handle cd e
      ⟨sys, env, SlotMultiviewImplementation.contextMap q c k, .timeout tm⟩ =
      (e, env) := by
  simp only [ebpK, QueryShare.fold1K, QueryShare.fold3K, ProgramBuilder.fold1,
    RestrictProgram.handle, RestrictProgram.input,
    ProgramQuery.instantiateContext,
      EphemeralBroadcastImplementation.edgeFast_eq,
    EphemeralBroadcastImplementation.edge,
      EphemeralBroadcastImplementation.context,
    Runtime.Input.atNodes,
    ProgramBuilderSum3.fold3, ProgramBuilderSum3.handle3,
    ProgramBuilderSum3.eventFor,
    EphemeralBroadcastImplementation.preprepareContext,
    EphemeralBroadcastImplementation.prepareContext,
    EphemeralBroadcastImplementation.commitContext,
    SlotMultiviewImplementation.contextMap,
    SlotMultiviewImplementation.retireImpl, hc,
    PreprepareImplementation.leaf, PreprepareImplementation.handle,
    PreprepareImplementation.handleHelper,
    PreprepareImplementation.handleActive,
    EphemeralVoteImplementation.leaf, EphemeralVoteImplementation.handle,
    EphemeralVoteImplementation.handleHelper,
    EphemeralVoteImplementation.handleActive, Bool.false_eq_true, ite_false]

theorem pp_inert {Env LazySig : Type}
    (cd : Codec.Bytes PreprepareImplementation.Message)
    (n : PreprepareImplementation.Node) (c : PreprepareAPI.Context)
    (sys : Runtime.Procedures Env LazySig) (env : Env) (tm : Runtime.Time) :
    (PreprepareImplementation.handle cd n ⟨sys, env, c, .timeout tm⟩).2 =
      env := by
  simp only [PreprepareImplementation.handle,
    PreprepareImplementation.handleHelper]
  split
  · rfl
  · rfl

theorem ev_inert {Env LazySig : Type}
    (cd : Codec.Bytes EphemeralVoteImplementation.Message)
    (n : EphemeralVoteImplementation.Node LazySig)
    (c : EphemeralVoteAPI.Context)
    (sys : Runtime.Procedures Env LazySig) (env : Env) (tm : Runtime.Time) :
    (EphemeralVoteImplementation.handle cd n ⟨sys, env, c, .timeout tm⟩).2 =
      env := by
  simp only [EphemeralVoteImplementation.handle,
    EphemeralVoteImplementation.handleHelper]
  split
  · rfl
  · rfl

theorem ebp_inert {Env LazySig : Type}
    (cd : Codec.Bytes (JoinProgram3.U3 PreprepareImplementation.Message
      EphemeralVoteImplementation.Message EphemeralVoteImplementation.Message))
    (e : EbpNode LazySig) (c : EphemeralBroadcastAPI.Context)
    (sys : Runtime.Procedures Env LazySig) (env : Env) (tm : Runtime.Time) :
    ((ebpK Env LazySig).leaf.handle cd e ⟨sys, env, c, .timeout tm⟩).2 =
      env := by
  simp only [ebpK, QueryShare.fold1K, QueryShare.fold3K, ProgramBuilder.fold1,
    RestrictProgram.handle, RestrictProgram.input,
    ProgramBuilderSum3.fold3, ProgramBuilderSum3.handle3,
    ProgramBuilderSum3.eventFor, PreprepareImplementation.leaf,
    EphemeralVoteImplementation.leaf]
  rw [ev_inert, ev_inert, pp_inert]

theorem smp_inert {Env LazySig : Type}
    (cd : Codec.Bytes (Nat × JoinProgram3.U3 PreprepareImplementation.Message
      EphemeralVoteImplementation.Message EphemeralVoteImplementation.Message))
    (v : JoinProgram.MapNode SlotMultiviewAPI.Parameters Nat (EbpNode LazySig))
    (c : SlotMultiviewAPI.Context)
    (sys : Runtime.Procedures Env LazySig) (env : Env) (tm : Runtime.Time) :
    let smx := QueryShare.foldNatPK (ebpK Env LazySig)
      (SlotMultiviewImplementation.pp0 (ebpK Env LazySig).leaf.pp0)
      SlotMultiviewImplementation.pp
      (fun n => n.1.1.send.isNone && n.1.1.recv.isNone)
      (slotPre (Env := Env) (LazySig := LazySig))
    let sme := ProgramBuilder.Edge.mk
      (SlotMultiviewImplementation.pp0 (ebpK Env LazySig).leaf.pp0)
      Function_.identity
      SlotMultiviewImplementation.context
        SlotMultiviewImplementation.interfaceRaw
    let smp := QueryShare.fold1K smx sme
    (smp.leaf.handle cd v ⟨sys, env, c, .timeout tm⟩).2 = env := by
  intro smx sme smp
  show ((ProgramBuilder.foldNat ⟨_, SlotMultiviewImplementation.pp,
        (ebpK Env LazySig).leaf⟩).handle cd v _).2 = env
  rw [QueryShare.foldNat_timeout_map _ cd v _ tm rfl
    (fun k e _ => ebp_inert _ e _ sys env tm)]
  rfl

theorem keepSlot_ok {Env LazySig : Type} (mp : LogAPI.Parameters)
    (mc : JoinProgram.MapContext Nat SlotMultiviewAPI.Context) (k : Nat)
    (v : JoinProgram.MapNode SlotMultiviewAPI.Parameters Nat (EbpNode LazySig))
    (h : keepSlot (Env := Env) mp mc k v = true) :
    let smx := QueryShare.foldNatPK (ebpK Env LazySig)
      (SlotMultiviewImplementation.pp0 (ebpK Env LazySig).leaf.pp0)
      SlotMultiviewImplementation.pp
      (fun n => n.1.1.send.isNone && n.1.1.recv.isNone)
      (slotPre (Env := Env) (LazySig := LazySig))
    let sme := ProgramBuilder.Edge.mk
      (SlotMultiviewImplementation.pp0 (ebpK Env LazySig).leaf.pp0)
      Function_.identity
      SlotMultiviewImplementation.context
        SlotMultiviewImplementation.interfaceRaw
    let smp := QueryShare.fold1K smx sme
    (∀ cd sys env tm, smp.leaf.handle cd v ⟨sys, env, mc.kctx k,
        .timeout tm⟩ = (v, env)) ∧
      smp.leaf.empty (LogImplementation.pp k mp) v = false := by
  intro smx sme smp
  rw [keepSlot_eq] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hr, hs⟩, hp⟩ := h
  refine ⟨fun cd sys env tm => ?_, ?_⟩
  · show (ProgramBuilder.foldNat ⟨_, SlotMultiviewImplementation.pp,
        (ebpK Env LazySig).leaf⟩).handle cd v _ = (v, env)
    apply QueryShare.foldNat_timeout_none _ cd v _ tm rfl
    intro k' e he
    refine ⟨fun cd' env' => ebp_timeout _ _ hr k' cd' e sys env' tm, ?_⟩
    have hk := QueryShare.allNat_get _ _ hp k' e he
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff] at hk
    cases he' : (ebpK Env LazySig).leaf.empty
        (SlotMultiviewImplementation.pp k' v.params) e with
    | false => rfl
    | true =>
      have hpre := slotPre (Env := Env) (LazySig := LazySig) _ e he'
      simp only [Bool.and_eq_true] at hpre
      rcases hk with (hk | hk) | hk
      · simp [hpre.1] at hk
      · simp [hpre.2] at hk
      · exact absurd he' (by simp [hk])
  · cases he : smp.leaf.empty (LogImplementation.pp k mp) v with
    | false => rfl
    | true =>
      have := logPre _ sme (LogImplementation.pp k mp) v he
      rw [this] at hs
      exact absurd hs (by decide)

def epochParams (k' : Nat) (p : SlotMultiviewAPI.Parameters)
    (a : PreprepareAPI.Parameters) (b c : EphemeralVoteAPI.Parameters) : Bool :=
  a.dir == p.dir && a.leader0 == p.leader0 && a.id == p.id && a.view == k' &&
    b.dir == p.dir && b.id == p.id && b.view == k' &&
    c.dir == p.dir && c.id == p.id && c.view == k'

theorem epochParams_eq (k' : Nat) (p : SlotMultiviewAPI.Parameters)
    (a : PreprepareAPI.Parameters) (b c : EphemeralVoteAPI.Parameters)
    (h : epochParams k' p a b c = true) :
    ((a, b), c) = EphemeralBroadcastImplementation.pp
      (SlotMultiviewImplementation.pp k' p) := by
  obtain ⟨⟨al, av⟩, as, ai⟩ := a
  obtain ⟨⟨bv⟩, bs, bi⟩ := b
  obtain ⟨⟨cv⟩, cs, ci⟩ := c
  obtain ⟨⟨pl⟩, ps, pi⟩ := p
  simp only [epochParams, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  rfl

def epochsAt {LazySig : Type} (p : @& SlotMultiviewAPI.Parameters) :
    @& List (Σ _ : Nat, EbpNode LazySig) → Bool
  | [] => true
  | e :: t => epochParams e.1 p e.2.1.1.params e.2.1.2.params e.2.2.params &&
      epochsAt p t

theorem epochsAt_eq {LazySig : Type} (p : SlotMultiviewAPI.Parameters)
    (m : Dafny.DescMap Nat (EbpNode LazySig)) :
    epochsAt p m.entries = QueryShare.allNat (fun k' (e : EbpNode LazySig) =>
      epochParams k' p e.1.1.params e.1.2.params e.2.params) m.toMap := by
  rw [allNat_toMap]
  induction m.entries with
  | nil => rfl
  | cons e t ih => simp only [epochsAt, List.all_cons, ih]

def dropSlot {Env LazySig : Type} (mp : LogAPI.Parameters)
    (mc : JoinProgram.MapContext Nat SlotMultiviewAPI.Context) (k : Nat)
    (v : JoinProgram.MapNode SlotMultiviewAPI.Parameters Nat
        (EbpNode LazySig)) : Bool :=
  decide (v.params = LogImplementation.pp k mp) &&
    epochsAt v.params v.kmap.entries && (mc.kctx k).retire

theorem ebp_retire {Env LazySig : Type} (q : SlotMultiviewImplementation.Query)
    (c : SlotMultiviewAPI.Context) (hc : c.retire = true) (k : Nat)
    (cd : Codec.Bytes (JoinProgram3.U3 PreprepareImplementation.Message
      EphemeralVoteImplementation.Message EphemeralVoteImplementation.Message))
    (e : EbpNode LazySig) (sys : Runtime.Procedures Env LazySig) (env : Env)
    (tm : Runtime.Time) : ((ebpK Env LazySig).leaf.handle cd e
      ⟨sys, env, SlotMultiviewImplementation.contextMap q c k, .timeout tm⟩).1 =
      ((PreprepareImplementation.init e.1.1.params,
        EphemeralVoteImplementation.init e.1.2.params),
        EphemeralVoteImplementation.init e.2.params) := by
  simp only [ebpK, QueryShare.fold1K, QueryShare.fold3K, ProgramBuilder.fold1,
    RestrictProgram.handle, RestrictProgram.input,
    ProgramQuery.instantiateContext,
      EphemeralBroadcastImplementation.edgeFast_eq,
    EphemeralBroadcastImplementation.edge,
      EphemeralBroadcastImplementation.context,
    Runtime.Input.atNodes,
    ProgramBuilderSum3.fold3, ProgramBuilderSum3.handle3,
    ProgramBuilderSum3.eventFor,
    EphemeralBroadcastImplementation.preprepareContext,
    EphemeralBroadcastImplementation.prepareContext,
    EphemeralBroadcastImplementation.commitContext,
    SlotMultiviewImplementation.contextMap,
    SlotMultiviewImplementation.retireImpl, hc,
    PreprepareImplementation.leaf, PreprepareImplementation.handle,
    PreprepareImplementation.handleHelper,
    EphemeralVoteImplementation.leaf, EphemeralVoteImplementation.handle,
    EphemeralVoteImplementation.handleHelper, ite_true]

theorem dropSlot_ok {Env LazySig : Type} (mp : LogAPI.Parameters)
    (mc : JoinProgram.MapContext Nat SlotMultiviewAPI.Context) (k : Nat)
    (v : JoinProgram.MapNode SlotMultiviewAPI.Parameters Nat (EbpNode LazySig))
    (h : dropSlot (Env := Env) mp mc k v = true) :
    let smx := QueryShare.foldNatPK (ebpK Env LazySig)
      (SlotMultiviewImplementation.pp0 (ebpK Env LazySig).leaf.pp0)
      SlotMultiviewImplementation.pp
      (fun n => n.1.1.send.isNone && n.1.1.recv.isNone)
      (slotPre (Env := Env) (LazySig := LazySig))
    let sme := ProgramBuilder.Edge.mk
      (SlotMultiviewImplementation.pp0 (ebpK Env LazySig).leaf.pp0)
      Function_.identity
      SlotMultiviewImplementation.context
        SlotMultiviewImplementation.interfaceRaw
    let smp := QueryShare.fold1K smx sme
    ∀ cd sys env tm, smp.leaf.empty (LogImplementation.pp k mp)
      (smp.leaf.handle cd v ⟨sys, env, mc.kctx k, .timeout tm⟩).1 = true := by
  intro smx sme smp cd sys env tm
  simp only [dropSlot, epochsAt_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hp, he⟩, hr⟩ := h
  show (ProgramBuilder.fold1 ⟨ProgramBuilder.foldNat ⟨_,
      SlotMultiviewImplementation.pp, (ebpK Env LazySig).leaf⟩, sme⟩).empty
      (LogImplementation.pp k mp)
      ((ProgramBuilder.foldNat ⟨_, SlotMultiviewImplementation.pp,
        (ebpK Env LazySig).leaf⟩).handle cd v _).1 = true
  rw [QueryShare.foldNat_timeout_map _ cd v _ tm rfl
    (fun k e _ => ebp_inert _ e _ sys env tm)]
  have hnone : ∀ m : Dafny.Map Nat (EbpNode LazySig),
      QueryShare.mapFilterNat (fun _ _ => none) m = Dafny.Map.empty := by
    intro m
    apply Dafny.Map.ext
    intro k'
    rw [QueryShare.get?_mapFilterNat]
    cases m.get? k' <;> rfl
  rw [QueryShare.mapFilterNat_congr _ (fun _ _ => none) v.knode ?side, hnone]
  · simp [ProgramBuilder.fold1, ProgramBuilder.foldNat, hp, sme,
      Function_.identity]
  · intro k' e hv
    have hpe := epochParams_eq _ _ _ _ _ (QueryShare.allNat_get _ _ he k' e hv)
    simp only [RestrictProgram.input, ProgramQuery.instantiateContext, sme,
      SlotMultiviewImplementation.context]
    rw [ebp_retire _ _ hr]
    have hE : (ebpK Env LazySig).leaf.empty
        (SlotMultiviewImplementation.pp k' v.params)
        ((PreprepareImplementation.init e.1.1.params,
          EphemeralVoteImplementation.init e.1.2.params),
          EphemeralVoteImplementation.init e.2.params) = true := by
      simp only [ebpK, QueryShare.fold1K, QueryShare.fold3K,
        ProgramBuilder.fold1,
        ProgramBuilderSum3.fold3, ProgramBuilderSum3.empty3,
        EphemeralBroadcastImplementation.edgeFast]
      rw [← hpe]
      simp [PreprepareImplementation.leaf, PreprepareImplementation.empty,
        EphemeralVoteImplementation.leaf, EphemeralVoteImplementation.empty]
    simp only [hE, ite_true]

abbrev smpK (Env LazySig : Type) :=
  QueryShare.fold1K (QueryShare.foldNatPK (ebpK Env LazySig)
      (SlotMultiviewImplementation.pp0 (ebpK Env LazySig).leaf.pp0)
      SlotMultiviewImplementation.pp
      (fun n => n.1.1.send.isNone && n.1.1.recv.isNone)
      (slotPre (Env := Env) (LazySig := LazySig)))
    (ProgramBuilder.Edge.mk
      (SlotMultiviewImplementation.pp0 (ebpK Env LazySig).leaf.pp0)
      Function_.identity
      SlotMultiviewImplementation.context
        SlotMultiviewImplementation.interfaceRaw)

def slotsStill {LazySig : Type} (Env : Type) (low : Nat) :
    @& List (Σ _ : Nat, JoinProgram.MapNode SlotMultiviewAPI.Parameters Nat
      (EbpNode LazySig)) → Bool
  | [] => true
  | e :: t => decide (low ≤ e.1) && !e.2.kmap.entries.isEmpty &&
      epochsStill Env e.2.params e.2.kmap.entries && slotsStill Env low t

def logStill {Env LazySig : Type} (ctx : LogAPI.Context)
    (n : JoinProgram.MapNode LogAPI.Parameters Nat
      (JoinProgram.MapNode SlotMultiviewAPI.Parameters Nat (EbpNode LazySig))) :
    Bool :=
  slotsStill Env ctx.low n.kmap.entries

theorem logStill_eq {Env LazySig : Type} (ctx : LogAPI.Context)
    (n : JoinProgram.MapNode LogAPI.Parameters Nat
      (JoinProgram.MapNode SlotMultiviewAPI.Parameters Nat (EbpNode LazySig))) :
    logStill (Env := Env) ctx n =
  QueryShare.allNat (fun k v => decide (ctx.low ≤ k) && !(v.knode.size == 0) &&
    QueryShare.allNat (fun k' e =>
      !(e.1.1.send.isNone && e.1.1.recv.isNone &&
        (ebpK Env LazySig).leaf.empty (SlotMultiviewImplementation.pp k'
          v.params) e)) v.knode) n.knode := by
  simp only [logStill, JoinProgram.MapNode.knode, allNat_toMap,
    size_toMap_eq_zero]
  induction n.kmap.entries with
  | nil => rfl
  | cons e t ih => simp only [slotsStill, List.all_cons, ih, epochsStill_all]

theorem logStill_ok {Env LazySig : Type} (ctx : LogAPI.Context)
    (n : JoinProgram.MapNode LogAPI.Parameters Nat
      (JoinProgram.MapNode SlotMultiviewAPI.Parameters Nat (EbpNode LazySig)))
    (h : logStill (Env := Env) ctx n = true)
    (cd : Codec.Bytes (Nat × (Nat × JoinProgram3.U3
      PreprepareImplementation.Message EphemeralVoteImplementation.Message
      EphemeralVoteImplementation.Message)))
    (sys : Runtime.Procedures Env LazySig) (env : Env) (tm : Runtime.Time) :
    (ProgramBuilder.fold1 ⟨ProgramBuilder.foldNat
        ⟨LogImplementation.pp0 (smpK Env LazySig).leaf.pp0,
          LogImplementation.pp, (smpK Env LazySig).leaf⟩,
      ProgramBuilder.Edge.mk (LogImplementation.pp0 (smpK Env LazySig).leaf.pp0)
        Function_.identity LogImplementation.context
        LogImplementation.interfaceRaw⟩).handle cd n
      ⟨sys, env, ctx, .timeout tm⟩ = (n, env) := by
  rw [logStill_eq] at h
  simp only [ProgramBuilder.fold1, RestrictProgram.handle]
  apply QueryShare.foldNat_timeout_none _ cd n _ tm rfl
  intro k v hv
  have hk := QueryShare.allNat_get _ _ h k v hv
  have hkeep : keepSlot (Env := Env) n.params
      (RestrictProgram.input (ProgramQuery.instantiateContext
        (ProgramBuilder.foldNat ⟨LogImplementation.pp0
          (smpK Env LazySig).leaf.pp0, LogImplementation.pp,
          (smpK Env LazySig).leaf⟩).iface LogImplementation.context) cd n
        ⟨sys, env, ctx, .timeout tm⟩).ctx k v = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨⟨hl, hs⟩, ha⟩ := hk
    rw [keepSlot_eq]
    simp only [RestrictProgram.input, ProgramQuery.instantiateContext,
      LogImplementation.context, LogImplementation.contextMap, hs, ha,
      Bool.and_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    exact hl
  obtain ⟨h1, h2⟩ := keepSlot_ok n.params _ k v hkeep
  exact ⟨fun cd' env' => h1 cd' _ env' tm, h2⟩

def leavesKHand {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) :=
  let ebp := LogReaders.roundK (Env := Env) (LazySig := LazySig)
  let smx := QueryShare.foldNatPK ebp
    (SlotMultiviewImplementation.pp0 ebp.leaf.pp0)
    SlotMultiviewImplementation.pp
    (fun n => n.1.1.send.isNone && n.1.1.recv.isNone)
    (slotPre (Env := Env) (LazySig := LazySig))
  let sme := ProgramBuilder.Edge.mk
    (SlotMultiviewImplementation.pp0 ebp.leaf.pp0) Function_.identity
    SlotMultiviewImplementation.context SlotMultiviewImplementation.interfaceRaw
  let smp := QueryShare.fold1LazyK smx sme
  let lx := QueryShare.foldNatTK smp (LogImplementation.pp0 smp.leaf.pp0)
    LogImplementation.pp (fun n => n.knode.size == 0) (logPre _ _)
    (fun cd v c sys env tm => smp_inert cd v c sys env tm)
    (keepSlot (Env := Env)) (fun mp mc k v h => keepSlot_ok mp mc k v h)
    (dropSlot (Env := Env)) (fun mp mc k v h => dropSlot_ok mp mc k v h)
  let le := ProgramBuilder.Edge.mk (LogImplementation.pp0 smp.leaf.pp0)
      Function_.identity LogImplementation.context
        LogImplementation.interfaceRaw
  let lp := QueryShare.withStill (QueryShare.fold1NoQLazyK lx le
    (fun _ evt ctx => LogImplementation.contextOf evt ctx) (fun _ _ _ _ => rfl))
    (logStill (Env := Env)) (fun c n h => logStill_ok c n h)
  let evp := EpochVoteImplementation.leaf (Env := Env) (LazySig := LazySig)
  let epx := QueryShare.foldNatK (QueryShare.ofLeaf evp)
    (EpochMultiviewImplementation.pp0 evp.pp0) EpochMultiviewImplementation.pp
  let epe := ProgramBuilder.Edge.mk (EpochMultiviewImplementation.pp0 evp.pp0)
    Function_.identity
    EpochMultiviewImplementation.context EpochMultiviewImplementation.interface
  let epp := QueryShare.fold1NoQLazyNatK
    ⟨EpochMultiviewImplementation.pp0 evp.pp0, EpochMultiviewImplementation.pp,
      evp⟩ epx rfl epe EpochMultiviewImplementation.contextIter
    (fun _ ctx => EpochMultiviewImplementation.contextKeys ctx)
    (fun _ evt _ ctx => EpochMultiviewImplementation.contextOf_split evt ctx)
  let corep := RSMCore.leaf (Env := Env) (LazySig := LazySig)
  let lmce := QueryShare.fold2K (QueryShare.fold2K lp
    (QueryShare.ofLeafLazy corep)) epp
  let xcp :=
      ExecutorImplementation.leaf (Env := Env) (LazySig := LazySig) A init0
  (lmce, xcp, lp, epx, epp)

attribute [cached_side] slotPre logPre smp_inert keepSlot_ok dropSlot_ok logStill_ok

derive_cached leavesK from leaves
  hints [
    ebp := LogReaders.roundK,
    smx := QueryShare.foldNatPK ebp _ _
      (fun n => n.1.1.send.isNone && n.1.1.recv.isNone) ?_,
    sme := ProgramBuilder.Edge.mk
      (SlotMultiviewImplementation.pp0 ebp.leaf.pp0) Function_.identity
      SlotMultiviewImplementation.context SlotMultiviewImplementation.interfaceRaw,
    smp := «lazy»,
    lx := QueryShare.foldNatTK smp _ _ (fun n => n.knode.size == 0) ?_ ?_
      (keepSlot (Env := Env)) ?_ (dropSlot (Env := Env)) ?_,
    lp := QueryShare.withStill (QueryShare.fold1NoQLazyK lx
      (ProgramBuilder.Edge.mk (LogImplementation.pp0 smp.leaf.pp0)
        Function_.identity LogImplementation.context
        LogImplementation.interfaceRaw)
      (fun _ evt ctx => LogImplementation.contextOf evt ctx) (fun _ _ _ _ => rfl))
      (logStill (Env := Env)) ?_,
    epp := QueryShare.fold1NoQLazyNatK
      ⟨EpochMultiviewImplementation.pp0 evp.pp0, EpochMultiviewImplementation.pp,
        evp⟩ epx ?_ epe EpochMultiviewImplementation.contextIter
      (fun _ ctx => EpochMultiviewImplementation.contextKeys ctx)
      (fun _ evt _ ctx => EpochMultiviewImplementation.contextOf_split evt ctx),
    corep := «lazy»
  ]
  query lmce readers [
    lp := LogReaders.logQ using fun c n i => by
      dsimp only [lp, QueryShare.withStill, QueryShare.fold1NoQLazyK]
      exact LogReaders.logQ_eqC ebp.leaf.init ebp.leaf.empty
        (fun n => n.1.1.send.isNone && n.1.1.recv.isNone) ebp.leaf.iface
        SlotMultiviewImplementation.pp sme (fun _ _ _ => rfl) smp.leaf.init
        smp.leaf.empty (fun n => n.knode.size == 0) smp.leaf.iface
        LogImplementation.pp _ (by exact rfl) (by exact rfl) _
        (fun _ _ _ => rfl) _ c n i,
    epp := fun k => EpochMultiviewImplementation.interfaceV k.cd k.evt
        (epx.c.qOf k.k) (EpochMultiviewImplementation.votedAt k.n) using
      fun c n i => EpochMultiviewImplementation.interfaceV_eq _ _ _ _
        ((EpochMultiviewImplementation.votedAt_eq c n i).symm.trans
          (congrArg EpochMultiviewImplementation.voted (epx.ok.iface c n i)).symm)
  ]
  staged lmce
  positional lmce opening [lp]
  returning (lmce, xcp, lp, epx, epp)

theorem leavesK_eq_hand {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) :
    leavesK (Env := Env) (LazySig := LazySig) A init0 = leavesKHand A init0 := rfl

theorem leavesK_leaf {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) :
    (leavesK (Env := Env) (LazySig := LazySig) A init0).1.leaf =
        (leaves (Env := Env) (LazySig := LazySig) A init0).2.1 ∧
      (leavesK (Env := Env) (LazySig := LazySig) A init0).2.1 =
        (leaves (Env := Env) (LazySig := LazySig) A init0).2.2 :=
  ⟨rfl, rfl⟩

abbrev KidsK (Kl Ke Ml Me L : Type) :=
  QueryShare.K2 (QueryShare.K2 Kl
        (QueryShare.KL RSMCore.Message RSMCore.Node L) Ml
        RSMCore.Message) Ke
      (JoinProgram2Sum.U2 Ml RSMCore.Message) Me

@[inline]
def kidsQuery {PPl NL PPe NE NE' E Ml Cl Me Ce L Kl Ke : Type}
    (lp : QueryShare.LeafK PPl NL E Ml Cl L LogAPI.Query Kl)
    (epx : QueryShare.LeafK PPe NE E (Nat × Me) Ce L
      EpochMultiviewImplementation.Query Ke)
    (vF : QueryShare.K1L Ke (Nat × Me) NE' → Nat → Bool)
    (lQ : Kl → LogAPI.Query)
    (k : KidsK Kl (QueryShare.K1L Ke (Nat × Me) NE') Ml (Nat × Me) L) :
    ReplicatedLogServiceAPI.QueryJ :=
  { first := { first := lQ k.k1.k1,
               second := (RSMCore.leaf (Env := E) (LazySig := L)).iface
                 k.k1.k2.c k.k1.k2.n k.k1.k2.i },
    second := EpochMultiviewImplementation.interfaceV k.k2.cd
      k.k2.evt (epx.c.qOf k.k2.k) (vF k.k2) }

@[inline]
def coreCodecsI (cd : Codec.Bytes RSMCore.Message) (evt : Event) :
    Codec.Bytes LogManagerAPI.Message × Codec.Bytes CoreReqAPI.Message :=
  match evt with
  | .message msg _ =>
    let u := cd.dec msg
    (SumCodec2.spec1 cd msg (match u with | some (.first v) => some v | _ => none),
      SumCodec2.spec2 cd msg (match u with | some (.second v) => some v | _ => none))
  | _ => (SumCodec2.codec1 cd, SumCodec2.codec2 cd)

@[inline]
def coreQueryI {E L : Type} (cd : Codec.Bytes RSMCore.Message) (n : RSMCore.Node)
    (i : ProgramQuery.Input L) :
    JoinProgram2Sum.X2 LogManagerAPI.Query CoreReqAPI.Query :=
  let cs := coreCodecsI cd i.evt
  { first := LogManagerImplementation.interface cs.1 n.1 i,
    second := CoreReqImplementation.interfaceD cs.2 n.2 i }

theorem coreQueryI_eq {E L : Type} (cd : Codec.Bytes RSMCore.Message)
    (n : RSMCore.Node) (i : ProgramQuery.Input L) :
    coreQueryI (E := E) cd n i =
      (RSMCore.leaf (Env := E) (LazySig := L)).iface cd n i := by
  show _ = ProgramBuilderSum2.interface2
    (LogManagerImplementation.interface (LazySig := L))
    (CoreReqImplementation.interfaceD (LazySig := L)) cd n i
  rw [ProgramBuilderSum2.interface2_eq_impl]
  obtain ⟨sys, evt⟩ := i
  cases evt with
  | message msg sigs =>
    simp only [coreQueryI, coreCodecsI, ProgramBuilderSum2.interface2Impl]
    rcases cd.dec msg with _ | (v | v) <;> rfl
  | _ => rfl

@[inline]
def kidsQueryImpl {PPl NL PPe NE NE' E Ml Cl Me Ce L Kl Ke : Type}
    (_lp : QueryShare.LeafK PPl NL E Ml Cl L LogAPI.Query Kl)
    (epx : QueryShare.LeafK PPe NE E (Nat × Me) Ce L
      EpochMultiviewImplementation.Query Ke)
    (vF : QueryShare.K1L Ke (Nat × Me) NE' → Nat → Bool)
    (lQ : Kl → LogAPI.Query)
    (k : KidsK Kl (QueryShare.K1L Ke (Nat × Me) NE') Ml (Nat × Me) L) :
    ReplicatedLogServiceAPI.QueryJ :=
  { first := { first := lQ k.k1.k1,
               second := coreQueryI (E := E) k.k1.k2.c k.k1.k2.n k.k1.k2.i },
    second := EpochMultiviewImplementation.interfaceV k.k2.cd
      k.k2.evt (epx.c.qOf k.k2.k) (vF k.k2) }

@[csimp] theorem kidsQuery_eq_impl : @kidsQuery = @kidsQueryImpl := by
  funext PPl NL PPe NE NE' E Ml Cl Me Ce L Kl Ke lp epx vF lQ k
  simp only [kidsQuery, kidsQueryImpl, coreQueryI_eq]

@[inline]
def kidsHandle {Env LazySig PPl NL PPe NE Ml Cl Me Ce Kl Ke : Type}
    (lp : QueryShare.LeafK PPl NL Env Ml Cl LazySig LogAPI.Query Kl)
    (epp : QueryShare.LeafK PPe NE Env Me Ce LazySig EpochMultiviewAPI.Query
      Ke) :=
  (QueryShare.fold2C (QueryShare.fold2C lp.c
    (QueryShare.ofLeafLazy (RSMCore.leaf (Env := Env)
      (LazySig := LazySig))).c) epp.c).h

@[noinline]
def kidsHandleSlow {Env LazySig PPl NL PPe NE Ml Cl Me Ce Kl Ke : Type}
    (lp : QueryShare.LeafK PPl NL Env Ml Cl LazySig LogAPI.Query Kl)
    (epp : QueryShare.LeafK PPe NE Env Me Ce LazySig EpochMultiviewAPI.Query
      Ke) :=
  kidsHandle lp epp

@[inline]
def hotKids {M K1 K2 Ke Me : Type}
    (cd : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M))
    (k : QueryShare.K2 (QueryShare.K2 K1 K2 (SeqNum × M)
          RSMCore.Message) Ke
        (JoinProgram2Sum.U2 (SeqNum × M) RSMCore.Message) Me)
    (evt : Event) : Bool :=
  match evt with
  | .message msg _ =>
    match cd.dec msg, k.c1.dec msg with
    | some (.first _), some (.first _) => true
    | _, _ => false
  | _ => false

abbrev KidsNode (NL NE : Type) :=
  (NL × RSMCore.Node) × NE

abbrev KidsCtx (Ce : Type) :=
  JoinProgram2Sum.X2 (JoinProgram2Sum.X2 LogAPI.Context
    (JoinProgram2Sum.X2 LogManagerAPI.Context CoreReqAPI.Context)) Ce

@[inline]
def kidsHot {Env LazySig PPl NL PPe NE M Ce Kl Ke : Type}
    (lp : QueryShare.LeafK PPl NL Env (SeqNum × M) LogAPI.Context LazySig
      LogAPI.Query Kl)
    (epp : QueryShare.LeafK PPe NE Env (Nat × EpochVoteAPI.Message)
      Ce LazySig EpochMultiviewAPI.Query Ke)
    (n : KidsNode NL NE)
    (inp : Runtime.Input Env (KidsCtx Ce) LazySig)
    (k : KidsK Kl Ke (SeqNum × M) (Nat × EpochVoteAPI.Message)
      LazySig) :
    KidsNode NL NE × Env :=
  let ra := lp.c.h k.k1.c1 n.1.1
    ⟨inp.sys, inp.env, inp.ctx.first.first, inp.evt⟩ (some k.k1.k1)
  let rb := (RSMCore.leaf (Env := Env) (LazySig := LazySig)).handle k.k1.c2 n.1.2
    ⟨inp.sys, ra.2, inp.ctx.first.second, .interrupt⟩
  let r2 := epp.c.h k.c2 n.2
    ⟨inp.sys, rb.2, inp.ctx.second, .interrupt⟩ none
  (((ra.1, rb.1), r2.1), r2.2)

theorem kidsHandle_hot {Env LazySig PPl NL PPe NE M Ce Kl Ke : Type}
    (lp : QueryShare.LeafK PPl NL Env (SeqNum × M) LogAPI.Context LazySig
      LogAPI.Query Kl)
    (epp : QueryShare.LeafK PPe NE Env (Nat × EpochVoteAPI.Message)
      Ce LazySig EpochMultiviewAPI.Query Ke)
    (cd : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M))
    (n : KidsNode NL NE)
    (inp : Runtime.Input Env (KidsCtx Ce) LazySig)
    (k : KidsK Kl Ke (SeqNum × M) (Nat × EpochVoteAPI.Message)
      LazySig)
    (h : hotKids cd k inp.evt = true) :
    kidsHandle lp epp cd n inp (some k) = kidsHot lp epp n inp k := by
  obtain ⟨sys, env, ctx, evt⟩ := inp
  cases evt with
  | message msg sigs =>
    simp only [hotKids] at h
    cases h1 : cd.dec msg with
    | none => simp [h1] at h
    | some u =>
      cases u with
      | second _ => simp [h1] at h
      | first v =>
        cases h2 : k.c1.dec msg with
        | none => simp [h1, h2] at h
        | some u2 =>
          cases u2 with
          | second _ => simp [h1, h2] at h
          | first v2 =>
            simp only [kidsHandle, kidsHot, QueryShare.fold2C,
              QueryShare.go2, h1, h2, QueryShare.ofLeafLazy]
  | interrupt => simp [hotKids] at h
  | timeout t => simp [hotKids] at h

@[inline]
def kidsHotL {Env LazySig PPl NL PPe NE M Ce Kl Ke : Type}
    (lp : QueryShare.LeafK PPl NL Env (SeqNum × M) LogAPI.Context LazySig
      LogAPI.Query Kl)
    (epp : QueryShare.LeafK PPe NE Env (Nat × EpochVoteAPI.Message)
      Ce LazySig EpochMultiviewAPI.Query Ke)
    (n : KidsNode NL NE)
    (inp : Runtime.Input Env (KidsCtx Ce) LazySig)
    (k : KidsK Kl Ke (SeqNum × M) (Nat × EpochVoteAPI.Message)
      LazySig)
    (ledger : ExecutionLedger.Ledger) :
    KidsNode NL NE × Env :=
  let ra := lp.c.h k.k1.c1 n.1.1
    ⟨inp.sys, inp.env, inp.ctx.first.first, inp.evt⟩ (some k.k1.k1)
  let rb := RSMCore.handleIL k.k1.c2 n.1.2
    ⟨inp.sys, ra.2, inp.ctx.first.second, .interrupt⟩ ledger
  let r2 := epp.c.h k.c2 n.2
    ⟨inp.sys, rb.2, inp.ctx.second, .interrupt⟩ none
  (((ra.1, rb.1), r2.1), r2.2)

@[inline]
def kidsIntL {Env LazySig PPl NL PPe NE M Ce Kl Ke : Type}
    (lp : QueryShare.LeafK PPl NL Env (SeqNum × M) LogAPI.Context LazySig
      LogAPI.Query Kl)
    (epp : QueryShare.LeafK PPe NE Env (Nat × EpochVoteAPI.Message)
      Ce LazySig EpochMultiviewAPI.Query Ke)
    (n : KidsNode NL NE)
    (inp : Runtime.Input Env (KidsCtx Ce) LazySig)
    (k : KidsK Kl Ke (SeqNum × M) (Nat × EpochVoteAPI.Message)
      LazySig)
    (ledger : ExecutionLedger.Ledger) :
    KidsNode NL NE × Env :=
  let ra := lp.c.h k.k1.c1 n.1.1
    ⟨inp.sys, inp.env, inp.ctx.first.first, .interrupt⟩ (some k.k1.k1)
  let rb := RSMCore.handleIL k.k1.c2 n.1.2
    ⟨inp.sys, ra.2, inp.ctx.first.second, .interrupt⟩ ledger
  let r2 := epp.c.h k.c2 n.2
    ⟨inp.sys, rb.2, inp.ctx.second, .interrupt⟩ (some k.k2)
  (((ra.1, rb.1), r2.1), r2.2)

theorem kidsHot_L {Env LazySig PPl NL PPe NE M Ce Kl Ke : Type}
    (lp : QueryShare.LeafK PPl NL Env (SeqNum × M) LogAPI.Context LazySig
      LogAPI.Query Kl)
    (epp : QueryShare.LeafK PPe NE Env (Nat × EpochVoteAPI.Message)
      Ce LazySig EpochMultiviewAPI.Query Ke)
    (n : KidsNode NL NE)
    (inp : Runtime.Input Env (KidsCtx Ce) LazySig)
    (k : KidsK Kl Ke (SeqNum × M) (Nat × EpochVoteAPI.Message)
      LazySig) :
    kidsHot lp epp n inp k = kidsHotL lp epp n inp k
      (ExecutionLedger.step inp.ctx.first.second.first.wellformed
        n.1.2.1.params.issuers n.1.2.1.params.period n.1.2.1.ledger
        (inp.ctx.first.second.first.record)
        (inp.ctx.first.second.first.run)).1 :=
  rfl

@[inline]
def hotLedger (ctx : LogManagerAPI.Context)
    (n : RSMCore.Node)
    (r : Option (ExecutionLedger.Ledger × List ExecutionLedger.Command ×
      List ExecutionLedger.Key)) : ExecutionLedger.Ledger :=
  match r with
  | some r => r.1
  | none => (ExecutionLedger.step ctx.wellformed n.1.params.issuers n.1.params.period
      n.1.ledger (ctx.record) (ctx.run)).1

theorem hotLedger_of (ctx : LogManagerAPI.Context)
    (n : RSMCore.Node)
    (r : Option (ExecutionLedger.Ledger × List ExecutionLedger.Command ×
      List ExecutionLedger.Key))
    (h : ∀ x, r = some x → x.1 = (ExecutionLedger.step ctx.wellformed
      n.1.params.issuers n.1.params.period n.1.ledger (ctx.record)
        (ctx.run)).1) :
    hotLedger ctx n r =
      (ExecutionLedger.step ctx.wellformed n.1.params.issuers n.1.params.period
        n.1.ledger (ctx.record) (ctx.run)).1 := by
  cases r with
  | none => rfl
  | some x => exact h x rfl

def isMsg (e : Event) : Bool :=
  match e with
  | .message .. => true
  | _ => false

theorem hotKids_msg {M K1 K2 Ke Me : Type}
    (cd : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M))
    (k : QueryShare.K2 (QueryShare.K2 K1 K2 (SeqNum × M)
          RSMCore.Message) Ke
        (JoinProgram2Sum.U2 (SeqNum × M) RSMCore.Message) Me)
    (e : Event) (h : hotKids cd k e = true) : isMsg e = true := by
  cases e with
  | message msg sigs => rfl
  | interrupt => simp [hotKids] at h
  | timeout t => simp [hotKids] at h

theorem ctxRunS {M : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M))
    (evt : Event) (qJ : ReplicatedLogServiceAPI.QueryJ)
    (qy : ReplicatedLogServiceImplementation.Query3)
    (ctx : ReplicatedLogServiceAPI.Context) (d : ExecutionLedger.Decision)
    (u : LogAPI.UnsealQ) (p : EpochMultiviewAPI.CheckPayloadAtQ)
    (e : EpochMultiviewAPI.CheckEpochQ) (w : LogAPI.CheckEpochQ)
    (m : LogAPI.MergeQ) :
    (RSMRootFused.splitJ codec evt qJ
      (ReplicatedLogServiceImplementation.contextHelperWithS wf codec evt qy ctx
        d u p e w m)).first.second.first.run = isMsg evt := by
  cases evt <;> rfl

@[noinline]
def sameEventR (run : Bool) (evt : Event) : Bool :=
  match evt with
  | .message .. => run
  | _ => true

theorem sameEventR_eq {M : Type}
    (codec : Codec.Bytes (RSMImplementation.Message2 M)) (evt : Event) :
    sameEventR (RSMImplementation.logMessage codec evt) evt =
      RSMRootFused.sameEvent codec evt := by
  cases evt <;> rfl

theorem eventFor_ne_timeout {M1 M2 : Type}
    (d : Codec.Decoder (JoinProgram2Sum.U2 M1 M2) Codec.BytesT) (tag : Nat)
    (evt : Event) (h : ∀ t, evt ≠ .timeout t) (t : Time) :
    ProgramBuilderSum2Example.eventFor d tag evt ≠ .timeout t := by
  cases evt with
  | timeout s => exact absurd rfl (h s)
  | interrupt => simp [ProgramBuilderSum2Example.eventFor]
  | message m sg =>
    simp only [ProgramBuilderSum2Example.eventFor]
    split
    · split <;> simp
    · simp

def xcTail {Env LazySig NX Machine Operation Result M : Type}
    (xcp : RSMRootFused.XCLeaf NX Env LazySig Machine Result)
    (xs : NX → ExecutorAPI.Install → List ExecutorAPI.Command → NX) (opcodec : Codec.Bytes Operation)
    (codec : Codec.Bytes (RSMImplementation.Message2 M)) (evt : Event)
    (run : Bool) (c2 : Codec.Bytes ExecutorAPI.Message) (nx : NX)
    (sys : Runtime.Procedures Env LazySig) (env : Env)
    (ictx : ReplicationServiceAPI.Context Operation)
    (q2 : RSMRootFused.Query2F Result) : NX × Env :=
  if run then
    let inst := q2.second.first.install q2.first.checkRequest
    (xs nx inst (q2.second.first.delivered q2.first.checkRequest), env)
  else
    xcp.handle c2 nx
        { sys := sys, env := env,
          ctx := (RSMRootFused.contextS opcodec codec evt q2
            ictx).second.second,
          evt := ProgramBuilderSum2Example.eventFor
            (SumCodec2Example.codec2 codec).dec 2
            (ProgramBuilderSum2Example.eventFor codec.dec 2 evt) }

def xcTailD {Env LazySig NX Machine Operation Result M : Type}
    (xcp : RSMRootFused.XCLeaf NX Env LazySig Machine Result)
    (opcodec : Codec.Bytes Operation)
    (codec : Codec.Bytes (RSMImplementation.Message2 M)) (evt : Event)
    (c2 : Codec.Bytes ExecutorAPI.Message)
    (sys : Runtime.Procedures Env LazySig) (env : Env)
    (ictx : ReplicationServiceAPI.Context Operation)
    (q2 : RSMRootFused.Query2F Result)
    (xd : Sum (NX × NX × List (ExecutorAPI.Key × Runtime.Message)) NX) :
    NX × Env :=
  match xd with
  | .inl r => (r.2.1, env)
  | .inr nx =>
    xcp.handle c2 nx
        { sys := sys, env := env,
          ctx := (RSMRootFused.contextS opcodec codec evt q2
            ictx).second.second,
          evt := ProgramBuilderSum2Example.eventFor
            (SumCodec2Example.codec2 codec).dec 2
            (ProgramBuilderSum2Example.eventFor codec.dec 2 evt) }

theorem xcTail_eq {Env LazySig NX Machine Operation Result M : Type}
    (xcp : RSMRootFused.XCLeaf NX Env LazySig Machine Result)
    (xs : NX → ExecutorAPI.Install → List ExecutorAPI.Command → NX)
    (hx : ∀ c n (inp : Runtime.Input Env ExecutorAPI.Context LazySig),
      (∀ t, inp.evt ≠ .timeout t) →
        xcp.handle c n inp = (xs n (inp.ctx.install ()) (inp.ctx.cmds ()),
          inp.env)) (opcodec : Codec.Bytes Operation)
    (codec : Codec.Bytes (RSMImplementation.Message2 M)) (evt : Event)
    (c2 : Codec.Bytes ExecutorAPI.Message) (nx : NX)
    (sys : Runtime.Procedures Env LazySig) (env : Env)
    (ictx : ReplicationServiceAPI.Context Operation)
    (q2 : RSMRootFused.Query2F Result) :
    xcTail xcp xs opcodec codec evt (RSMImplementation.logMessage codec evt) c2
        nx sys env ictx q2 =
      xcp.handle c2 nx
          { sys := sys, env := env,
            ctx := (RSMRootFused.contextS opcodec codec evt q2
              ictx).second.second,
            evt := ProgramBuilderSum2Example.eventFor
              (SumCodec2Example.codec2 codec).dec 2
              (ProgramBuilderSum2Example.eventFor codec.dec 2 evt) } := by
  unfold xcTail
  split
  · next hrun =>
    have hne : ∀ t, ProgramBuilderSum2Example.eventFor
        (SumCodec2Example.codec2 codec).dec 2
        (ProgramBuilderSum2Example.eventFor codec.dec 2 evt) ≠
        .timeout t := by
      refine eventFor_ne_timeout _ _ _ (eventFor_ne_timeout _ _ _ ?_)
      intro t ht
      subst ht
      simp [RSMImplementation.logMessage] at hrun
    rw [hx _ _ _ hne]
    simp only [RSMRootFused.contextS, ReplicaImplementation.cmds,
      ReplicaImplementation.install, hrun, ↓reduceIte]
  · rfl

def fusedStepC {Env LazySig PPl NL PPe NE PPe' NE' Ce Kl Ke M NX Machine
      Operation Result : Type}
    (lp : QueryShare.LeafK PPl NL Env (SeqNum × M) LogAPI.Context LazySig
      LogAPI.Query Kl)
    (epx : QueryShare.LeafK PPe NE Env (Nat × EpochVoteAPI.Message)
      Ce LazySig EpochMultiviewImplementation.Query Ke)
    (epp : QueryShare.LeafK PPe' NE' Env
      (Nat × EpochVoteAPI.Message) EpochMultiviewAPI.Context LazySig
      EpochMultiviewAPI.Query
      (QueryShare.K1L Ke (Nat × EpochVoteAPI.Message) NE'))
    (fep : RSMRootFused.FELeaf FrontendImplementation.Node Env LazySig)
    (lK : RSMRootFused.LSLeafK (KidsNode NL NE') Env M LazySig
      (KidsK Kl (QueryShare.K1L Ke (Nat × EpochVoteAPI.Message) NE')
        (SeqNum × M) (Nat × EpochVoteAPI.Message) LazySig))
    (xcp : RSMRootFused.XCLeaf NX Env LazySig Machine Result)
    (vF : QueryShare.K1L Ke (Nat × EpochVoteAPI.Message) NE' →
      Nat → Bool) (lQ : Kl → LogAPI.Query)
    (wf : Runtime.Message → Bool) (opcodec : Codec.Bytes Operation)
    (gate : Option (RSMImplementation.Message2 M) → RSMRootFused.MemoKey)
    (eF : Codec.Encoder FrontendAPI.Message Codec.BytesT)
    (eR : Codec.Encoder (JoinProgram2Sum.U2
      (ReplicatedLogServiceAPI.Message3 M)
      ExecutorAPI.Message) Codec.BytesT)
    (e1 : Codec.Encoder (ReplicatedLogServiceAPI.Message3 M)
      Codec.BytesT)
    (e2 : Codec.Encoder ExecutorAPI.Message Codec.BytesT)
    (rcodec : Codec.Bytes Result) (F : Finset PublicKey)
    (codec : Codec.Bytes (RSMImplementation.Message2 M))
    (node : FrontendImplementation.Node × (KidsNode NL NE' × NX))
    (input : Runtime.Input Env (ReplicationServiceAPI.Context Operation)
      LazySig) :
    ((FrontendImplementation.Node × (KidsNode NL NE' × NX)) × Env) ×
      ReplicationServiceAPI.Query Operation Result :=
  let evt0 := input.evt
  let input := RSMRootFused.memoSys node.2.1.1.2.1.params.dir
    (RSMRootFused.gateOf gate codec input.evt) input
  let evt := input.evt
  let sysq : ProgramQuery.Cryptography LazySig :=
    { sign := input.sys.sign, verify := input.sys.verify, hash := input.sys.hash }
  let sysS := ZeroExtensionProgram.filterSys F input.sys
  let sysqS : ProgramQuery.Cryptography _ :=
    { sign := sysS.sign, verify := sysS.verify, hash := sysS.hash }
  let cF := RSMRootFused.proj1E eF codec evt
  let cR := RSMRootFused.proj2E eR codec evt
  let c1 := RSMRootFused.proj1E e1 cR evt
  let c2 := RSMRootFused.proj2E e2 cR evt
  let evF := ProgramBuilderSum2Example.eventFor codec.dec 1 evt
  let evR := ProgramBuilderSum2Example.eventFor codec.dec 2 evt
  let ev1 := ProgramBuilderSum2Example.eventFor cR.dec 1 evR
  let ev2 := ProgramBuilderSum2Example.eventFor cR.dec 2 evR
  let qF := fep.iface cF node.1 { sys := sysq, evt := evt }
  let chk := qF.checkRequest
  let kL := lK.c.q c1 node.2.1 { sys := sysqS, evt := evt }
  let qL := kidsQuery lp epx vF lQ kL
  let qV := ReplicatedLogServiceImplementation.viewQuery c1 evt qL
  let qX := xcp.iface c2 node.2.2 { sys := sysqS, evt := evt }
  let sU := ReplicatedLogServiceImplementation.unseal_ chk
  let sP := ReplicatedLogServiceImplementation.checkSummary qV.first.first
    qV.first.second
  let sE := qV.second.checkEpoch sP
  let sW := ReplicatedLogServiceImplementation.checkWithin sE
    qV.first.second.checkCheckpoint
  let sM := ReplicatedLogServiceImplementation.mergeWithin qV.second.merge
    (qV.first.second.window ())
  let d := ReplicatedLogServiceImplementation.stepDecisionS c1 evt qV sU sW sM
  let rL := RSMRootFused.ledgerAt wf node.2.1.1.2 d evt0
  let qP := RSMRootFused.pinLedgerR wf rL qV d
  let q2 : RSMRootFused.Query2F Result :=
    { first := qF,
      second := { first := RSMRootFused.lsQuery wf c1 evt qP d, second := qX } }
  let ctxR := RSMRootFused.contextS opcodec codec evt q2 input.ctx
  let rF := fep.handle cF node.1
    { sys := input.sys, env := input.env, ctx := ctxR.first, evt := evF }
  let r1 :=
    if RSMRootFused.sameEvent codec evt then
      if hotKids c1 kL ev1 then
        let ctxL := RSMRootFused.splitJ c1 ev1 qL
          (ReplicatedLogServiceImplementation.contextHelperWithS wf c1
            ev1 qP ctxR.second.first d sU sP sE sW sM)
        kidsHotL lp epp node.2.1 ⟨sysS, rF.2, ctxL, ev1⟩ kL
          (hotLedger ctxL.first.second.first node.2.1.1.2 rL)
      else
        kidsHandleSlow lp epp c1 node.2.1 ⟨sysS, rF.2,
          RSMRootFused.splitJ c1 ev1 qL
            (ReplicatedLogServiceImplementation.contextHelperWith wf c1 ev1 qP
              ctxR.second.first d), ev1⟩ (some kL)
    else
      let k1 := lK.c.q c1 node.2.1 { sys := sysqS, evt := ev1 }
      let q1 := lK.c.qOf k1
      let v1 := ReplicatedLogServiceImplementation.viewQuery c1 ev1 q1
      lK.c.h c1 node.2.1 ⟨sysS, rF.2, RSMRootFused.splitJ c1 ev1 q1
        (ReplicatedLogServiceImplementation.contextHelperWith wf c1 ev1 v1
          ctxR.second.first (ReplicatedLogServiceImplementation.stepDecision c1
            ev1 v1 chk)), ev1⟩ (some k1)
  let r2 := xcp.handle c2 node.2.2
    { sys := sysS, env := r1.2, ctx := ctxR.second.second, evt := ev2 }
  (((rF.1, (r1.1, r2.1)), r2.2), RSMImplementation.interface rcodec codec evt ⟨q2.first, some (ReplicaImplementation.interface
    (SumCodec2Example.codec2 codec) evt q2.second)⟩)

def fusedStepX {Env LazySig PPl NL PPe NE PPe' NE' Ce Kl Ke M NX Machine
      Operation Result : Type}
    (lp : QueryShare.LeafK PPl NL Env (SeqNum × M) LogAPI.Context LazySig
      LogAPI.Query Kl)
    (epx : QueryShare.LeafK PPe NE Env (Nat × EpochVoteAPI.Message)
      Ce LazySig EpochMultiviewImplementation.Query Ke)
    (epp : QueryShare.LeafK PPe' NE' Env
      (Nat × EpochVoteAPI.Message) EpochMultiviewAPI.Context LazySig
      EpochMultiviewAPI.Query
      (QueryShare.K1L Ke (Nat × EpochVoteAPI.Message) NE'))
    (fep : RSMRootFused.FELeaf FrontendImplementation.Node Env LazySig)
    (lK : RSMRootFused.LSLeafK (KidsNode NL NE') Env M LazySig
      (KidsK Kl (QueryShare.K1L Ke (Nat × EpochVoteAPI.Message) NE')
        (SeqNum × M) (Nat × EpochVoteAPI.Message) LazySig))
    (xcp : RSMRootFused.XCLeaf NX Env LazySig Machine Result)
    (xs : NX → ExecutorAPI.Install → List ExecutorAPI.Command →
      NX × NX × List (ExecutorAPI.Key × Runtime.Message))
    (xsnap : NX → Runtime.Message)
    (vF : QueryShare.K1L Ke (Nat × EpochVoteAPI.Message) NE' →
      Nat → Bool) (lQ : Kl → LogAPI.Query)
    (wf : Runtime.Message → Bool) (opcodec : Codec.Bytes Operation)
    (gate : Option (RSMImplementation.Message2 M) → RSMRootFused.MemoKey)
    (eF : Codec.Encoder FrontendAPI.Message Codec.BytesT)
    (eR : Codec.Encoder (JoinProgram2Sum.U2
      (ReplicatedLogServiceAPI.Message3 M)
      ExecutorAPI.Message) Codec.BytesT)
    (e1 : Codec.Encoder (ReplicatedLogServiceAPI.Message3 M)
      Codec.BytesT)
    (e2 : Codec.Encoder ExecutorAPI.Message Codec.BytesT)
    (rcodec : Codec.Bytes Result) (F : Finset PublicKey)
    (codec : Codec.Bytes (RSMImplementation.Message2 M))
    (node : FrontendImplementation.Node × (KidsNode NL NE' × NX))
    (input : Runtime.Input Env (ReplicationServiceAPI.Context Operation)
      LazySig) :
    ((FrontendImplementation.Node × (KidsNode NL NE' × NX)) × Env) ×
      ReplicationServiceAPI.Query Operation Result :=
  match node with
  | (nF, (nK, nX)) =>
  let input := RSMRootFused.memoSys nK.1.2.1.params.dir
    (RSMRootFused.gateOf gate codec input.evt) input
  let evt := input.evt
  let sysq : ProgramQuery.Cryptography LazySig :=
    { sign := input.sys.sign, verify := input.sys.verify, hash := input.sys.hash }
  let sysS := ZeroExtensionProgram.filterSys F input.sys
  let sysqS : ProgramQuery.Cryptography _ :=
    { sign := sysS.sign, verify := sysS.verify, hash := sysS.hash }
  let cF := RSMRootFused.proj1E eF codec evt
  let cR := RSMRootFused.proj2E eR codec evt
  let c1 := RSMRootFused.proj1E e1 cR evt
  let c2 := RSMRootFused.proj2E e2 cR evt
  let evF := ProgramBuilderSum2Example.eventFor codec.dec 1 evt
  let evR := ProgramBuilderSum2Example.eventFor codec.dec 2 evt
  let ev1 := ProgramBuilderSum2Example.eventFor cR.dec 1 evR
  let qF := fep.iface cF nF { sys := sysq, evt := evt }
  let chk := qF.checkRequest
  let kL := lK.c.q c1 nK { sys := sysqS, evt := ev1 }
  let qL := kidsQuery lp epx vF lQ kL
  let qV := ReplicatedLogServiceImplementation.viewQuery c1 ev1 qL
  let sU := ReplicatedLogServiceImplementation.unseal_ chk
  let sP := ReplicatedLogServiceImplementation.checkSummary qV.first.first
    qV.first.second
  let sE := qV.second.checkEpoch sP
  let sW := ReplicatedLogServiceImplementation.checkWithin sE
    qV.first.second.checkCheckpoint
  let sM := ReplicatedLogServiceImplementation.mergeWithin qV.second.merge
    (qV.first.second.window ())
  let d := ReplicatedLogServiceImplementation.stepDecisionS c1 ev1 qV sU sW sM
  let rL := RSMRootFused.ledgerAt wf nK.1.2 d ev1
  let qP := RSMRootFused.pinLedgerR wf rL qV d
  let run := RSMImplementation.logMessage codec evt
  let del := ReplicatedLogServiceImplementation.delivered wf qP.first.second
    (match ev1 with | .message .. => true | _ => false) d ()
  let inst : ExecutorAPI.Install := if run then
      ReplicatedLogServiceImplementation.installNowDS wf c1 ev1 qP d sP sE sU sW sM
    else none
  let xd : Sum (NX × NX × List (ExecutorAPI.Key × Runtime.Message)) NX :=
    if run then .inl (xs nX inst del) else .inr nX
  let qX : ExecutorAPI.Query Result := match xd with
    | .inl _ => ⟨fun _ _ => ByteArray.empty, fun _ _ => []⟩
    | .inr n0 => xcp.iface c2 n0 { sys := sysqS, evt := evt }
  let lq : ReplicatedLogServiceAPI.Query :=
    { delivered := fun _ => del, install := fun _ => inst,
      epoch := ReplicatedLogServiceImplementation.stepEpoch c1 ev1 qP }
  let q2 : RSMRootFused.Query2F Result :=
    { first := qF, second := { first := lq, second := qX } }
  let ctxF : FrontendAPI.Context :=
    { interrupt := RSMImplementation.issue opcodec evt input.ctx,
      results := fun _ => match xd with | .inl r => r.2.2 | .inr _ => [],
      epoch := lq.epoch }
  let ctxS : ReplicatedLogServiceAPI.Context :=
    { incoming := qF.ingress, readRequest := qF.readRequest,
      checkRequest := chk,
      snapshot := fun _ => match xd with
        | .inl r => xsnap r.1
        | .inr _ => ReplicaImplementation.snapshot lq qF.checkRequest qX run () }
  let rF := fep.handle cF nF
    { sys := input.sys, env := input.env, ctx := ctxF, evt := evF }
  let ctxL := RSMRootFused.splitJ c1 ev1 qL
    (ReplicatedLogServiceImplementation.contextHelperWithS wf c1
      ev1 qP ctxS d sU sP sE sW sM)
  let r1 :=
    if hotKids c1 kL ev1 then
      kidsHotL lp epp nK ⟨sysS, rF.2, ctxL, ev1⟩ kL
        (hotLedger ctxL.first.second.first nK.1.2 rL)
    else if (match ev1 with | .interrupt => true | _ => false) then
      kidsIntL lp epp nK ⟨sysS, rF.2, ctxL, ev1⟩ kL
        (hotLedger ctxL.first.second.first nK.1.2 rL)
    else
      kidsHandleSlow lp epp c1 nK ⟨sysS, rF.2, ctxL, ev1⟩ (some kL)
  let t := xcTailD xcp opcodec codec evt c2 sysS r1.2 input.ctx q2 xd
  (((rF.1, (r1.1, t.1)), t.2),
    { unused := qF.freshCounter,
      notifications := RSMImplementation.notifications qF rcodec
        (RSMImplementation.frontendMessage codec evt) })

theorem kidsHandle_int {Env LazySig PPl NL PPe NE M Ce Kl Ke : Type}
    (lp : QueryShare.LeafK PPl NL Env (SeqNum × M) LogAPI.Context LazySig
      LogAPI.Query Kl)
    (epp : QueryShare.LeafK PPe NE Env (Nat × EpochVoteAPI.Message)
      Ce LazySig EpochMultiviewAPI.Query Ke)
    (cd : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M))
    (n : KidsNode NL NE)
    (inp : Runtime.Input Env (KidsCtx Ce) LazySig)
    (k : KidsK Kl Ke (SeqNum × M) (Nat × EpochVoteAPI.Message)
      LazySig)
    (h : inp.evt = .interrupt) :
    kidsHandle lp epp cd n inp (some k) = kidsIntL lp epp n inp k
      (ExecutionLedger.step inp.ctx.first.second.first.wellformed
        n.1.2.1.params.issuers n.1.2.1.params.period n.1.2.1.ledger
        (inp.ctx.first.second.first.record)
        (inp.ctx.first.second.first.run)).1 := by
  obtain ⟨sys, env, ctx, evt⟩ := inp
  subst h
  simp only [kidsHandle, kidsIntL, QueryShare.fold2C, QueryShare.go2,
    QueryShare.ofLeafLazy]
  rw [RSMCore.handle_L _ _ _ rfl]

def memoSysS {E C L : Type} (dir : Runtime.Directory.Indexed)
    (gate : RSMRootFused.MemoKey)
    (input : Runtime.Input E C L) : Runtime.Procedures E L :=
  (RSMRootFused.memoSys dir gate input).sys

theorem memoSys_split {E C L : Type} (dir : Runtime.Directory.Indexed)
    (gate : RSMRootFused.MemoKey) (input : Runtime.Input E C L) :
    RSMRootFused.memoSys dir gate input =
      ⟨memoSysS dir gate input, input.env, input.ctx, input.evt⟩ := by
  obtain ⟨sys, env, ctx, evt⟩ := input
  rcases gate with _ | p <;> cases evt <;> rfl

theorem stepEpoch_undecoded {Env LazySig PPl NL PPe NE PPe' NE' Ce Kl Ke M : Type}
    (lp : QueryShare.LeafK PPl NL Env (SeqNum × M) LogAPI.Context LazySig
      LogAPI.Query Kl)
    (epx : QueryShare.LeafK PPe NE Env (Nat × EpochVoteAPI.Message)
      Ce LazySig EpochMultiviewImplementation.Query Ke)
    (epp : QueryShare.LeafK PPe' NE' Env
      (Nat × EpochVoteAPI.Message) EpochMultiviewAPI.Context LazySig
      EpochMultiviewAPI.Query
      (QueryShare.K1L Ke (Nat × EpochVoteAPI.Message) NE'))
    (lK : RSMRootFused.LSLeafK (KidsNode NL NE') Env M LazySig
      (KidsK Kl (QueryShare.K1L Ke (Nat × EpochVoteAPI.Message) NE')
        (SeqNum × M) (Nat × EpochVoteAPI.Message) LazySig))
    (vF : QueryShare.K1L Ke (Nat × EpochVoteAPI.Message) NE' →
      Nat → Bool) (lQ : Kl → LogAPI.Query)
    (wf : Runtime.Message → Bool)
    (hLq : lK.c.q = (QueryShare.fold2C (QueryShare.fold2C lp.c
      (QueryShare.ofLeafLazy (RSMCore.leaf (Env := Env)
        (LazySig := LazySig))).c) epp.c).q)
    (hep : ∀ cd n i, (epp.c.q cd n i).cd = cd ∧ (epp.c.q cd n i).evt = i.evt)
    (c1 : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M))
    (n : KidsNode NL NE') (sys : ProgramQuery.Cryptography LazySig)
    (evt : Event) (hd : ∀ msg sigs, evt = .message msg sigs → c1.dec msg = none)
    (r : Option (ExecutionLedger.Ledger × List ExecutionLedger.Command ×
      List ExecutionLedger.Key)) (d : ExecutionLedger.Decision) :
    ReplicatedLogServiceImplementation.stepEpoch c1 evt
        (RSMRootFused.pinLedgerR wf r
          (ReplicatedLogServiceImplementation.viewQuery c1 evt
            (kidsQuery lp epx vF lQ
              (lK.c.q c1 n { sys := sys, evt := evt }))) d) =
      CoreReqImplementation.epoch n.1.2.2.core := by
  funext u
  rw [hLq]
  have hc : ∀ cd n i, (epp.c.q cd n i).cd = cd := fun cd n i => (hep cd n i).1
  have he : ∀ cd n i, (epp.c.q cd n i).evt = i.evt := fun cd n i =>
    (hep cd n i).2
  cases evt with
  | message msg sigs =>
    have hs : ProgramBuilder.sameBytes msg msg = true :=
      (ProgramBuilder.sameBytes_iff msg msg).2 rfl
    simp only [ReplicatedLogServiceImplementation.stepEpoch,
      ReplicatedLogServiceImplementation.adopting,
      ReplicatedLogServiceImplementation.learnedCert,
      ReplicatedLogServiceImplementation.clientMessage, QueryShare.fold2C,
      QueryShare.mk2, kidsQuery, EpochMultiviewImplementation.interfaceV,
      EpochMultiviewImplementation.nowCertificateImpl,
      EpochMultiviewImplementation.nowCertificateHelper, hd msg sigs rfl, hc, he,
      RSMRootFused.pinLedgerR, ReplicatedLogServiceImplementation.viewQuery]
    simp only [SumCodec2.spec2, hs, ↓reduceIte, Option.isSome_none,
      Bool.false_and, Bool.false_eq_true]
    rfl
  | interrupt =>
    simp only [ReplicatedLogServiceImplementation.stepEpoch,
      ReplicatedLogServiceImplementation.adopting,
      ReplicatedLogServiceImplementation.learnedCert,
      ReplicatedLogServiceImplementation.clientMessage, QueryShare.fold2C,
      QueryShare.mk2, kidsQuery, EpochMultiviewImplementation.interfaceV,
      EpochMultiviewImplementation.nowCertificateImpl,
      EpochMultiviewImplementation.nowCertificateHelper, hc, he,
      RSMRootFused.pinLedgerR, ReplicatedLogServiceImplementation.viewQuery,
      Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rfl
  | timeout t =>
    simp only [ReplicatedLogServiceImplementation.stepEpoch,
      ReplicatedLogServiceImplementation.adopting,
      ReplicatedLogServiceImplementation.learnedCert,
      ReplicatedLogServiceImplementation.clientMessage, QueryShare.fold2C,
      QueryShare.mk2, kidsQuery, EpochMultiviewImplementation.interfaceV,
      EpochMultiviewImplementation.nowCertificateImpl,
      EpochMultiviewImplementation.nowCertificateHelper, hc, he,
      RSMRootFused.pinLedgerR, ReplicatedLogServiceImplementation.viewQuery,
      Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rfl

theorem installNowDS_pin {M : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M)) (evt : Event)
    (qV : ReplicatedLogServiceImplementation.Query3)
    (r : Option (ExecutionLedger.Ledger × List ExecutionLedger.Command ×
      List ExecutionLedger.Key)) (d : ExecutionLedger.Decision)
    (chk : ReplicatedLogServiceAPI.CheckQ) :
    ReplicatedLogServiceImplementation.installNowDS wf codec evt
        (RSMRootFused.pinLedgerR wf r qV d) d
        (ReplicatedLogServiceImplementation.checkSummary qV.first.first
          qV.first.second)
        (qV.second.checkEpoch (ReplicatedLogServiceImplementation.checkSummary
          qV.first.first qV.first.second))
        (ReplicatedLogServiceImplementation.unseal_ chk)
        (ReplicatedLogServiceImplementation.checkWithin
          (qV.second.checkEpoch (ReplicatedLogServiceImplementation.checkSummary
            qV.first.first qV.first.second)) qV.first.second.checkCheckpoint)
        (ReplicatedLogServiceImplementation.mergeWithin qV.second.merge
          (qV.first.second.window ())) =
      ReplicatedLogServiceImplementation.installNowD wf codec evt
        (RSMRootFused.pinLedgerR wf r qV d) d chk := by
  cases evt <;> rfl

theorem snapshot_run {Result : Type} (ls : ReplicatedLogServiceAPI.Query)
    (chk : ReplicatedLogServiceAPI.CheckQ) (xc : ExecutorAPI.Query Result) :
    ReplicaImplementation.snapshot ls chk xc true =
      fun _ => xc.snapshotAfter none (ls.delivered chk) := rfl

theorem fusedStepX_eq {Env LazySig PPl NL PPe NE PPe' NE' Ce Kl Ke M NX Machine
      Operation Result : Type}
    (lp : QueryShare.LeafK PPl NL Env (SeqNum × M) LogAPI.Context LazySig
      LogAPI.Query Kl)
    (epx : QueryShare.LeafK PPe NE Env (Nat × EpochVoteAPI.Message)
      Ce LazySig EpochMultiviewImplementation.Query Ke)
    (epp : QueryShare.LeafK PPe' NE' Env
      (Nat × EpochVoteAPI.Message) EpochMultiviewAPI.Context LazySig
      EpochMultiviewAPI.Query
      (QueryShare.K1L Ke (Nat × EpochVoteAPI.Message) NE'))
    (fep : RSMRootFused.FELeaf FrontendImplementation.Node Env LazySig)
    (lK : RSMRootFused.LSLeafK (KidsNode NL NE') Env M LazySig
      (KidsK Kl (QueryShare.K1L Ke (Nat × EpochVoteAPI.Message) NE')
        (SeqNum × M) (Nat × EpochVoteAPI.Message) LazySig))
    (xcp : RSMRootFused.XCLeaf NX Env LazySig Machine Result)
    (xs : NX → ExecutorAPI.Install → List ExecutorAPI.Command →
      NX × NX × List (ExecutorAPI.Key × Runtime.Message))
    (xsnap : NX → Runtime.Message)
    (hx : ∀ c n (inp : Runtime.Input Env ExecutorAPI.Context LazySig),
      (∀ t, inp.evt ≠ .timeout t) →
        xcp.handle c n inp = ((xs n (inp.ctx.install ()) (inp.ctx.cmds ())).2.1,
          inp.env))
    (xq : NX → ExecutorAPI.Query Result)
    (hq : ∀ c n i, xcp.iface c n i = xq n)
    (hr : ∀ n, (xq n).allResults = fun inst cmds => (xs n inst cmds).2.2)
    (hs : ∀ n inst cmds, xsnap (xs n inst cmds).1 = (xq n).snapshotAfter none cmds)
    (hLq : lK.c.q = (QueryShare.fold2C (QueryShare.fold2C lp.c
      (QueryShare.ofLeafLazy (RSMCore.leaf (Env := Env)
        (LazySig := LazySig))).c) epp.c).q)
    (hLh : lK.c.h = kidsHandle lp epp)
    (hep : ∀ cd n i, (epp.c.q cd n i).cd = cd ∧ (epp.c.q cd n i).evt = i.evt)
    (vF : QueryShare.K1L Ke (Nat × EpochVoteAPI.Message) NE' →
      Nat → Bool) (lQ : Kl → LogAPI.Query)
    (wf : Runtime.Message → Bool) (opcodec : Codec.Bytes Operation)
    (gate : Option (RSMImplementation.Message2 M) → RSMRootFused.MemoKey)
    (eF : Codec.Encoder FrontendAPI.Message Codec.BytesT)
    (eR : Codec.Encoder (JoinProgram2Sum.U2
      (ReplicatedLogServiceAPI.Message3 M)
      ExecutorAPI.Message) Codec.BytesT)
    (e1 : Codec.Encoder (ReplicatedLogServiceAPI.Message3 M)
      Codec.BytesT)
    (e2 : Codec.Encoder ExecutorAPI.Message Codec.BytesT)
    (rcodec : Codec.Bytes Result) (F : Finset PublicKey)
    (codec : Codec.Bytes (RSMImplementation.Message2 M))
    (node : FrontendImplementation.Node × (KidsNode NL NE' × NX))
    (input : Runtime.Input Env (ReplicationServiceAPI.Context Operation)
      LazySig)
    (hkq : ∀ cd n i, kidsQuery lp epx vF lQ (lK.c.q cd n i) =
      lK.c.qOf (lK.c.q cd n i))
    (heR : eR = SumCodec2.encode2 codec.enc) :
    fusedStepX lp epx epp fep lK xcp xs xsnap vF lQ wf opcodec gate eF eR e1 e2 rcodec
        F codec node input =
      fusedStepC lp epx epp fep lK xcp vF lQ wf opcodec gate eF eR e1 e2 rcodec F codec
        node input := by
  subst heR
  have hc : ∀ evt, (RSMRootFused.proj2E (SumCodec2.encode2 codec.enc) codec
      evt).dec = (SumCodec2Example.codec2 codec).dec := fun evt => by
    rw [RSMRootFused.proj2E_eq, RSMRootFused.proj2_eq]
  obtain ⟨sys, env, ctx, evt⟩ := input
  obtain ⟨nF, nK, nX⟩ := node
  unfold fusedStepX fusedStepC
  dsimp -zeta only
  rw [memoSys_split]
  dsimp -zeta only
  cases evt with
  | timeout t => rfl
  | interrupt =>
    simp only [kidsHandleSlow]
    rw [kidsHandle_int _ _ _ _ _ _ rfl]
    rfl
  | message msg sigs =>
    by_cases hlog : RSMImplementation.logMessage codec (.message msg sigs) = true
    · have hev : ProgramBuilderSum2Example.eventFor
          (RSMRootFused.proj2E (SumCodec2.encode2 codec.enc) codec
            (.message msg sigs)).dec 1
          (ProgramBuilderSum2Example.eventFor codec.dec 2 (.message msg sigs)) =
          .message msg sigs := by
        rw [hc]; exact RSMRootFused.sameEvent_spec codec _ hlog
      dsimp only
      rw [hev]
      simp only [hlog, RSMRootFused.sameEvent, ↓reduceIte, xcTailD,
        RSMRootFused.contextS, ReplicaImplementation.results, hq, hr, hs,
        snapshot_run]
      rw [hx]
      · rfl
      · exact eventFor_ne_timeout _ _ _ (eventFor_ne_timeout _ _ _
          (fun t ht => Event.noConfusion ht))
    ·
      have hlog' : RSMImplementation.logMessage codec (.message msg sigs) = false :=
        by simpa using hlog
      have hev : ProgramBuilderSum2Example.eventFor
          (RSMRootFused.proj2E (SumCodec2.encode2 codec.enc) codec
            (.message msg sigs)).dec 1
          (ProgramBuilderSum2Example.eventFor codec.dec 2 (.message msg sigs)) =
          .interrupt := by
        rw [hc]
        simp only [RSMImplementation.logMessage] at hlog'
        simp only [ProgramBuilderSum2Example.eventFor, SumCodec2Example.codec2,
          SumCodec2.codec2, SumCodec2.decode2]
        cases hcd : codec.dec msg with
        | none => rfl
        | some v =>
          rw [hcd] at hlog'
          rcases v with v | (w | x) <;> simp_all [ProgramBuilderSum2.tagOf]
      have hs : ProgramBuilder.sameBytes msg msg = true :=
        (ProgramBuilder.sameBytes_iff msg msg).2 rfl
      have hd1 : (RSMRootFused.proj1E e1 (RSMRootFused.proj2E
          (SumCodec2.encode2 codec.enc) codec (.message msg sigs))
          (.message msg sigs)).dec msg = none := by
        simp only [RSMImplementation.logMessage] at hlog'
        simp only [RSMRootFused.proj1E, RSMRootFused.proj2E, hs, ↓reduceIte,
          SumCodec2.decode1, SumCodec2.decode2]
        cases hcd : codec.dec msg with
        | none => rfl
        | some v =>
          rw [hcd] at hlog'
          rcases v with v | (w | x) <;> simp_all
      dsimp only
      rw [hev]
      simp only [hlog', RSMRootFused.sameEvent, Bool.false_eq_true, ↓reduceIte,
        xcTailD, RSMRootFused.contextS, ReplicaImplementation.results,
        RSMRootFused.lsQuery, hLh, ← hkq]
      rw [stepEpoch_undecoded lp epx epp lK vF lQ wf hLq hep _ _ _
          (.message msg sigs) (fun m s h => by
            injection h with h1 h2; subst h1; exact hd1),
        stepEpoch_undecoded lp epx epp lK vF lQ wf hLq hep _ _ _ .interrupt
          (fun m s h => Event.noConfusion h),
        kidsHandle_int _ _ _ _ _ _ rfl]
      simp only [hc]
      rfl

theorem fusedStepC_eq {Env LazySig PPl NL PPe NE PPe' NE' Ce Kl Ke M NX Machine
      Operation Result : Type}
    (lp : QueryShare.LeafK PPl NL Env (SeqNum × M) LogAPI.Context LazySig
      LogAPI.Query Kl)
    (epx : QueryShare.LeafK PPe NE Env (Nat × EpochVoteAPI.Message)
      Ce LazySig EpochMultiviewImplementation.Query Ke)
    (epp : QueryShare.LeafK PPe' NE' Env
      (Nat × EpochVoteAPI.Message) EpochMultiviewAPI.Context LazySig
      EpochMultiviewAPI.Query
      (QueryShare.K1L Ke (Nat × EpochVoteAPI.Message) NE'))
    (fep : RSMRootFused.FELeaf FrontendImplementation.Node Env LazySig)
    (lK : RSMRootFused.LSLeafK (KidsNode NL NE') Env M LazySig
      (KidsK Kl (QueryShare.K1L Ke (Nat × EpochVoteAPI.Message) NE')
        (SeqNum × M) (Nat × EpochVoteAPI.Message) LazySig))
    (xcp : RSMRootFused.XCLeaf NX Env LazySig Machine Result)
    (vF : QueryShare.K1L Ke (Nat × EpochVoteAPI.Message) NE' →
      Nat → Bool) (lQ : Kl → LogAPI.Query)
    (wf : Runtime.Message → Bool) (opcodec : Codec.Bytes Operation)
    (gate : Option (RSMImplementation.Message2 M) → RSMRootFused.MemoKey)
    (rcodec : Codec.Bytes Result) (F : Finset PublicKey)
    (codec : Codec.Bytes (RSMImplementation.Message2 M))
    (node : FrontendImplementation.Node × (KidsNode NL NE' × NX))
    (input : Runtime.Input Env (ReplicationServiceAPI.Context Operation)
      LazySig)
    (eF : Codec.Encoder FrontendAPI.Message Codec.BytesT)
    (eR : Codec.Encoder (JoinProgram2Sum.U2
      (ReplicatedLogServiceAPI.Message3 M)
      ExecutorAPI.Message) Codec.BytesT)
    (e1 : Codec.Encoder (ReplicatedLogServiceAPI.Message3 M)
      Codec.BytesT)
    (e2 : Codec.Encoder ExecutorAPI.Message Codec.BytesT)
    (heF : eF = SumCodec2.encode1 codec.enc)
    (heR : eR = SumCodec2.encode2 codec.enc)
    (he1 : e1 = SumCodec2.encode1 (SumCodec2.encode2 codec.enc))
    (he2 : e2 = SumCodec2.encode2 (SumCodec2.encode2 codec.enc)) :
    fusedStepC lp epx epp fep lK xcp vF lQ wf opcodec gate eF eR e1 e2 rcodec F codec
        node input =
      RSMRootFused.fusedStepLK fep lK (kidsQuery lp epx vF lQ)
        (fun cd n inp ok => kidsHandle lp epp cd n inp ok) xcp wf opcodec gate
        rcodec F codec node input := by
  subst heF heR he1 he2
  unfold fusedStepC RSMRootFused.fusedStepLK RSMRootFused.fusedStepQPK
  simp only [kidsHandleSlow, RSMRootFused.pinLedgerE_R,
    RSMRootFused.projR1E_eq, RSMRootFused.projR2E_eq, RSMRootFused.proj1E_eq,
    RSMRootFused.proj2E_eq]
  split_ifs with hs hh
  · rw [kidsHandle_hot lp epp _ _ _ _ hh, kidsHot_L, hotLedger_of]
    · rfl
    intro x hx
    simp only [RSMRootFused.ledgerAt] at hx
    split at hx
    · cases hx
      rw [ctxRunS, hotKids_msg _ _ _ hh]
      rfl
    · cases hx
  · rfl
  · rfl

structure StepBox (Env LazySig Machine Operation Result : Type) where
  fn : Node LazySig Machine Result →
    Runtime.Input Env (ReplicationServiceAPI.Context Operation) LazySig →
      (Node LazySig Machine Result × Env) × ReplicationServiceAPI.Query
        Operation Result
  dummy : Nat

abbrev RootMsg := RSMImplementation.Message2 (Nat ×
  JoinProgram3.U3 PreprepareImplementation.Message
    EphemeralVoteImplementation.Message EphemeralVoteImplementation.Message)

def rootDecHand : DecAt.Dec RootMsg :=
  DecAt.fold2 FrontendImplementation.decodeMessageAt
    (DecAt.fold2 (DecAt.fold2 (DecAt.fold2
        (DecAt.nat (DecAt.nat (DecAt.fold3
          PreprepareImplementation.decodeMessageAt
          EphemeralVoteImplementation.decodeMessageAt
          EphemeralVoteImplementation.decodeMessageAt)))
        (DecAt.fold2 (DecAt.leaf LogManagerImplementation.leafCodec)
          (DecAt.leaf CoreReqImplementation.leafCodec)))
      (DecAt.nat (DecAt.leaf EpochVoteImplementation.messageCodec)))
    (DecAt.leaf ExecutorImplementation.messageCodec))

theorem voteAt_spec : DecAt.Spec EphemeralVoteImplementation.messageCodec
    EphemeralVoteImplementation.decodeMessageAt :=
  EphemeralVoteImplementation.decodeMessageAt_spec

theorem rootDecHand_spec {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) :
    DecAt.Spec (RSMRootFused.orig
      (FrontendImplementation.leaf (Env := Env) (LazySig := LazySig))
      (leavesK (Env := Env) (LazySig := LazySig) A init0).1.leaf
      (leavesK (Env := Env) (LazySig := LazySig) A init0).2.1
      (RSMImplementation.wellformed A.opcodec) init0 A.opcodec A.rcodec).codec
      rootDecHand :=
  DecAt.fold2_spec FrontendImplementation.decodeMessageAt_spec
    (DecAt.fold2_spec (DecAt.fold2_spec (DecAt.fold2_spec
        (DecAt.nat_spec (DecAt.nat_spec (DecAt.fold3_spec
          PreprepareImplementation.decodeMessageAt_spec voteAt_spec voteAt_spec)))
        (DecAt.fold2_spec (DecAt.leaf_spec _) (DecAt.leaf_spec _)))
      (DecAt.nat_spec (DecAt.leaf_spec _)))
    (DecAt.leaf_spec _))

def rootEncHand : DecAt.Enc RootMsg :=
  DecAt.fold2E FrontendImplementation.encodeMessageTo
    (DecAt.fold2E (DecAt.fold2E (DecAt.fold2E
        (DecAt.natE (DecAt.natE (DecAt.fold3E
          PreprepareImplementation.encodeMessageTo
          EphemeralVoteImplementation.encodeMessageTo
          EphemeralVoteImplementation.encodeMessageTo)))
        (DecAt.fold2E (DecAt.leafE LogManagerImplementation.leafCodec)
          (DecAt.leafE CoreReqImplementation.leafCodec)))
      (DecAt.natE (DecAt.leafE EpochVoteImplementation.messageCodec)))
    (DecAt.leafE ExecutorImplementation.messageCodec))

theorem voteTo_spec : DecAt.ESpec EphemeralVoteImplementation.messageCodec
    EphemeralVoteImplementation.encodeMessageTo :=
  EphemeralVoteImplementation.encodeMessageTo_spec

theorem rootEncHand_spec {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) :
    DecAt.ESpec (RSMRootFused.orig
      (FrontendImplementation.leaf (Env := Env) (LazySig := LazySig))
      (leavesK (Env := Env) (LazySig := LazySig) A init0).1.leaf
      (leavesK (Env := Env) (LazySig := LazySig) A init0).2.1
      (RSMImplementation.wellformed A.opcodec) init0 A.opcodec A.rcodec).codec
      rootEncHand :=
  DecAt.fold2E_spec FrontendImplementation.encodeMessageTo_spec
    (DecAt.fold2E_spec (DecAt.fold2E_spec (DecAt.fold2E_spec
        (DecAt.natE_spec (DecAt.natE_spec (DecAt.fold3E_spec
          PreprepareImplementation.encodeMessageTo_spec voteTo_spec voteTo_spec)))
        (DecAt.fold2E_spec (DecAt.leafE_spec _) (DecAt.leafE_spec _)))
      (DecAt.natE_spec (DecAt.leafE_spec _)))
    (DecAt.leafE_spec _))

@[decat_leaf] theorem frontAt_spec : DecAt.Spec FrontendImplementation.messageCodec
    FrontendImplementation.decodeMessageAt :=
  FrontendImplementation.decodeMessageAt_spec
@[decat_leaf] theorem frontTo_spec : DecAt.ESpec FrontendImplementation.messageCodec
    FrontendImplementation.encodeMessageTo :=
  FrontendImplementation.encodeMessageTo_spec
attribute [decat_leaf] voteAt_spec voteTo_spec
@[decat_leaf] theorem ppAt_spec : DecAt.Spec PreprepareImplementation.messageCodec
    PreprepareImplementation.decodeMessageAt :=
  PreprepareImplementation.decodeMessageAt_spec
@[decat_leaf] theorem ppTo_spec : DecAt.ESpec PreprepareImplementation.messageCodec
    PreprepareImplementation.encodeMessageTo :=
  PreprepareImplementation.encodeMessageTo_spec

def rootCodecSrc {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) :=
  (RSMRootFused.orig
      (FrontendImplementation.leaf (Env := Env) (LazySig := LazySig))
      (leavesK (Env := Env) (LazySig := LazySig) A init0).1.leaf
      (leavesK (Env := Env) (LazySig := LazySig) A init0).2.1
      (RSMImplementation.wellformed A.opcodec) init0 A.opcodec A.rcodec).codec

derive_codec rootCodec from rootCodecSrc positions

abbrev rootDec : DecAt.Dec RootMsg := rootCodec.dec
abbrev rootEnc : DecAt.Enc RootMsg := rootCodec.enc
theorem rootDec_spec {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) :
    DecAt.Spec (RSMRootFused.orig
      (FrontendImplementation.leaf (Env := Env) (LazySig := LazySig))
      (leavesK (Env := Env) (LazySig := LazySig) A init0).1.leaf
      (leavesK (Env := Env) (LazySig := LazySig) A init0).2.1
      (RSMImplementation.wellformed A.opcodec) init0 A.opcodec A.rcodec).codec
      rootDec :=
  rootCodec.dec_spec (Env := Env) (LazySig := LazySig) A init0
theorem rootEnc_spec {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) :
    DecAt.ESpec (RSMRootFused.orig
      (FrontendImplementation.leaf (Env := Env) (LazySig := LazySig))
      (leavesK (Env := Env) (LazySig := LazySig) A init0).1.leaf
      (leavesK (Env := Env) (LazySig := LazySig) A init0).2.1
      (RSMImplementation.wellformed A.opcodec) init0 A.opcodec A.rcodec).codec
      rootEnc :=
  rootCodec.enc_spec (Env := Env) (LazySig := LazySig) A init0

example : rootCodec.dec = rootDecHand := rfl
example : rootCodec.enc = rootEncHand := rfl

def buildStep {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) :
    StepBox Env LazySig A.Machine A.Operation A.Result :=
  let lk := leavesK (Env := Env) (LazySig := LazySig) A init0
  let wf := RSMImplementation.wellformed A.opcodec
  let fep := FrontendImplementation.leaf (Env := Env) (LazySig := LazySig)
  let root := DecAt.codecOfE
    (RSMRootFused.orig fep lk.1.leaf lk.2.1 wf init0 A.opcodec A.rcodec).codec
    rootDec
    rootEnc
  let lp := lk.2.2.1
  let epx := lk.2.2.2.1
  let epp := lk.2.2.2.2
  let eF := SumCodec2.encode1 root.enc
  let eR := SumCodec2.encode2 root.enc
  let e1 := SumCodec2.encode1 eR
  let e2 := SumCodec2.encode2 eR
  { fn := fun node input =>
      let codec := match input.evt with
        | .message msg _ => ProgramBuilder.specialized root msg
        | _ => root
      RSMRootFused.zwrap
        (fun F => fusedStepX lp epx epp fep lk.1 lk.2.1
          (ExecutorAPI.nextR A) (ExecutorImplementation.snapOf A)
          (fun k2 => EpochMultiviewImplementation.votedAt k2.n) LogReaders.logQ
          wf A.opcodec ppGate eF eR e1 e2 A.rcodec F codec)
        (RSMRootFused.zeroStep fep A.opcodec A.rcodec codec) node input,
    dummy := 0 }

theorem xstep_handle {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine)
    (c : Codec.Bytes ExecutorAPI.Message)
    (n : ExecutorAPI.Node A.Machine A.Result)
    (inp : Runtime.Input Env ExecutorAPI.Context LazySig)
    (h : ∀ t, inp.evt ≠ .timeout t) :
    (leavesK (Env := Env) (LazySig := LazySig) A init0).2.1.handle c n inp =
      (ExecutorImplementation.stepR A n (inp.ctx.install ())
        (inp.ctx.cmds ()), inp.env) := by
  show ExecutorImplementation.handleHelper A n inp = _
  unfold ExecutorImplementation.handleHelper
  rw [ExecutorImplementation.stepR_eq]
  cases he : inp.evt with
  | timeout t => exact absurd he (h t)
  | interrupt => rfl
  | message _ _ => rfl

theorem xstep_handleR {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine)
    (c : Codec.Bytes ExecutorAPI.Message)
    (n : ExecutorAPI.Node A.Machine A.Result)
    (inp : Runtime.Input Env ExecutorAPI.Context LazySig)
    (h : ∀ t, inp.evt ≠ .timeout t) :
    (leavesK (Env := Env) (LazySig := LazySig) A init0).2.1.handle c n inp =
      ((ExecutorAPI.nextR A n (inp.ctx.install ()) (inp.ctx.cmds ())).2.1,
        inp.env) := by
  rw [xstep_handle A init0 c n inp h, ExecutorAPI.nextR_eq,
    ExecutorImplementation.stepR_eq]

theorem xstep_iface {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine)
    (c : Codec.Bytes ExecutorAPI.Message)
    (n : ExecutorAPI.Node A.Machine A.Result)
    (i : ProgramQuery.Input LazySig) :
    (leavesK (Env := Env) (LazySig := LazySig) A init0).2.1.iface c n i =
      ExecutorImplementation.interfaceHelper A n := rfl

theorem xstep_results (A : ReplicationServiceAPI.App)
    (n : ExecutorAPI.Node A.Machine A.Result) :
    (ExecutorImplementation.interfaceHelper A n).allResults =
      fun inst cmds => (ExecutorAPI.nextR A n inst cmds).2.2 := by
  funext inst cmds
  rw [ExecutorAPI.nextR_eq]
  rfl

theorem xstep_snapshot (A : ReplicationServiceAPI.App)
    (n : ExecutorAPI.Node A.Machine A.Result) (inst : ExecutorAPI.Install)
    (cmds : List ExecutorAPI.Command) :
    ExecutorImplementation.snapOf A (ExecutorAPI.nextR A n inst cmds).1 =
      (ExecutorImplementation.interfaceHelper A n).snapshotAfter none cmds := by
  rw [ExecutorAPI.nextR_eq]
  rfl

theorem kidsQuery_eq {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) cd n i :
    kidsQuery (leavesK (Env := Env) (LazySig := LazySig) A init0).2.2.1
        (leavesK (Env := Env) (LazySig := LazySig) A init0).2.2.2.1
        (fun k2 => EpochMultiviewImplementation.votedAt k2.n) LogReaders.logQ
        ((leavesK (Env := Env) (LazySig := LazySig) A init0).1.c.q cd n i) =
      (leavesK (Env := Env) (LazySig := LazySig) A init0).1.c.qOf
        ((leavesK (Env := Env) (LazySig := LazySig) A init0).1.c.q cd n i) :=
  leavesK.query_eq A init0 cd n i

theorem leavesK_query {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine) :
    leavesK.query (Env := Env) (LazySig := LazySig) A init0 (leavesK A init0) =
      kidsQuery (leavesK (Env := Env) (LazySig := LazySig) A init0).2.2.1
        (leavesK (Env := Env) (LazySig := LazySig) A init0).2.2.2.1
        (fun k2 => EpochMultiviewImplementation.votedAt k2.n) LogReaders.logQ :=
  rfl

theorem buildStep_eq {Env LazySig : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Machine] [DecidableEq A.Result] (init0 : A.Machine)
    (node : Node LazySig A.Machine A.Result)
    (input : Runtime.Input Env (ReplicationServiceAPI.Context A.Operation)
        LazySig) :
    (buildStep A init0).fn node input = (buildHandler A init0 node input,
       buildQueries (Env := Env) A init0 node
         { sys := { sign := input.sys.sign, verify := input.sys.verify, hash := input.sys.hash },
           evt := input.evt }) := by
  simp only [buildHandler, buildQueries, treeBuild_eq_orig, ProgramBuilder.build,
    ProgramBuilder.Runnable.build,
    ProgramBuilder.buildQueryHandler, buildStep,
    DecAt.codecOfE_eq (rootDec_spec A init0) (rootEnc_spec A init0)]
  obtain ⟨sys, env, ctx, evt⟩ := input
  cases evt <;> simp only [ProgramBuilder.specialized_eq,
    ProgramBuilder.specializeCodec_eq]
  all_goals
    refine Eq.trans ?_ (RSMRootFused.origStepQ_eq _ _ _ _ init0 _ _ _ node _
      ((leavesK_leaf A init0).2 ▸ leaves_x A init0))
    apply RSMRootFused.zwrap_congr
    · intro F n
      rw [fusedStepX_eq (hx := xstep_handleR A init0) (hq := xstep_iface A init0)
        (hr := xstep_results A) (hs := xstep_snapshot A)
        (hkq := kidsQuery_eq A init0) (hLq := ?_) (hLh := ?_) (hep := ?_)]
      rw [fusedStepC_eq]
      rw [RSMRootFused.fusedStepLK_eq _ (leavesK (Env := Env) (LazySig := LazySig)
          A init0).1 (kidsQuery (leavesK (Env := Env) (LazySig := LazySig)
            A init0).2.2.1 (leavesK (Env := Env) (LazySig := LazySig)
              A init0).2.2.2.1
              (fun k2 => EpochMultiviewImplementation.votedAt k2.n)
                LogReaders.logQ)
          (kidsQuery_eq A init0)
          (fun cd n inp ok => kidsHandle (leavesK (Env := Env)
            (LazySig := LazySig) A init0).2.2.1 (leavesK (Env := Env)
              (LazySig := LazySig) A init0).2.2.2.2 cd n inp ok) rfl
          _ _ _ _ _ _ _ _ _ (by
          rw [(leavesK_leaf A init0).1]; exact leaves_mc A init0 _ _),
        (leavesK_leaf A init0).1, (leavesK_leaf A init0).2,
        RSMRootFused.fusedStepQ_eq]
      all_goals first | rfl | exact fun _ _ _ => ⟨rfl, rfl⟩
    · intro nf
      rfl

end RSMMain
