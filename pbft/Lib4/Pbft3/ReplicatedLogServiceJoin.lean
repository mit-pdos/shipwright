import Lib4.Pbft3.ReplicatedLogServiceImplementation
import Lib4.Pbft3.LogManagerAPI
import Lib4.Pbft3.CoreReqAPI
import Framework.Linkaux.Spec2

open Runtime (NodeID Time Event)
open ProtocolDefinitions (SeqNum)

namespace ReplicatedLogServiceImplementation

def lmCtx (cq : CoreReqAPI.Query) (ctx : CoreAPI.Context) : LogManagerAPI.Context :=
  { wellformed := ctx.wellformed, record := ctx.record, run := ctx.run,
    snapshot := ctx.snapshot, stable := ctx.stable,
    decisionOf := ctx.decisionOf, fetched := ctx.fetched, base := ctx.base,
    behind := ctx.behind, holding := cq.holding,
    peerInitial := cq.initial,
    wm := cq.wm, wmCert := cq.wmCert }

def crCtx (lq : LogManagerAPI.Query) (evt : Event) (ctx : CoreAPI.Context) :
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

def ctxFn (_codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (evt : Event)
    (q : JoinProgram2Sum.X2 LogManagerAPI.Query CoreReqAPI.Query)
    (ctx : CoreAPI.Context) :
    JoinProgram2Sum.X2 LogManagerAPI.Context CoreReqAPI.Context :=
  { first := lmCtx q.second ctx, second := crCtx q.first evt ctx }

def qyFn (_codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (_evt : Event)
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

def coreCodecJ {M : Type} (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M)) :
    Codec.Bytes ReplicatedLogServiceAPI.SplitMessage :=
  SumCodec2.codec2 (SumCodec2.codec1 codec)

def coreEvent {M : Type} (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M))
    (evt : Event) : Event :=
  ProgramBuilderSum2.eventFor (SumCodec2.codec1 codec).dec 2
    (ProgramBuilderSum2.eventFor codec.dec 1 evt)

def viewQuery {M : Type} (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M))
    (evt : Event) (qy : ReplicatedLogServiceAPI.QueryJ) : Query3 :=
  { first := { first := qy.first.first,
               second := qyFn (coreCodecJ codec) evt qy.first.second },
    second := qy.second }

def contextJ {M : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M)) (evt : Event)
    (qy : ReplicatedLogServiceAPI.QueryJ) (ctx : ReplicatedLogServiceAPI.Context) : ReplicatedLogServiceAPI.ContextJ :=
  let c := context wf codec evt (viewQuery codec evt qy) ctx
  { first := { first := c.first.first,
               second := ctxFn (coreCodecJ codec) (coreEvent codec evt)
                 qy.first.second c.first.second },
    second := c.second }

def interfaceJ {M : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M)) (evt : Event)
    (qy : ReplicatedLogServiceAPI.QueryJ) : ReplicatedLogServiceAPI.Query :=
  interface wf codec evt (viewQuery codec evt qy)

def ppJ (params : ImplParameters) : ReplicatedLogServiceAPI.ParametersJ :=
  let p := pp params
  ((p.1.1, (p.1.2, p.1.2)), p.2)

@[inline]
def edgeJ {M : Type} (wf : Runtime.Message → Bool) :
    ProgramBuilder.Edge (ReplicatedLogServiceAPI.Message3 M) ReplicatedLogServiceAPI.ParametersJ ImplParameters
      ReplicatedLogServiceAPI.ContextJ ReplicatedLogServiceAPI.QueryJ ReplicatedLogServiceAPI.Context ReplicatedLogServiceAPI.Query :=
  ⟨pp0, ppJ, contextJ wf, interfaceJ wf⟩

theorem ppJ_ui {dir : Runtime.Directory} {params : List (Option ImplParameters)}
    (h : ProofBuilder.Params.UI dir params) : ProofBuilder.TreeFrom2ParamsOk
      (ProofBuilder.TreeFrom2ParamsOk (ProofBuilder.Params.UI dir)
        (ProofBuilder.TreeFrom2ParamsOk (ProofBuilder.Params.UI dir)
          (ProofBuilder.Params.UI dir)))
      (ProofBuilder.Params.UI dir) (ProofBuilder.mapParams ppJ params) := by
  simp only [ProofBuilder.TreeFrom2ParamsOk, ProofBuilder.Params.computeParams0_map,
    ProofBuilder.Params.computeParams1_map, ProofBuilder.Params.mapParams_map,
    List.map_map, Option.map_comp_map]
  exact ⟨⟨h.map (fun a => (ppJ a).1.1) (fun _ => rfl) (fun _ => rfl),
    h.map (fun a => (ppJ a).1.2.1) (fun _ => rfl) (fun _ => rfl),
    h.map (fun a => (ppJ a).1.2.2) (fun _ => rfl) (fun _ => rfl)⟩,
    h.map (fun a => (ppJ a).2) (fun _ => rfl) (fun _ => rfl)⟩

end ReplicatedLogServiceImplementation
