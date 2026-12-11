import Lib4.ReplicatedLogService.CoreView.Stages

open Runtime (NodeID Time Event)
open ProtocolDefinitions (SeqNum ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace JoinProgram2Sum.X2

abbrev CoreN := JoinProgram2Sum.X2 AbstractLogManager.Node AbstractCoreReq.Node

abbrev time (n : CoreN) : Time := n.second.time
abbrev sent (n : CoreN) : Time := n.second.sent
abbrev held (n : CoreN) : Dafny.Map CoreAPI.Key (ProtocolDefinitions.Value × ViewProof) :=
  n.second.held
abbrev arrivals (n : CoreN) : List CoreAPI.Key := n.second.arrivals
abbrev inflight (n : CoreN) : Dafny.Map CoreAPI.Key SeqNum := n.second.inflight
abbrev load (n : CoreN) : Nat := n.second.load
abbrev allocation (n : CoreN) : Dafny.Map NodeID Nat := n.second.allocation
abbrev since (n : CoreN) : Dafny.Map CoreAPI.Key Time := n.second.since
abbrev proposed (n : CoreN) : Finset SeqNum := n.second.proposed
abbrev epoch (n : CoreN) : Nat := n.second.epoch
abbrev ecert (n : CoreN) : ViewProof := n.second.ecert
abbrev suspected (n : CoreN) : Nat := n.second.suspected
abbrev top (n : CoreN) : Nat := n.second.top
abbrev slots (n : CoreN) : SeqNum := n.second.slots
abbrev wm (n : CoreN) : SeqNum := n.second.wm
abbrev wmcert (n : CoreN) : Runtime.Message := n.second.wmcert
abbrev fetched (n : CoreN) : Dafny.Map SeqNum (Nat × ValueCertificate) := n.first.fetched
abbrev ledger (n : CoreN) : ExecutionLedger.Ledger := n.first.ledger
abbrev scert (n : CoreN) : Runtime.Message := n.first.scert
abbrev sstate (n : CoreN) : Runtime.Message := n.first.sstate
abbrev snaps (n : CoreN) : Dafny.Map SeqNum Runtime.Message := n.first.snaps
abbrev ckvotes (n : CoreN) : Dafny.Map SeqNum (Dafny.Map NodeID Runtime.Message) :=
  n.first.ckvotes
abbrev answered (n : CoreN) : Dafny.Map NodeID (SeqNum × Time) := n.first.answered

@[simp] theorem time_def (n : CoreN) : n.time = n.second.time := rfl
@[simp] theorem sent_def (n : CoreN) : n.sent = n.second.sent := rfl
@[simp] theorem held_def (n : CoreN) : n.held = n.second.held := rfl
@[simp] theorem arrivals_def (n : CoreN) : n.arrivals = n.second.arrivals := rfl
@[simp] theorem inflight_def (n : CoreN) : n.inflight = n.second.inflight := rfl
@[simp] theorem load_def (n : CoreN) : n.load = n.second.load := rfl
@[simp] theorem allocation_def (n : CoreN) : n.allocation = n.second.allocation := rfl
@[simp] theorem since_def (n : CoreN) : n.since = n.second.since := rfl
@[simp] theorem proposed_def (n : CoreN) : n.proposed = n.second.proposed := rfl
@[simp] theorem epoch_def (n : CoreN) : n.epoch = n.second.epoch := rfl
@[simp] theorem ecert_def (n : CoreN) : n.ecert = n.second.ecert := rfl
@[simp] theorem suspected_def (n : CoreN) : n.suspected = n.second.suspected := rfl
@[simp] theorem top_def (n : CoreN) : n.top = n.second.top := rfl
@[simp] theorem slots_def (n : CoreN) : n.slots = n.second.slots := rfl
@[simp] theorem wm_def (n : CoreN) : n.wm = n.second.wm := rfl
@[simp] theorem wmcert_def (n : CoreN) : n.wmcert = n.second.wmcert := rfl
@[simp] theorem fetched_def (n : CoreN) : n.fetched = n.first.fetched := rfl
@[simp] theorem ledger_def (n : CoreN) : n.ledger = n.first.ledger := rfl
@[simp] theorem scert_def (n : CoreN) : n.scert = n.first.scert := rfl
@[simp] theorem sstate_def (n : CoreN) : n.sstate = n.first.sstate := rfl
@[simp] theorem snaps_def (n : CoreN) : n.snaps = n.first.snaps := rfl
@[simp] theorem ckvotes_def (n : CoreN) : n.ckvotes = n.first.ckvotes := rfl
@[simp] theorem answered_def (n : CoreN) : n.answered = n.first.answered := rfl

end JoinProgram2Sum.X2

namespace CoreView

open JoinProgram2Sum.X2 (CoreN)

@[simp] theorem mergeNode_time (n : CoreN) : (mergeNode n).time = n.second.time := rfl
@[simp] theorem mergeNode_sent (n : CoreN) : (mergeNode n).sent = n.second.sent := rfl
@[simp] theorem mergeNode_held (n : CoreN) : (mergeNode n).held = n.second.held := rfl
@[simp] theorem mergeNode_arrivals (n : CoreN) : (mergeNode n).arrivals = n.second.arrivals := rfl
@[simp] theorem mergeNode_inflight (n : CoreN) : (mergeNode n).inflight = n.second.inflight := rfl
@[simp] theorem mergeNode_load (n : CoreN) : (mergeNode n).load = n.second.load := rfl
@[simp] theorem mergeNode_allocation (n : CoreN) :
    (mergeNode n).allocation = n.second.allocation := rfl
@[simp] theorem mergeNode_since (n : CoreN) : (mergeNode n).since = n.second.since := rfl
@[simp] theorem mergeNode_proposed (n : CoreN) : (mergeNode n).proposed = n.second.proposed := rfl
@[simp] theorem mergeNode_epoch (n : CoreN) : (mergeNode n).epoch = n.second.epoch := rfl
@[simp] theorem mergeNode_ecert (n : CoreN) : (mergeNode n).ecert = n.second.ecert := rfl
@[simp] theorem mergeNode_suspected (n : CoreN) : (mergeNode n).suspected = n.second.suspected := rfl
@[simp] theorem mergeNode_top (n : CoreN) : (mergeNode n).top = n.second.top := rfl
@[simp] theorem mergeNode_slots (n : CoreN) : (mergeNode n).slots = n.second.slots := rfl
@[simp] theorem mergeNode_fetched (n : CoreN) : (mergeNode n).fetched = n.first.fetched := rfl
@[simp] theorem mergeNode_ledger (n : CoreN) : (mergeNode n).ledger = n.first.ledger := rfl
@[simp] theorem mergeNode_scert (n : CoreN) : (mergeNode n).scert = n.first.scert := rfl
@[simp] theorem mergeNode_sstate (n : CoreN) : (mergeNode n).sstate = n.first.sstate := rfl
@[simp] theorem mergeNode_snaps (n : CoreN) : (mergeNode n).snaps = n.first.snaps := rfl
@[simp] theorem mergeNode_ckvotes (n : CoreN) : (mergeNode n).ckvotes = n.first.ckvotes := rfl
@[simp] theorem mergeNode_answered (n : CoreN) : (mergeNode n).answered = n.first.answered := rfl
@[simp] theorem mergeNode_wm (n : CoreN) : (mergeNode n).wm = n.second.wm := rfl
@[simp] theorem mergeNode_wmcert (n : CoreN) : (mergeNode n).wmcert = n.second.wmcert := rfl

variable {Private : Type}

section Ctx

variable (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (evt : Event)
  (q : JoinProgram2Sum.X2 LMQuery CRQuery) (cctx : CoreAPI.Context)

@[simp] theorem ctxFn_lm_wellformed : (ctxFn codec evt q cctx).first.wellformed = cctx.wellformed := rfl
@[simp] theorem ctxFn_lm_record : (ctxFn codec evt q cctx).first.record = cctx.record := rfl
@[simp] theorem ctxFn_lm_run : (ctxFn codec evt q cctx).first.run = cctx.run := rfl
@[simp] theorem ctxFn_lm_snapshot : (ctxFn codec evt q cctx).first.snapshot = cctx.snapshot := rfl
@[simp] theorem ctxFn_lm_stable : (ctxFn codec evt q cctx).first.stable = cctx.stable := rfl
@[simp] theorem ctxFn_lm_decisionOf :
    (ctxFn codec evt q cctx).first.decisionOf = cctx.decisionOf := rfl
@[simp] theorem ctxFn_lm_fetched : (ctxFn codec evt q cctx).first.fetched = cctx.fetched := rfl
@[simp] theorem ctxFn_lm_base : (ctxFn codec evt q cctx).first.base = cctx.base := rfl
@[simp] theorem ctxFn_lm_behind : (ctxFn codec evt q cctx).first.behind = cctx.behind := rfl
@[simp] theorem ctxFn_cr_readRequest :
    (ctxFn codec evt q cctx).second.readRequest = cctx.readRequest := rfl
@[simp] theorem ctxFn_cr_expected : (ctxFn codec evt q cctx).second.expected = cctx.expected := rfl
@[simp] theorem ctxFn_cr_wellformed :
    (ctxFn codec evt q cctx).second.wellformed = cctx.wellformed := rfl
@[simp] theorem ctxFn_cr_executed : (ctxFn codec evt q cctx).second.executed = cctx.executed := rfl
@[simp] theorem ctxFn_cr_decided : (ctxFn codec evt q cctx).second.decided = cctx.decided := rfl
@[simp] theorem ctxFn_cr_proposed : (ctxFn codec evt q cctx).second.proposed = cctx.proposed := rfl
@[simp] theorem ctxFn_cr_newCertificate :
    (ctxFn codec evt q cctx).second.newCertificate = cctx.newCertificate := rfl
@[simp] theorem ctxFn_cr_checkEpoch :
    (ctxFn codec evt q cctx).second.checkEpoch = cctx.checkEpoch := rfl
@[simp] theorem ctxFn_cr_entered : (ctxFn codec evt q cctx).second.entered = cctx.entered := rfl
@[simp] theorem ctxFn_cr_voting : (ctxFn codec evt q cctx).second.voting = cctx.voting := rfl
@[simp] theorem ctxFn_cr_behind : (ctxFn codec evt q cctx).second.behind = cctx.behind := rfl

theorem ctxFn_cr_incoming :
    (ctxFn codec evt q cctx).second.incoming =
      match evt with
      | .message _ _ => fun _ => none
      | _ => cctx.incoming := rfl

end Ctx

theorem crCtx_installed {lp : AbstractLogManager.PrivateCall Private}
    {codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage}
    {st1 : AbstractLogManager.State Private} {lm : LMNode} {evt : Event}
    {q : JoinProgram2Sum.X2 LMQuery CRQuery} (cctx : CoreAPI.Context)
    (hl : LMFacts lp (AbstractProtocol2Sum.codec1 codec) st1 lm q.first) :
    (ctxFn codec evt q cctx).second.installed () =
      AbstractLogManager.installedOver lp st1.extra.priv
        (ExecutionLedger.step cctx.wellformed st1.extra.params.issuers
          st1.extra.params.period lm.ledger (cctx.record) (cctx.run)).1
        (cctx.stable) := by
  rw [ctx_installed, hl.installedAt]

theorem crCtx_peerQuiet {lp : AbstractLogManager.PrivateCall Private}
    {codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage}
    {st1 : AbstractLogManager.State Private} {lm : LMNode} {evt : Event}
    {q : JoinProgram2Sum.X2 LMQuery CRQuery} (cctx : CoreAPI.Context)
    (hl : LMFacts lp (AbstractProtocol2Sum.codec1 codec) st1 lm q.first) :
    (ctxFn codec evt q cctx).second.peerQuiet () = decide (lm.snaps.size = 0) :=
  hl.quiet

theorem crCtx_peerInitial {lp : AbstractLogManager.PrivateCall Private}
    {codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage}
    {st1 : AbstractLogManager.State Private} {lm : LMNode} {evt : Event}
    {q : JoinProgram2Sum.X2 LMQuery CRQuery} (cctx : CoreAPI.Context)
    (hl : LMFacts lp (AbstractProtocol2Sum.codec1 codec) st1 lm q.first) :
    (ctxFn codec evt q cctx).second.peerInitial () =
      decide (AbstractLogManager.Initial lm) :=
  hl.initial

theorem lmCtx_holding {cp : AbstractCoreReq.PrivateCall}
    {codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage}
    {st2 : AbstractCoreReq.State} {e evt : Event} {cr : CRNode}
    {q : JoinProgram2Sum.X2 LMQuery CRQuery} (cctx : CoreAPI.Context)
    (hc : CRFacts cp (AbstractProtocol2Sum.codec2 codec) st2 e cr q.second) :
    (ctxFn codec evt q cctx).first.holding () = decide (cr.held.size > 0) :=
  hc.holding

theorem lmCtx_peerInitial {cp : AbstractCoreReq.PrivateCall}
    {codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage}
    {st2 : AbstractCoreReq.State} {e evt : Event} {cr : CRNode}
    {q : JoinProgram2Sum.X2 LMQuery CRQuery} (cctx : CoreAPI.Context)
    (hc : CRFacts cp (AbstractProtocol2Sum.codec2 codec) st2 e cr q.second) :
    (ctxFn codec evt q cctx).first.peerInitial () =
      decide (AbstractCoreReq.Initial cr) :=
  hc.initial

end CoreView
