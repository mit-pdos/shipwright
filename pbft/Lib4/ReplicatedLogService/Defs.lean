import Lib4.ReplicatedLogService.LedgerSpec
import Framework.Pbftaux.Spec.AbstractProtocol2Sum
import Lib4.Epochs.Guards
import Lib4.Log.Guards
import Lib4.Core.Spec
import Lib4.Core.Window.StepLemmas
import Lib4.Core.Window.LeafLemmas
import Lib4.LogManager.Guards
import Lib4.Pbft3.ReplicatedLogServiceImplementation
import Lib4.ReplicatedLogService.Spec
import Lib4.LogServiceChild.Defs
import Lib4.LogServiceChild.Spec
import Lib4.ReplicatedLogService.CoreView.Defs
import Lib4.OptionalBroadcast.AbstractProtocol2OptionalBroadcast

open Runtime (NodeID Time Event)
open ProtocolDefinitions (SeqNum ViewValue ViewProof ValueCertificate Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical
open CoreStep

namespace ReplicatedLogServiceRestriction

abbrev LogMessage (M : Type) := SeqNum × M

abbrev EpochMessage := Nat × EpochVoteAPI.Message

abbrev Parameters3 := ReplicatedLogServiceAPI.ParametersJ

abbrev Context := ReplicatedLogServiceImplementation.Context3

abbrev Query := ReplicatedLogServiceAPI.QueryJ

def qv (q : Query) : ReplicatedLogServiceImplementation.Query3 :=
  let l := q.first.second.first
  let c := q.first.second.second
  let mq : CoreAPI.Query :=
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
  { first := { first := q.first.first, second := mq }, second := q.second }

abbrev mqy (q : Query) : CoreAPI.Query := (qv q).first.second

@[simp] theorem qv_log (q : Query) : (qv q).first.first = q.first.first := rfl

@[simp] theorem qv_ep (q : Query) : (qv q).second = q.second := rfl

@[simp] theorem viewQuery_eq {M : Type} (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M))
    (evt : Event) (q : Query) :
    ReplicatedLogServiceImplementation.viewQuery codec evt q = qv q := rfl

@[simp] theorem vQ_eq {M : Type} (codec : Codec.Bytes (ReplicatedLogServiceAPI.Message3 M))
    (q : Query) : vQ codec q = qv q := rfl

abbrev ExtraTransition (P1 P2 P4 : Type) := ExtraTransitionJ P1 P2 P4

abbrev CoreLabel := JoinToExample.U2 AbstractCoreReq.Task AbstractLogManager.Task

abbrev Task :=
  JoinToExample.U2 (JoinToExample.U2 AbstractLog.Task CoreLabel)
    AbstractEpochs.Task

abbrev sig (PC P1 P2 P4 M : Type) := sigJ PC P1 P2 P4 M

abbrev Transition (P1 P2 P4 Nonce : Type) :=
  AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
    (ExtraTransition P1 P2 P4)

abbrev PrePrivateCall (M P1 P2 P4 : Type) := PrePrivateCallJ M P1 P2 P4

abbrev Private (P1 P2 P4 : Type) := ExtraState P1 P2 P4 × List (Option Node)

def interpretPrivate {P1 P2 P4 : Type} (st : State P1 P2 P4) :
    Private P1 P2 P4 :=
  (st.extra, st.nodes)

theorem applyCV_length (wf : Runtime.Message → Bool) (size : Nat) (l : Tally)
    (cv : ClientValueCodec.ClientValue) :
    (applyCV wf size l cv).done.length = l.done.length := by
  unfold applyCV
  split <;> simp

theorem applyValue_length (wf : Runtime.Message → Bool) (size : Nat) (l : Tally)
    (v : ViewValue) : (applyValue wf size l v).done.length = l.done.length := by
  unfold applyValue
  split
  · rfl
  · generalize ClientValueCodec.decodeBatch _ = cvs
    induction cvs generalizing l with
    | nil => rfl
    | cons cv cvs ih => simp only [List.foldl_cons, ih, applyCV_length]

def LogsAgreeBelow (log1 log2 : SeqNum → Option ViewValue) (k : Nat) : Prop :=
  ∀ n : Nat, n < k → (Dafny.IMap.Mem log1 n ↔ Dafny.IMap.Mem log2 n) ∧
    (Dafny.IMap.Mem log1 n → (log1 n).get! = (log2 n).get!)

def BoundedBy (log : SeqNum → Option ViewValue) (b : Nat) : Prop :=
  ∀ n : Nat, Dafny.IMap.Mem log n → n < b

def LogBounded (log : SeqNum → Option ViewValue) : Prop :=
  ∃ b : Nat, BoundedBy log b

def LogExtends (lg lg' : SeqNum → Option ViewValue) : Prop :=
  ∀ n, Dafny.IMap.Mem lg n → Dafny.IMap.Mem lg' n ∧ (lg' n).get! = (lg n).get!

def ExecOk (wf : Runtime.Message → Bool) (lg : SeqNum → Option ViewValue)
    (size : Nat) (xn : ExecutionLedger.Ledger) : Prop :=
  let f := fold wf lg size xn.exec
  f.done.length = size ∧
  (∀ n, n ∈ xn.log → Dafny.IMap.Mem lg n ∧ xn.log.get! n = (lg n).get!) ∧
  (∀ n, n ∈ xn.log → n ≥ xn.low) ∧
  xn.low ≤ xn.exec ∧
  (∀ n : Nat, xn.low ≤ n ∧ n < xn.exec → n ∈ xn.log) ∧
  (∀ n : Nat, n < xn.exec → Dafny.IMap.Mem lg n) ∧
  (∀ src : Nat, src < size → ExecutionLedger.expected xn src =
      (f.done[src]!).length)

def pending (xn : ExecutionLedger.Ledger) : Finset Nat :=
  xn.log.keys.filter (fun k => k ≥ xn.exec)

def runOf (wf : Runtime.Message → Bool) (size : Nat) (period : SeqNum)
    (xn : ExecutionLedger.Ledger) (d : ExecutionLedger.Decision) :
    ExecutionLedger.Ledger × List ExecutionLedger.Command ×
      List ExecutionLedger.Key :=
  ExecutionLedger.run wf size period (ExecutionLedger.record xn d)

def logCodec {M : Type} (codec : Codec.Bytes (Message M)) :
    Codec.Bytes (LogMessage M) :=
  AbstractProtocol2OptionalBroadcast.codec1
    (AbstractProtocol2OptionalBroadcast.codec1 codec)

def coreCodec {M : Type} (codec : Codec.Bytes (Message M)) :
    Codec.Bytes ReplicatedLogServiceAPI.SplitMessage :=
  AbstractProtocol2OptionalBroadcast.codec2
    (AbstractProtocol2OptionalBroadcast.codec1 codec)

abbrev mpc {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) : AbstractCore.PrivateCall P2 :=
  CoreView.apcall pcall0.first.second (coreCodec codec)

abbrev lpc {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) : AbstractLogManager.PrivateCall P2 :=
  pcall0.first.second.first (AbstractProtocol2Sum.codec1 (coreCodec codec))

abbrev cpc {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) : AbstractCoreReq.PrivateCall :=
  pcall0.first.second.second (AbstractProtocol2Sum.codec2 (coreCodec codec))

def epochCodec {M : Type} (codec : Codec.Bytes (Message M)) :
    Codec.Bytes EpochMessage :=
  AbstractProtocol2OptionalBroadcast.codec2 codec

noncomputable def vouchedCheck (V : Set (ViewProof × ProtocolDefinitions.Value)) :
    ReplicatedLogServiceAPI.CheckQ :=
  fun (P : ViewProof) => fun () =>
    if h : ∃ v, (P, v) ∈ V then some (Classical.choose h) else none

def interpretParams {P1 P2 P4 : Type} (st : State P1 P2 P4) :
    AbstractReplicatedLogService.Parameters :=
  { capacity := st.extra.first.second.second.params.capacity,
    allotment := st.extra.first.second.second.params.allotment,
    period := st.extra.first.second.second.params.period,
    window := st.extra.first.second.second.params.window,
    issuers := st.extra.first.second.second.params.issuers }

def interpretExtraAt {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4) :
    AbstractReplicatedLogService.ExtraState (Private P1 P2 P4) :=
  { params := interpretParams st,
    priv := interpretPrivate st,
    log := st.extra.first.first.log,
    checkpoints := checkpointsOf st,
    vouched := vouchedOf st,
    vouchedVals := vouchedValsOf st }

def interpretExtra {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4) :
    AbstractReplicatedLogService.ExtraState (Private P1 P2 P4) :=
  interpretExtraAt wf codec st

def interpretNodeAt {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (id : NodeID) (node : Node) : LedgerLogService.Node :=
  { ledger := node.first.second.first.ledger,
    held := node.first.second.second.held.keys }

def interpretNode {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (id : NodeID) (node : Node) : LedgerLogService.Node :=
  interpretNodeAt wf codec st id node

noncomputable def lsCoreSpec {P2 Nonce : Type} :
    ProofBuilder.Vertex (AbstractCore.sig
      (Codec.Bytes ReplicatedLogServiceAPI.SplitMessage → AbstractCore.PrivateCall P2) P2
      ReplicatedLogServiceAPI.SplitMessage) Nonce :=
  ProofBuilder.Vertex.build
    { Init := fun _ _ => AbstractCore.Init,
      Tickp := AbstractCore.TickOk,
      Qyp := fun _ codec pcall0 => AbstractCore.QueryValid (pcall0 codec) codec,
      extra' := fun crypto codec pcall0 => AbstractCore.nextBase (pcall0 codec) crypto codec,
      node' := fun crypto codec pcall0 => AbstractCore.nextNode (pcall0 codec) crypto codec
    }

noncomputable def childSpec {M P1 P2 P4 Nonce : Type}
    (_wf : Runtime.Message → Bool) :
    ProofBuilder.Vertex (sig (PrePrivateCall M P1 P2 P4) P1 P2 P4 (Message M))
      Nonce :=
  LogServiceJoin.spec (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce)

noncomputable def cVx {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool) :
    ProofBuilder.Vertex (sig (PrePrivateCall M P1 P2 P4) P1 P2 P4 (Message M))
      Nonce :=
  childSpec (M := M) (Nonce := Nonce) wf

noncomputable def rTr {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) :
    AbstractNetwork.Transition ReplicatedLogServiceAPI.ContextJ Nonce (ExtraTransition P1 P2 P4) :=
  let cvx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf
  { base := ProofBuilder.restrictTransition
      (ReplicatedLogServiceImplementation.contextJ wf)
      crypto codec cvx.ctx0 qy tr.base,
    abs := tr.abs }

noncomputable def nextState {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) : State P1 P2 P4 :=
  let cvx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf
  ProofBuilder.next cvx.Tickp (cvx.extra' crypto codec pcall0)
    (cvx.node' crypto codec pcall0) st
    (rTr wf pcall0 cparams crypto codec tr qy)

def lSt {P1 P2 P4 : Type} (st : State P1 P2 P4) :
    ProofBuilder.AbstractState (AbstractLog.ExtraState P1) AbstractLog.Node :=
  AbstractProtocol2OptionalBroadcast.state1
    (AbstractProtocol2OptionalBroadcast.state1 st)

def mSt {P1 P2 P4 : Type} (st : State P1 P2 P4) :
    ProofBuilder.AbstractState (AbstractCore.ExtraState P2)
      AbstractCore.Node :=
  { stable := st.stable, delay := st.delay, time := st.time,
    extra := mergeX st.extra.first.second,
    nodes := st.nodes.map (Option.map (fun n => CoreView.mergeNode n.first.second)) }

def lmSt {P1 P2 P4 : Type} (st : State P1 P2 P4) :
    ProofBuilder.AbstractState (LogServiceJoin.LMSig P2).ExtraState
      (LogServiceJoin.LMSig P2).Node :=
  AbstractProtocol2Sum.state1 (coreSt st)

def crSt {P1 P2 P4 : Type} (st : State P1 P2 P4) :
    ProofBuilder.AbstractState LogServiceJoin.CRSig.ExtraState
      LogServiceJoin.CRSig.Node :=
  AbstractProtocol2Sum.state2 (coreSt st)

theorem lSt_length {P1 P2 P4 : Type} (st : State P1 P2 P4) :
    (lSt st).nodes.length = st.nodes.length := by
  simp [lSt, AbstractProtocol2OptionalBroadcast.state1]

@[simp] theorem lmSt_length {P1 P2 P4 : Type} (st : State P1 P2 P4) :
    (lmSt st).nodes.length = st.nodes.length := by
  simp [lmSt, coreSt, AbstractProtocol2Sum.state1, AbstractProtocol2Sum.state2,
    AbstractProtocol2OptionalBroadcast.state1]

@[simp] theorem crSt_length {P1 P2 P4 : Type} (st : State P1 P2 P4) :
    (crSt st).nodes.length = st.nodes.length := by
  simp [crSt, coreSt, AbstractProtocol2Sum.state1, AbstractProtocol2Sum.state2,
    AbstractProtocol2OptionalBroadcast.state1]

theorem lmSt_getElem! {P1 P2 P4 : Type} (st : State P1 P2 P4) (i : Nat) :
    (lmSt st).nodes[i]! = (st.nodes[i]!).map (·.first.second.first) := by
  simp only [lmSt, coreSt, AbstractProtocol2Sum.state1, AbstractProtocol2Sum.state2,
    AbstractProtocol2Sum.nodes1_getElem!, AbstractProtocol2Sum.nodes2_getElem!,
    AbstractProtocol2OptionalBroadcast.state1,
    AbstractProtocol2OptionalBroadcast.nodes1_getElem!, Option.map_map]
  rfl

theorem crSt_getElem! {P1 P2 P4 : Type} (st : State P1 P2 P4) (i : Nat) :
    (crSt st).nodes[i]! = (st.nodes[i]!).map (·.first.second.second) := by
  simp only [crSt, coreSt, AbstractProtocol2Sum.state1, AbstractProtocol2Sum.state2,
    AbstractProtocol2Sum.nodes1_getElem!, AbstractProtocol2Sum.nodes2_getElem!,
    AbstractProtocol2OptionalBroadcast.state1,
    AbstractProtocol2OptionalBroadcast.nodes1_getElem!, Option.map_map]
  rfl

def eSt {P1 P2 P4 : Type} (st : State P1 P2 P4) :
    ProofBuilder.AbstractState (AbstractEpochs.ExtraState P4)
      AbstractEpochs.Node :=
  AbstractProtocol2OptionalBroadcast.state2 st

def stabilized {P1 P2 P4 Nonce : Type} (st st' : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) :
    Option (SeqNum × List ExecutionLedger.Counter × Runtime.Message) :=
  match tr.base with
  | .local_ dest _ _ =>
    if dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true ∧
        dest < st'.nodes.length ∧ st'.nodes[dest]!.isSome = true then
      let mn := st.nodes[dest]!.get!.first.second
      let mn' := st'.nodes[dest]!.get!.first.second
      if mn'.first.ledger.low > mn.first.ledger.low then
        let cs := CheckpointCodec.decodeState mn'.first.sstate
        some (mn'.first.ledger.low, cs.cnts, cs.snapshot)
      else
        none
    else
      none
  | .global _ => none

noncomputable def newEntry {P1 P2 P4 Nonce : Type} (st st' : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) : Option (SeqNum × ViewValue) :=
  let d := tr.abs.first.first.decision
  if (match tr.base with | .local_ _ _ _ => True | .global _ => False) ∧
      d.isSome = true ∧
      ¬ Dafny.IMap.Mem st.extra.first.first.log d.get!.1 ∧
        Dafny.IMap.Mem st'.extra.first.first.log d.get!.1 then
    some (d.get!.1, (st'.extra.first.first.log d.get!.1).get!)
  else
    none

noncomputable def relayedOf {P1 P2 P4 Nonce : Type} (st st' : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) : Option CoreAPI.Key :=
  match tr.base with
  | .local_ dest _ (.message _ _ _ _) =>
    if h : ∃ k, k ∈ st'.nodes[dest]!.get!.first.second.second.held ∧
        k ∉ st.nodes[dest]!.get!.first.second.second.held then
      some (Classical.choose h)
    else none
  | _ => none

noncomputable def interpretTransition {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) :
    AbstractReplicatedLogService.ExtraTransition (Private P1 P2 P4) :=
  let st' := nextState wf pcall0 cparams crypto codec st tr qy
  { priv := interpretPrivate st',
    entry := newEntry st st' tr,
    vouched := vouchedOf st',
    vouchedVals := vouchedValsOf st',
    relayed := relayedOf st st' tr }

noncomputable def oTr {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) :
    AbstractNetwork.Transition
      (JoinToExample.X2 LogAPI.Context
        (JoinToExample.X2 LogManagerAPI.Context CoreReqAPI.Context)) Nonce
      (JoinToExample.X2 (AbstractLog.ExtraTransition P1) (CoreTrJ P2)) :=
  let cvx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf
  AbstractProtocol2OptionalBroadcast.transition1 codec cvx.ctx0 st
    (rTr wf pcall0 cparams crypto codec tr qy)

noncomputable def lTr {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) :
    AbstractNetwork.Transition LogAPI.Context Nonce
      (AbstractLog.ExtraTransition P1) :=
  let cvx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf
  AbstractProtocol2OptionalBroadcast.transition1
    (AbstractProtocol2OptionalBroadcast.codec1 codec)
    cvx.ctx0.first (AbstractProtocol2OptionalBroadcast.state1 st)
    (oTr wf pcall0 cparams crypto codec st tr qy)

noncomputable def mTr {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (_pcall0 : PrePrivateCall M P1 P2 P4) (_cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) :
    AbstractNetwork.Transition CoreAPI.Context Nonce
      (AbstractCore.ExtraTransition P2) :=
  { base := match tr.base with
      | .global g => .global g
      | .local_ dest ctx l =>
        .local_ dest
          (if dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true then
            match qy with
            | some q => (ReplicatedLogServiceImplementation.context wf codec
                (EnumeratedNetwork.transitionEvent crypto tr.base) (qv q) ctx).first.second
            | none => (lsCoreSpec (P2 := P2) (Nonce := Nonce)).ctx0
          else (lsCoreSpec (P2 := P2) (Nonce := Nonce)).ctx0)
          (coreLabel codec l),
    abs := mergeT tr.abs.first.second }

noncomputable def eTr {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) :
    AbstractNetwork.Transition EpochMultiviewAPI.Context Nonce
      (AbstractEpochs.ExtraTransition P4) :=
  let cvx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf
  AbstractProtocol2OptionalBroadcast.transition2 codec cvx.ctx0 st
    (rTr wf pcall0 cparams crypto codec tr qy)

def TickV {M P1 P2 P4 Nonce : Type} (st : State P1 P2 P4) : Prop :=
  ((AbstractLog.spec (Private := P1) (M := M) (Nonce := Nonce)).Tickp (lSt st) ∧
    AbstractCore.TickOk (mSt st)) ∧
  (AbstractEpochs.spec (Private := P4) (Message := EpochMessage) (Nonce := Nonce)).Tickp
    (eSt st)

def FairV {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (task : ProofBuilder.AbstractTask Task) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) : Prop :=
  ProofBuilder.Fair (TickV (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce))
    (fun t _ _ => match t with
      | .view (.view t) => (AbstractLog.spec (Private := P1) (M := M) (Nonce := Nonce)).Fair
          crypto (logCodec codec) pcall0.first.first t (lSt st)
          (lTr wf pcall0 cparams crypto codec st tr qy)
      | .view (.client (.view t)) =>
        (cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Fair crypto codec
          pcall0 (.view (.client (.second t))) st (rTr wf pcall0 cparams crypto codec tr qy)
      | .view (.client (.client t)) =>
        (cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Fair crypto codec
          pcall0 (.view (.client (.first t))) st (rTr wf pcall0 cparams crypto codec tr qy)
      | .client t => (AbstractEpochs.spec (Private := P4) (Message := EpochMessage)
          (Nonce := Nonce)).Fair crypto (epochCodec codec) pcall0.second t (eSt st)
          (eTr wf pcall0 cparams crypto codec st tr qy))
    task st (rTr wf pcall0 cparams crypto codec tr qy)

noncomputable def FairU {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (task : ProofBuilder.AbstractTask AbstractLogServiceChild.Task) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) : Prop :=
  match task with
  | .stabilizeF => FairV wf pcall0 cparams crypto codec .stabilizeF st tr qy
  | .tickF => FairV wf pcall0 cparams crypto codec .tickF st tr qy
  | .extraF (.slotF x n) =>
    AbstractLogServiceChild.FairSlotI st (nextState wf pcall0 cparams crypto codec st tr qy) x n
  | .extraF _ => True

def CoreInvar {M P1 P2 P4 : Type} (_codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) : Prop :=
  CoreView.InvarS (coreSt st)

def CoreStepOk {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) : Prop :=
  CoreInvar codec st ∧
  ProofBuilder.QueryValidity crypto codec
    ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp crypto codec
      pcall0) st tr.base qy

def TaskAtV {M P1 P2 P4 Nonce ES2 ET2 N2 Task2 Prefix : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (invar : Cryptosystem Nonce → Codec.Bytes (Message M) → State P1 P2 P4 → Prop)
    (less : Order.T Prefix)
    (refst : Codec.Bytes (Message M) → State P1 P2 P4 → ES2)
    (refn : Codec.Bytes (Message M) → State P1 P2 P4 → NodeID → Node → N2)
    (reftr : Cryptosystem Nonce → Codec.Bytes (Message M) → State P1 P2 P4 →
      Transition P1 P2 P4 Nonce → Option Query → ET2)
    (measure : Codec.Bytes (Message M) → Task2 → State P1 P2 P4 →
      Prefix × ProofBuilder.AbstractTask AbstractLogServiceChild.Task)
    (fair2 : Task2 → ProofBuilder.AbstractState ES2 N2 →
      AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce ET2 → Prop)
    (cond2 : ProofBuilder.AbstractState ES2 N2 →
      AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce ET2 → Prop)
    (atask : Task2) (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce)
    (query : Option Query) : Prop :=
  let vx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf
  invar crypto codec st ∧
  ProofBuilder.QueryValidity crypto codec (vx.Qyp crypto codec pcall0) st tr.base query ∧
  cond2 (ProofBuilder.semiInterpretStateExtra codec refst refn st)
    { base := tr.base, abs := reftr crypto codec st tr query } →
    let ast := ProofBuilder.semiInterpretStateExtra codec refst refn st
    let atr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce ET2 :=
      { base := tr.base, abs := reftr crypto codec st tr query }
    let st' := nextState wf pcall0 cparams crypto codec st tr query
    let (amu, ctask) := measure codec atask st
    let (amu', ctask') := measure codec atask st'
    fair2 atask ast atr ∨
    less amu' amu ∨
    (¬ FairU wf pcall0 cparams crypto codec ctask st tr query ∧ amu = amu' ∧ ctask = ctask')

def IsLogMsg {M : Type} (codec : Codec.Bytes (Message M))
    (msg : Runtime.Message) : Prop :=
  let u := codec.dec msg
  match u with
  | some (.view (.view _)) => True
  | _ => False

def IsMCMsg {M : Type} (codec : Codec.Bytes (Message M))
    (msg : Runtime.Message) : Prop :=
  let u := codec.dec msg
  match u with
  | some (.view (.client _)) => True
  | _ => False

def IsEPMsg {M : Type} (codec : Codec.Bytes (Message M))
    (msg : Runtime.Message) : Prop :=
  let u := codec.dec msg
  match u with
  | some (.client _) => True
  | _ => False

noncomputable def stepCtx {M P1 P2 P4 Nonce : Type}
    (tr : Transition P1 P2 P4 Nonce) : ReplicatedLogServiceAPI.Context :=
  match tr.base with
  | .local_ _ ctx _ => ctx
  | .global _ => ProofBuilder.Sig.ctx0
          (LedgerLogService.sig
          (PrivParams := ReplicatedLogServiceImplementation.PrivateParameters)
          (Codec.Bytes (Message M) → LedgerLogService.PrivateCall
            (Private P1 P2 P4))
          (Private P1 P2 P4) (Message M))

def stepCheck {P1 P2 P4 Nonce : Type} (tr : Transition P1 P2 P4 Nonce) :
    ReplicatedLogServiceAPI.CheckQ :=
  match tr.base with
  | .local_ _ ctx _ => ctx.checkRequest
  | .global _ => fun _ => RuntimeLibrary.futureNone

noncomputable def cCtx {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (tr : Transition P1 P2 P4 Nonce) (qy : Query) : Context :=
  match tr.base with
  | .local_ _ ctx _ =>
    ReplicatedLogServiceImplementation.contextHelper wf codec
      (EnumeratedNetwork.transitionEvent crypto tr.base) (qv qy) ctx
  | .global _ =>
    ReplicatedLogServiceImplementation.contextHelper wf codec
      (EnumeratedNetwork.transitionEvent crypto tr.base) (qv qy) (ProofBuilder.Sig.ctx0
          (LedgerLogService.sig
          (PrivParams := ReplicatedLogServiceImplementation.PrivateParameters)
          (Codec.Bytes (Message M) → LedgerLogService.PrivateCall
            (Private P1 P2 P4))
          (Private P1 P2 P4) (Message M)))

def NodeViews {P1 P2 P4 : Type} (st : State P1 P2 P4) (id : NodeID) : Prop :=
  (lSt st).nodes.length = st.nodes.length ∧
    (mSt st).nodes.length = st.nodes.length ∧
  (eSt st).nodes.length = st.nodes.length ∧
  (lSt st).nodes[id]! = some st.nodes[id]!.get!.first.first ∧
  (mSt st).nodes[id]! = some (CoreView.mergeNode st.nodes[id]!.get!.first.second) ∧
  (eSt st).nodes[id]! = some st.nodes[id]!.get!.second

def certX {P1 : Type} (lpcall : AbstractLog.PrivateCall P1) (priv : P1)
    (num : SeqNum) (e kind : Nat) (cert : ValueCertificate) :
    Option ViewValue :=
  lpcall.certx priv num e kind cert

def certXQ {P1 : Type} (lpcall : AbstractLog.PrivateCall P1) (priv : P1)
    (num : SeqNum) (e : Nat) (kind : Nat) (cert : ValueCertificate) :
    RuntimeLibrary.FutureOption ViewValue :=
  fun () => certX lpcall priv num e kind cert

noncomputable def stateCP {P1 P2 : Type} (lpcall : AbstractLog.PrivateCall P1)
    (priv : P1) (mpcall : AbstractCore.PrivateCall P2) (mpriv : P2) (w : Nat) :
    EpochMultiviewAPI.CheckPayloadAtQ :=
  fun (epoch : Nat) (pay : Runtime.Message) => fun () =>
    let os := SummaryCodec.decode pay
    decide (os.isSome = true ∧
      (mpcall.ckcheck mpriv os.get!.ckpt os.get!.ckcert).isSome = true ∧
      ∀ i : Nat, i < os.get!.entries.length →
        (os.get!.entries[i]!).epoch ≤ epoch ∧
        (os.get!.ckpt ≤ (os.get!.entries[i]!).slot ∧
          (os.get!.entries[i]!).slot < os.get!.ckpt + w ∧
          (i + 1 < os.get!.entries.length →
            (os.get!.entries[i]!).slot < (os.get!.entries[i + 1]!).slot)) ∧
        (certX lpcall priv (os.get!.entries[i]!).slot
          (os.get!.entries[i]!).epoch
          (os.get!.entries[i]!).kind (os.get!.entries[i]!).cert).isSome = true)

def stateU (chk : ReplicatedLogServiceAPI.CheckQ) : LogAPI.UnsealQ :=
  fun (pf : ViewProof) => fun () =>
    (ReplicatedLogServiceImplementation.batchUnseal (fun q => chk q ())
      pf).map some

noncomputable def stateCE {P1 P2 P4 : Type}
    (epcall : AbstractEpochs.PrivateCall P4) (epriv : P4)
    (lpcall : AbstractLog.PrivateCall P1) (lpriv : P1)
    (mpcall : AbstractCore.PrivateCall P2) (mpriv : P2) (w : Nat) :
      LogAPI.CheckEpochQ :=
  fun (e : Nat) (pf : ViewProof) => fun () =>
    decide (epcall.Check epriv (stateCP lpcall lpriv mpcall mpriv w) e pf)

noncomputable def stateMerge {P4 : Type}
    (epcall : AbstractEpochs.PrivateCall P4) (epriv : P4) : LogAPI.MergeQ :=
  fun (e : Nat) (pf : ViewProof) => AbstractEpochs.mergeOf epcall epriv e pf

noncomputable def stateCEW {P1 P2 P4 : Type}
    (epcall : AbstractEpochs.PrivateCall P4)
    (epriv : P4) (lpcall : AbstractLog.PrivateCall P1) (lpriv : P1)
    (mpcall : AbstractCore.PrivateCall P2) (mpriv : P2) (w : Nat) :
      LogAPI.CheckEpochQ :=
  fun (e : Nat) (pf : ViewProof) => fun () =>
    let p := RuntimeLibrary.unpackPair pf
    decide (p.isSome = true ∧
      epcall.Check epriv (stateCP lpcall lpriv mpcall mpriv w) e p.get!.1 ∧
      (mpcall.ckcheck mpriv
        (ReplicatedLogServiceImplementation.unpackCK p.get!.2).1
        (ReplicatedLogServiceImplementation.unpackCK p.get!.2).2).isSome = true)

noncomputable def stateMergeW {P4 : Type}
    (epcall : AbstractEpochs.PrivateCall P4) (epriv : P4)
    (window : SeqNum) : LogAPI.MergeQ :=
  fun (e : Nat) (pf : ViewProof) =>
    let p := RuntimeLibrary.unpackPair pf
    if p.isNone then
      none
    else
      let om := AbstractEpochs.mergeOf epcall epriv e p.get!.1
      if om.isNone then none
      else some
            { om.get! with limit := (ReplicatedLogServiceImplementation.unpackCK
                            p.get!.2).1 + window }

def edgeUnseal (chk : ReplicatedLogServiceAPI.CheckQ) : LogAPI.UnsealQ :=
  ReplicatedLogServiceImplementation.unseal_ chk

def edgeCheckEpoch (qy : Query) : LogAPI.CheckEpochQ :=
  qy.second.checkEpoch
    (ReplicatedLogServiceImplementation.checkSummary qy.first.first
      (mqy qy))

def edgeMerge (qy : Query) : LogAPI.MergeQ :=
  qy.second.merge

def edgeCheckW (qy : Query) : LogAPI.CheckEpochQ :=
  ReplicatedLogServiceImplementation.checkWithin (edgeCheckEpoch qy)
    qy.first.second.first.checkCheckpoint

def edgeMergeW (qy : Query) : LogAPI.MergeQ :=
  ReplicatedLogServiceImplementation.mergeWithin (edgeMerge qy)
    (qy.first.second.first.window ())

def decision0 (qy : Query) (chk : ReplicatedLogServiceAPI.CheckQ) :
    ExecutionLedger.Decision :=
  qy.first.first.nowCommit (edgeUnseal chk) (edgeCheckW qy) (edgeMergeW qy)

def decision {M : Type} (codec : Codec.Bytes (Message M))
    (evt : Event) (qy : Query) (chk : ReplicatedLogServiceAPI.CheckQ) :
    ExecutionLedger.Decision :=
  if (decision0 qy chk).isSome then decision0 qy chk
  else ReplicatedLogServiceImplementation.fetchedDecision codec
                                 evt qy.first.first

def stateFetched {M P1 : Type} (lpcall : AbstractLog.PrivateCall P1)
    (lpriv : P1) (codec : Codec.Bytes (Message M)) (evt : Event) :
      ExecutionLedger.Decision :=
  let om := ReplicatedLogServiceImplementation.clientMessage codec evt
  match om with
  | some (.first (.decision num depoch dcert)) =>
    let ocert := ProtocolDefinitions.decodeValueCertificate dcert
    if ocert.isSome then
      let v := certX lpcall lpriv num depoch 1 ocert.get!
      if v.isSome then some (num, v.get!) else none
    else
      none
  | _ => none

noncomputable def stateDecision {M P1 P2 P4 : Type}
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (priv : Private P1 P2 P4) (id : NodeID) (evt : Event)
    (chk : ReplicatedLogServiceAPI.CheckQ) : ExecutionLedger.Decision :=
  let ex := priv.1
  let lpcall := pcall0.first.first (logCodec codec)
  let mpcall := mpc pcall0 codec
  let epcall := pcall0.second (epochCodec codec)
  let lp := ex.first.first.priv
  let com :=
    match evt with
    | .message msg _ =>
      if IsLogMsg codec msg then
        AbstractLog.commitAt lpcall lp id evt
          (stateU chk)
          (stateCEW epcall ex.second.priv lpcall lp mpcall ex.first.second.first.priv
            ex.first.second.second.params.window)
          (stateMergeW epcall ex.second.priv ex.first.second.second.params.window)
      else none
    | _ => none
  if com.isSome then com else stateFetched lpcall lp codec evt

noncomputable def stateDecisionQ {M P1 P2 P4 : Type}
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (priv : Private P1 P2 P4) (id : NodeID) (evt : Event)
    (chk : ReplicatedLogServiceAPI.CheckQ) : ExecutionLedger.Decision :=
  stateDecision pcall0 codec priv id evt chk

noncomputable def stateAdopting {M P1 P2 P4 : Type}
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (priv : Private P1 P2 P4) (id : NodeID) (evt : Event) :
    Option (Nat × ViewProof) :=
  let ex := priv.1
  let lpcall := pcall0.first.first (logCodec codec)
  let mpcall := mpc pcall0 codec
  let epcall := pcall0.second (epochCodec codec)
  let cp := stateCP lpcall ex.first.first.priv mpcall ex.first.second.first.priv
    ex.first.second.second.params.window
  let c0 := AbstractEpochs.certificateAt epcall ex.second.priv cp id evt
  let c := if c0.isSome then c0 else
    ReplicatedLogServiceImplementation.learnedCert codec evt
      (fun e pf => fun () => decide (epcall.Check ex.second.priv cp e pf))
  if c.isSome && decide (c.get!.1 > priv.2[id]!.get!.first.second.second.epoch) then c
  else none

noncomputable def stateParts {M P1 P2 P4 : Type}
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (priv : Private P1 P2 P4) (id : NodeID) (evt : Event)
    (chk : ReplicatedLogServiceAPI.CheckQ) :
    ReplicatedLogServiceImplementation.StableParts :=
  let ex := priv.1
  let lpcall := pcall0.first.first (logCodec codec)
  let mpcall := mpc pcall0 codec
  let epcall := pcall0.second (epochCodec codec)
  { now := { get := fun _ => mpcall.nowstable ex.first.second.first.priv id evt },
    low := priv.2[id]!.get!.first.second.first.ledger.low,
    ck := fun n c => fun () => AbstractLogManager.ckAt (lpc pcall0 codec)
      ex.first.second.first.priv priv.2[id]!.get!.first.second.first n c,
    adopting := fun _ => stateAdopting pcall0 codec priv id evt,
    merge := fun e pf => AbstractEpochs.mergeOf epcall ex.second.priv e pf,
    ent := fun _ =>
      match evt with
      | .message msg sigs =>
        lpcall.entered (stateU chk)
          (stateCEW epcall ex.second.priv lpcall ex.first.first.priv mpcall
            ex.first.second.first.priv ex.first.second.second.params.window)
          (stateMergeW epcall ex.second.priv ex.first.second.second.params.window)
          ex.first.first.priv id msg sigs
      | _ => none }

noncomputable def stateStable {M P1 P2 P4 : Type}
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (priv : Private P1 P2 P4) (id : NodeID) (evt : Event)
    (chk : ReplicatedLogServiceAPI.CheckQ) :
    Option (SeqNum × List ExecutionLedger.Counter × Runtime.Message) :=
  (ReplicatedLogServiceImplementation.stableCore evt
    (stateParts pcall0 codec priv id evt chk)).map (fun s =>
      let cs := CheckpointCodec.decodeState s.2.2
      (s.1, cs.cnts, cs.snapshot))

noncomputable def interpretPrivateCall {M P1 P2 P4 : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) :
    LedgerLogService.PrivateCall (Private P1 P2 P4) :=
  { decision := stateDecisionQ pcall0 codec,
    stable := stateStable pcall0 codec }

def epochUnseal (checkCert : SeqNum → Nat → Nat → ValueCertificate →
      RuntimeLibrary.FutureOption ViewValue)
    (u : LogAPI.UnsealQ) (c : LogAPI.CheckEpochQ) (m : LogAPI.MergeQ)
    (num : SeqNum) (epoch : Nat) (pf : ViewProof) : AbstractLog.Unsealed :=
  let op := EpochProofCodec.decode pf
  if op.isNone || op.get!.epoch != epoch then
    none
  else
    let ep := op.get!
    let om := m epoch ep.cert
    if om.isNone || !c epoch ep.cert () then
      none
    else if num < om.get!.low || num ≥ om.get!.limit then
      none
    else if num ∈ om.get!.m then
      let entry := om.get!.m.get! num
      if ep.request.isSome then
        none
      else
        let v := checkCert num entry.epoch entry.kind entry.cert ()
        if v.isSome then some (v.get!, some entry.cert) else none
    else if ep.request.isNone then
      some (none, none)
    else
      let v := u ep.request.get! ()
      if v.isSome then some (v.get!, none) else none

def UnsealPinned {P1 : Type} (lpcall : AbstractLog.PrivateCall P1)
    (lst : AbstractLog.State P1) (checkCert : SeqNum → Nat → Nat →
      ValueCertificate → RuntimeLibrary.FutureOption ViewValue) : Prop :=
  ∀ (u : LogAPI.UnsealQ) (c : LogAPI.CheckEpochQ) (m : LogAPI.MergeQ)
    (num : SeqNum) (e : Nat) (pf : ViewProof),
    lpcall.unseal_ lst.extra.priv u c m num e pf =
      epochUnseal checkCert u c m num e pf

def RetiredMsg {P1 : Type} (lpcall : AbstractLog.PrivateCall P1)
    (lst : AbstractLog.State P1) (id : NodeID) (evt : Event) : Prop :=
  id < lst.nodes.length ∧ lst.nodes[id]!.isSome = true ∧
  match evt with
  | .message msg _ =>
    (lpcall.slotx msg).isSome = true ∧
        (lpcall.slotx msg).get! ∈ lst.nodes[id]!.get!.retired
  | _ => False

noncomputable def logRes {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) :
    Option (SeqNum × ViewValue) :=
  let ltr := lTr wf pcall0 cparams crypto codec st tr qy
  AbstractLog.commitCtx (pcall0.first.first (logCodec codec))
    st.extra.first.first.priv (EnumeratedNetwork.transitionEvent crypto ltr.base) ltr

def aState {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4) :
    LedgerLogService.State (Private P1 P2 P4) :=
  ProofBuilder.semiInterpretStateExtra codec (interpretExtra wf)
    (interpretNode wf) st

def flags (n : AbstractLog.Node) : Set (SeqNum × Nat × ViewValue) :=
  n.flags

def pfs {P1 : Type} (x : AbstractLog.ExtraState P1) :
    Set (SeqNum × Nat × ViewProof × ViewValue) :=
  x.pfs

def honestPart {N : Type} (nodes : List (Option N)) : Partition.T :=
  nodes.map Option.isSome

theorem honestPart_spec {N : Type} (nodes : List (Option N)) :
    (honestPart nodes).length = nodes.length := by
  simp [honestPart]

def setPart (s : Finset NodeID) (n : Nat) : Partition.T :=
  Dafny.Seq.gen n (fun i : Fin n => decide (i.val ∈ s))

def SlotsKeyed (md : SummaryCodec.Merged) : Prop :=
  ∀ n, n ∈ md.m → (md.m.get! n).slot = n

def CertAgreesFlags {P1 : Type} (lst : AbstractLog.State P1)
    (checkCert : SeqNum → Nat → Nat → ValueCertificate →
      RuntimeLibrary.FutureOption ViewValue) : Prop :=
  ∀ (num : SeqNum) (e kind : Nat) (cert : ValueCertificate)
    (h : NodeID) (y : ViewValue),
    (checkCert num e kind cert ()).isSome = true ∧ h < lst.nodes.length ∧
      lst.nodes[h]!.isSome = true ∧ (num, e, y) ∈ flags lst.nodes[h]!.get! →
    (checkCert num e kind cert ()).get! = y

def CertAdmitted {P1 : Type} (lst : AbstractLog.State P1)
    (checkCert : SeqNum → Nat → Nat → ValueCertificate →
      RuntimeLibrary.FutureOption ViewValue) : Prop :=
  ∀ (num : SeqNum) (e kind : Nat) (cert : ValueCertificate),
    (checkCert num e kind cert ()).isSome = true →
    (num, e, (checkCert num e kind cert ()).get!) ∈ lst.extra.props

def UnsealsTo (checkCert : SeqNum → Nat → Nat → ValueCertificate →
      RuntimeLibrary.FutureOption ViewValue)
    (u : LogAPI.UnsealQ) (c : LogAPI.CheckEpochQ) (m : LogAPI.MergeQ)
    (num : SeqNum) (e : Nat) (pf : ViewProof) (v : ViewValue) : Prop :=
  let r := epochUnseal checkCert u c m num e pf
  r.isSome = true ∧ r.get!.1 = v

def constUnseal (w : ViewValue) : LogAPI.UnsealQ :=
  fun (_ : ViewProof) => fun () => some w

def PropsSealedQ {P1 : Type} (lst : AbstractLog.State P1)
    (checkCert : SeqNum → Nat → Nat → ValueCertificate →
      RuntimeLibrary.FutureOption ViewValue)
    (c : LogAPI.CheckEpochQ) (m : LogAPI.MergeQ) : Prop :=
  ∀ p, p ∈ lst.extra.props →
    ∃ pf : ViewProof,
      UnsealsTo checkCert (constUnseal p.2.2) c m p.1 p.2.1 pf p.2.2

def PfsSealed {P1 : Type} (lst : AbstractLog.State P1)
    (checkCert : SeqNum → Nat → Nat → ValueCertificate →
      RuntimeLibrary.FutureOption ViewValue)
    (u : LogAPI.UnsealQ) (c : LogAPI.CheckEpochQ) (m : LogAPI.MergeQ) : Prop :=
  ∀ p, p ∈ pfs lst.extra →
    let r := epochUnseal checkCert u c m p.1 p.2.1 p.2.2.1
    r.isSome = true ∧ r.get!.1 = p.2.2.2

def CastCoversAt (cast : Runtime.Message) (flags : Set
        (SeqNum × Nat × ViewValue)) (e : Nat) : Prop :=
  let os := SummaryCodec.decode cast
  os.isSome = true ∧
  ∀ f, f ∈ flags ∧ f.2.1 ≤ e ∧ f.1 ≥ os.get!.ckpt →
    ∃ i : Nat, i < os.get!.entries.length ∧ (os.get!.entries[i]!).slot = f.1 ∧
      f.2.1 ≤ (os.get!.entries[i]!).epoch

def CastCovers {P1 P4 : Type} (lst : AbstractLog.State P1)
    (est : AbstractEpochs.State P4) : Prop :=
  ∀ (e : Nat) (h : NodeID),
    h < lst.nodes.length ∧ lst.nodes[h]!.isSome = true ∧
      h ∈ est.extra.cast e →
    CastCoversAt ((est.extra.cast e).get! h) (flags lst.nodes[h]!.get!) e

def IXFacts {P1 P4 : Type} (lst : AbstractLog.State P1)
    (epcall : AbstractEpochs.PrivateCall P4) (est : AbstractEpochs.State P4)
    (log : LogAPI.Query) (mc : CoreAPI.Query)
    (ep : EpochMultiviewAPI.Query) (u : LogAPI.UnsealQ) : Prop :=
  est.nodes.length = lst.nodes.length ∧
  (∀ i : Nat, i < lst.nodes.length → est.nodes[i]!.isSome =
      lst.nodes[i]!.isSome) ∧
  Quorum.supermajority lst.nodes.length
    (Partition.count (honestPart lst.nodes)) = true ∧
  CertAgreesFlags lst log.checkCert ∧
  CertAdmitted lst log.checkCert ∧
  PfsSealed lst log.checkCert u (ReplicatedLogServiceImplementation.checkWithin
      (ep.checkEpoch (ReplicatedLogServiceImplementation.checkSummary log mc))
        mc.checkCheckpoint)
    (ReplicatedLogServiceImplementation.mergeWithin ep.merge (mc.window ())) ∧
  PropsSealedQ lst log.checkCert
    (ReplicatedLogServiceImplementation.checkWithin
      (ep.checkEpoch (ReplicatedLogServiceImplementation.checkSummary log mc))
        mc.checkCheckpoint)
    (ReplicatedLogServiceImplementation.mergeWithin ep.merge (mc.window ())) ∧
  (∀ (cp : EpochMultiviewAPI.CheckPayloadAtQ) (e : Nat) (pf : ViewProof),
    (ep.checkEpoch cp e pf () = true ↔ epcall.Check est.extra.priv cp e pf)) ∧
  (∀ (e : Nat) (pf : ViewProof),
    ep.merge e pf = AbstractEpochs.mergeOf epcall est.extra.priv e pf) ∧
  AbstractEpochs.CheckSecure epcall est ∧
  CastCovers lst est ∧
  (∀ (e : Nat) (h : NodeID),
    h < est.nodes.length ∧ est.nodes[h]!.isSome = true ∧
      h ∈ est.extra.cast e →
    e ∈ est.nodes[h]!.get!.voted)

def FlagsCounted {P1 P4 : Type} (lst : AbstractLog.State P1)
    (est : AbstractEpochs.State P4) (dest : NodeID) (stop : Nat → Bool)
    (fa : Partition.T) (num : SeqNum) (w : Nat) (x : ViewValue) : Prop :=
  fa.length = lst.nodes.length ∧
  Quorum.majority (Partition.count (honestPart lst.nodes))
    (Partition.count fa) = true ∧
  (∀ i : Nat, i < fa.length ∧ fa[i]! = true → lst.nodes[i]!.isSome = true ∧
    ((num, w, x) ∈ flags lst.nodes[i]!.get! ∨ (i = dest ∧ ¬ stop w = true))) ∧
  (dest < est.nodes.length ∧ est.nodes[dest]!.isSome = true →
    ∀ e e' : Nat, e ∈ est.nodes[dest]!.get!.voted ∧ e' ≤ e → stop e' = true)

def CastFold (wf : Runtime.Message → Bool) (lg : SeqNum → Option ViewValue)
    (size : Nat) (c : SeqNum × List ExecutionLedger.Counter ×
        Runtime.Message) : Prop :=
  c.2.1.length = size ∧
  (∀ n : Nat, n < c.1 → Dafny.IMap.Mem lg n) ∧
  (∀ src : Nat, src < size → c.2.1[src]! =
      ((fold wf lg size c.1).done[src]!).length)

def CastsFold {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (st : State P1 P2 P4) : Prop :=
  ∀ c, c ∈ checkpointsOf st →
    CastFold wf st.extra.first.first.log (issuers st) c

def CastsBelow {P1 P2 P4 : Type} (st : State P1 P2 P4) : Prop :=
  (∀ n : SeqNum, Dafny.IMap.Mem st.extra.first.second.first.ckcast n) ∧
  (∀ (n : SeqNum) (h : NodeID),
    h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
      h ∈ (st.extra.first.second.first.ckcast n).get! →
    n ≤ st.nodes[h]!.get!.first.second.first.ledger.exec)

def RetiredBelow {P1 P2 P4 : Type} (st : State P1 P2 P4) : Prop :=
  ∀ (h : NodeID) (n : SeqNum),
    h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
      n ∈ st.nodes[h]!.get!.first.first.retired →
    n < st.nodes[h]!.get!.first.second.first.ledger.low

def VotesIncomplete {P1 P2 P4 : Type} (st : State P1 P2 P4) : Prop :=
  CastsAgreeR st →
    ∀ h c : Nat, h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
        c > st.nodes[h]!.get!.first.second.first.ledger.low →
      ∃ h0 : NodeID, h0 < st.nodes.length ∧ st.nodes[h0]!.isSome = true ∧
        h0 ∉ AbstractLogManager.votes st.nodes[h]!.get!.first.second.first c

def CastsCanon {P1 P2 P4 : Type} (st : State P1 P2 P4) : Prop :=
  ∀ (n : SeqNum) (h : NodeID), Dafny.IMap.Mem st.extra.first.second.first.ckcast n ∧
      h ∈ (st.extra.first.second.first.ckcast n).get! →
    (st.extra.first.second.first.ckcast n).get!.get! h = CheckpointCodec.encodeState
        (CheckpointCodec.decodeState
          ((st.extra.first.second.first.ckcast n).get!.get! h))

def CkInvar {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (st : State P1 P2 P4) : Prop :=
  CastsFold wf st ∧
  CastsBelow st ∧
  RetiredBelow st ∧
  CastsCanon st ∧
  VotesIncomplete st

def HonestSuper {P1 P2 P4 : Type} (st : State P1 P2 P4) : Prop :=
  Quorum.supermajority st.nodes.length (Partition.count (honestPart st.nodes)) =
    true

def TopCovers {P1 P2 P4 : Type} (st : State P1 P2 P4) : Prop :=
  ∀ h : NodeID, h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
    st.nodes[h]!.get!.first.second.second.epoch ≤ st.nodes[h]!.get!.first.second.second.top ∧
    (∀ e, e ∈ st.nodes[h]!.get!.second.voted →
        e ≤ st.nodes[h]!.get!.first.second.second.top)

def CastIsVoted {P1 P2 P4 : Type} (st : State P1 P2 P4) : Prop :=
  ∀ (h : NodeID) (e : Nat), h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
    (h ∈ st.extra.second.cast e ↔ e ∈ st.nodes[h]!.get!.second.voted)

def SlotsCover {P1 P2 P4 : Type} (st : State P1 P2 P4) : Prop :=
  ∀ h : NodeID, h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
    ∀ n, n ∈ st.nodes[h]!.get!.first.first.active →
      n < st.nodes[h]!.get!.first.second.second.slots

def CastCoversJ {P1 P2 P4 : Type} (st : State P1 P2 P4) : Prop :=
  ∀ (e : Nat) (h : NodeID),
    h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
      h ∈ st.extra.second.cast e →
    CastCoversAt ((st.extra.second.cast e).get! h)
      (flags st.nodes[h]!.get!.first.first) e

def IXInvar {P1 P2 P4 : Type} (st : State P1 P2 P4) : Prop :=
  HonestSuper st ∧
  TopCovers st ∧
  CastIsVoted st ∧
  SlotsCover st ∧
  CastCoversJ st

def stepAdopting {M : Type} (codec : Codec.Bytes (Message M)) (evt : Event)
    (qy : Query) : Option (Nat × ViewProof) :=
  let cp := ReplicatedLogServiceImplementation.checkSummary qy.first.first
    (mqy qy)
  ReplicatedLogServiceImplementation.adopting codec evt (mqy qy)
    qy.second cp (qy.second.checkEpoch cp)

def stepEnt (qy : Query) (chk : ReplicatedLogServiceAPI.CheckQ) :
    Option (SeqNum × Nat × ViewProof) :=
  qy.first.first.nowEntered (edgeUnseal chk) (edgeCheckW qy) (edgeMergeW qy)

def stepEpoch {M : Type} (codec : Codec.Bytes (Message M)) (evt : Event)
    (qy : Query) : Nat :=
  let adopting := stepAdopting codec evt qy
  if adopting.isSome then adopting.get!.1 else qy.first.second.second.epoch ()

def stepTop {M : Type} (codec : Codec.Bytes (Message M)) (evt : Event)
    (qy : Query) : Nat :=
  let epoch := stepEpoch codec evt qy
  if epoch > qy.first.second.second.top () then epoch else qy.first.second.second.top ()

def wake {M : Type} (codec : Codec.Bytes (Message M))
    (evt : Event) (qy : Query) : Option Nat :=
  let epoch0 := qy.first.second.second.epoch ()
  if !(match evt with | .timeout _ => true | _ => false) &&
      (stepAdopting codec evt qy).isNone &&
        qy.first.second.second.suspected () > epoch0 &&
      !qy.second.voted epoch0 then
    some epoch0
  else
    none

def voting {M : Type} (codec : Codec.Bytes (Message M))
    (evt : Event) (qy : Query) : Option Nat :=
  let wake := ReplicatedLogServiceRestriction.wake codec evt qy
  if wake.isSome && !ReplicatedLogServiceImplementation.epochMessage codec evt then wake
  else qy.second.nowVote
                                                                                     (ReplicatedLogServiceImplementation.checkSummary qy.first.first (mqy qy))

def logKey {M : Type} (codec : Codec.Bytes (Message M))
    (msg : Runtime.Message) : Option SeqNum :=
  let u := (logCodec codec).dec msg
  match u with
  | some uv => some uv.1
  | none => none

def FlagsActive (node : AbstractLog.Node) : Prop :=
  ∀ f, f ∈ flags node ∧ f.1 ∉ node.retired → f.1 ∈ node.active

def SummaryCovers (node : AbstractLog.Node) (summary : SeqNum → SeqNum → Nat →
      List SummaryCodec.Entry) : Prop :=
  AbstractLog.SummaryCoversFlags node summary

def stepExpected {M : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (Message M)) (evt : Event) (qy : Query)
    (chk : ReplicatedLogServiceAPI.CheckQ) : CoreAPI.ExpectedQ :=
  ReplicatedLogServiceImplementation.expected wf (mqy qy)
    (match evt with | .message _ _ => true | _ => false)
    (decision codec evt qy chk)

def stepHeld {M : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (Message M)) (evt : Event) (qy : Query)
    (ctx : ReplicatedLogServiceAPI.Context) : ReplicatedLogServiceImplementation.Held :=
  let e := stepExpected wf codec evt qy ctx.checkRequest
  let h0 := (qy.first.second.second.heldBatch e).head?
  if h0.isSome then h0 else qy.first.second.second.admitting e wf
    (ReplicatedLogServiceImplementation.offer (mqy qy) ctx)

def stepRest {M : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (Message M)) (evt : Event) (qy : Query)
    (chk : ReplicatedLogServiceAPI.CheckQ) :
    List (ProtocolDefinitions.Value × ViewProof × CoreAPI.Key) :=
  ReplicatedLogServiceImplementation.capRest (qy.first.second.second.maxBatch ())
    ((qy.first.second.second.heldBatch (stepExpected wf codec evt qy chk)).drop 1)

def stepEcert {M : Type} (codec : Codec.Bytes (Message M))
    (evt : Event) (qy : Query) : ViewProof :=
  let adopting := stepAdopting codec evt qy
  if adopting.isSome then adopting.get!.2 else qy.first.second.second.ecert ()

def stepLeads {M : Type} (codec : Codec.Bytes (Message M)) (evt : Event)
    (qy : Query) : Bool :=
  let epoch := stepEpoch codec evt qy
  let stop := ReplicatedLogServiceImplementation.stop qy.second
    (stepTop codec evt qy) (voting codec evt qy)
  !(match evt with | .timeout _ => true | _ => false) &&
    qy.first.second.second.leads epoch && !stop epoch

def stepOm {M : Type} (codec : Codec.Bytes (Message M))
    (evt : Event) (qy : Query) : Option SummaryCodec.Merged :=
  if stepLeads codec evt qy || (stepAdopting codec evt qy).isSome then
    qy.second.merge (stepEpoch codec evt qy) (stepEcert codec evt qy)
  else none

def stepStable {M : Type} (codec : Codec.Bytes (Message M))
    (evt : Event) (qy : Query) (chk : ReplicatedLogServiceAPI.CheckQ) :
    Option (SeqNum × Runtime.Message × Runtime.Message) :=
  ReplicatedLogServiceImplementation.stableOf codec evt (mqy qy)
    (stepOm codec evt qy) (stepAdopting codec evt qy).isSome (stepEnt qy chk)

def stepCertified {M : Type} (codec : Codec.Bytes (Message M))
    (evt : Event) (qy : Query) (chk : ReplicatedLogServiceAPI.CheckQ) :
    Option (SeqNum × Runtime.Message) :=
  ReplicatedLogServiceImplementation.certifiedOf (mqy qy)
    (stepOm codec evt qy) (stepEnt qy chk)
    (stepStable codec evt qy chk)

def stepLedger0 {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4) (id : NodeID)
    (evt : Event) (qy : Query) (chk : ReplicatedLogServiceAPI.CheckQ) : ExecutionLedger.Ledger :=
  (ExecutionLedger.step wf (issuers st) (period st)
    st.nodes[id]!.get!.first.second.first.ledger (decision codec evt qy chk)
      (match evt with | .message _ _ => true | _ => false)).1

noncomputable def stepLedger {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID)
    (evt : Event) (qy : Query) (chk : ReplicatedLogServiceAPI.CheckQ) : ExecutionLedger.Ledger :=
  LeafStep.ledgerAfter (lpc pcall0 codec)
    st.extra.first.second.first.priv
    (stepLedger0 wf codec st id evt qy chk) (stepStable codec evt qy chk)

def StepStabilizes {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event) (qy : Query)
    (chk : ReplicatedLogServiceAPI.CheckQ) : Prop :=
  LeafStep.Stabilizes (lpc pcall0 codec)
    st.extra.first.second.first.priv
    st.nodes[id]!.get!.first.second.first.ledger.low (stepStable codec evt qy chk)

def stepCast {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4) (id : NodeID)
    (evt : Event) (qy : Query) (chk : ReplicatedLogServiceAPI.CheckQ) (snapshot : Runtime.Message) :
    Option (SeqNum × List ExecutionLedger.Counter × Runtime.Message) :=
  let xn := st.nodes[id]!.get!.first.second.first.ledger
  let l := stepLedger0 wf codec st id evt qy chk
  if !(match evt with | .timeout _ => true | _ => false) &&
      ExecutionLedger.reaches xn l (period st) && decide (l.exec > l.low) then
    some (l.exec, ExecutionLedger.counters l (issuers st), snapshot)
  else
    none

def stepLeading {M : Type} (codec : Codec.Bytes (Message M))
    (evt : Event) (qy : Query) : Bool :=
  let epoch := stepEpoch codec evt qy
  let stop := ReplicatedLogServiceImplementation.stop qy.second
    (stepTop codec evt qy) (voting codec evt qy)
  qy.first.second.second.leads epoch && !stop epoch

def stepKraise {M : Type} (codec : Codec.Bytes (Message M))
    (evt : Event) (qy : Query) : Bool :=
  (stepOm codec evt qy).isSome &&
    decide ((stepOm codec evt qy).get!.low > qy.first.second.first.low ())

def stepKlead {M : Type} (codec : Codec.Bytes (Message M))
    (evt : Event) (qy : Query) : SeqNum :=
  if stepKraise codec evt qy then (stepOm codec evt qy).get!.low
  else qy.first.second.first.low ()

def stepKcert {M : Type} (codec : Codec.Bytes (Message M))
    (evt : Event) (qy : Query) : Runtime.Message :=
  if stepKraise codec evt qy then (stepOm codec evt qy).get!.lowcert
  else qy.first.second.first.stableCert ()

def stepLimit {M : Type} (codec : Codec.Bytes (Message M))
    (evt : Event) (qy : Query) : SeqNum :=
  stepKlead codec evt qy + qy.first.second.first.window ()

def stepBehind {M : Type} (codec : Codec.Bytes (Message M))
    (evt : Event) (qy : Query) : Bool :=
  let om := stepOm codec evt qy
  let leading := stepLeading codec evt qy
  let omb := if om.isSome || !leading then om
    else qy.second.merge (stepEpoch codec evt qy) (stepEcert codec evt qy)
  let lag := match evt with
    | .timeout _ => decide (qy.first.second.second.wm () > qy.first.second.first.low ())
    | _ => false
  decide (qy.first.second.first.hi () > qy.first.second.first.progress ()) || lag ||
    (leading && omb.isSome && decide (omb.get!.hi ≥ stepLimit codec evt qy))

def stepStart {M : Type} (codec : Codec.Bytes (Message M))
    (evt : Event) (qy : Query) : SeqNum :=
  let om := stepOm codec evt qy
  if om.isSome then ReplicatedLogServiceImplementation.max_
                     (qy.first.second.first.progress ())
                     om.get!.low else qy.first.second.first.progress ()

def stepPayCert {M : Type} (codec : Codec.Bytes (Message M))
    (evt : Event) (qy : Query) : ViewProof :=
  ReplicatedLogServiceImplementation.payCert (stepEcert codec evt qy)
    (stepKlead codec evt qy) (stepKcert codec evt qy)

def stepFslot {M : Type} (codec : Codec.Bytes (Message M))
    (evt : Event) (qy : Query) : SeqNum :=
  let om := stepOm codec evt qy
  LogImplementation.freshFrom
    (ReplicatedLogServiceImplementation.wokenOrMerged (mqy qy) om)
    (stepStart codec evt qy)
    (ReplicatedLogServiceImplementation.budgetWithin (mqy qy) om)

def stepFill {M : Type} (codec : Codec.Bytes (Message M))
    (evt : Event) (qy : Query) : SeqNum :=
  let om := stepOm codec evt qy
  if om.isSome && decide (om.get!.hi > qy.first.second.first.hi ()) then
    om.get!.hi else qy.first.second.first.hi ()

def stepUnderCap {M : Type} (codec : Codec.Bytes (Message M)) (evt : Event)
    (qy : Query) (ctx : ReplicatedLogServiceAPI.Context) : Bool :=
  ReplicatedLogServiceImplementation.underCap (mqy qy)
    (stepOm codec evt qy) (qy.first.second.first.progress ()) (stepFslot codec evt qy)
    (ReplicatedLogServiceImplementation.heldCopy (mqy qy) ctx ||
      ReplicatedLogServiceImplementation.selfFetch codec (mqy qy) evt)

def stepRepro {M : Type} (codec : Codec.Bytes (Message M))
    (evt : Event) (qy : Query) : List LogAPI.Proposal :=
  let om := stepOm codec evt qy
  if stepLeads codec evt qy && om.isSome then
    ReplicatedLogServiceImplementation.reproposals qy.first.first om.get!
      (stepStart codec evt qy) (stepLimit codec evt qy)
      (ReplicatedLogServiceImplementation.woken (mqy qy))
        (stepEpoch codec evt qy) (stepPayCert codec evt qy)
  else
    []

def stepFresh {M : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (Message M)) (evt : Event) (qy : Query)
    (ctx : ReplicatedLogServiceAPI.Context) : List LogAPI.Proposal :=
  let dropped := (ReplicatedLogServiceImplementation.slotOf codec evt).isSome &&
    (LogImplementation.proposalAt (stepRepro codec evt qy)
        (ReplicatedLogServiceImplementation.slotOf codec evt).get!).isSome
  if stepLeads codec evt qy && (stepAdopting codec evt qy).isNone &&
      !stepKraise codec evt qy && !dropped &&
      (decide (stepFslot codec evt qy < stepLimit codec evt qy) &&
        stepUnderCap codec evt qy ctx) then
    ReplicatedLogServiceImplementation.freshProposal (stepHeld wf codec evt qy ctx)
      (stepRest wf codec evt qy ctx.checkRequest) (stepFslot codec evt qy)
        (stepFill codec evt qy) (stepEpoch codec evt qy)
        (stepPayCert codec evt qy)
  else
    []

def stepReqat {M : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (Message M)) (evt : Event) (qy : Query)
    (ctx : ReplicatedLogServiceAPI.Context) : Option (SeqNum × CoreAPI.Key) :=
  let held := stepHeld wf codec evt qy ctx
  if (stepFresh wf codec evt qy ctx).length > 0 && held.isSome then
    some (stepFslot codec evt qy, held.get!.2.2)
  else none

def stepExtra {M : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (Message M)) (evt : Event) (qy : Query)
    (ctx : ReplicatedLogServiceAPI.Context) : List CoreAPI.Key :=
  if (stepFresh wf codec evt qy ctx).length > 0 &&
      (stepHeld wf codec evt qy ctx).isSome then
    (stepRest wf codec evt qy ctx.checkRequest).map (·.2.2)
  else []

def CountedInvar {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4) : Prop :=
  let lpcall := pcall0.first.first (logCodec codec)
  ∀ (h : NodeID) (c : Nat × Runtime.Message),
    h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
      c ∈ st.nodes[h]!.get!.second.counted →
    stateCP lpcall st.extra.first.first.priv
      (mpc pcall0 codec) st.extra.first.second.first.priv
      st.extra.first.second.second.params.window c.1 c.2 () = true

noncomputable def stateUnsealWith {M P1 P2 P4 : Type}
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (u : LogAPI.UnsealQ) (num : SeqNum) (e : Nat)
    (pf : ViewProof) : AbstractLog.Unsealed :=
  let lpcall := pcall0.first.first (logCodec codec)
  let mpcall := mpc pcall0 codec
  let epcall := pcall0.second (epochCodec codec)
  epochUnseal (certXQ lpcall st.extra.first.first.priv) u
    (stateCEW epcall st.extra.second.priv lpcall st.extra.first.first.priv
        mpcall st.extra.first.second.first.priv st.extra.first.second.second.params.window)
    (stateMergeW epcall st.extra.second.priv
        st.extra.first.second.second.params.window)
    num e pf

noncomputable def stateUnseal {M P1 P2 P4 : Type}
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (num : SeqNum) (e : Nat)
    (pf : ViewProof) : AbstractLog.Unsealed :=
  stateUnsealWith pcall0 codec st (stateU (vouchedCheck (vouchedOf st))) num e pf

def PfsInvar {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4) : Prop :=
  ∀ p, p ∈ pfs st.extra.first.first →
    let r := stateUnseal pcall0 codec st p.1 p.2.1 p.2.2.1
    r.isSome = true ∧ r.get!.1 = p.2.2.2

def PropSealedBy {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (p : SeqNum × Nat × ViewValue) (pf : ViewProof) : Prop :=
  let r := stateUnsealWith pcall0 codec st (constUnseal p.2.2) p.1 p.2.1 pf
  r.isSome = true ∧ r.get!.1 = p.2.2

def PropsSealed {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4) : Prop :=
  ∀ p, p ∈ st.extra.first.first.props →
    ∃ pf : ViewProof, PropSealedBy pcall0 codec st p pf

def EcertInvar {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4) : Prop :=
  let lpcall := pcall0.first.first (logCodec codec)
  let epcall := pcall0.second (epochCodec codec)
  ∀ h : NodeID, h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
    (st.nodes[h]!.get!.first.second.second.epoch = 0 →
        st.nodes[h]!.get!.first.second.second.ecert = ByteArray.empty) ∧
    (st.nodes[h]!.get!.first.second.second.epoch > 0 →
      stateCE epcall st.extra.second.priv lpcall st.extra.first.first.priv
          (mpc pcall0 codec)
          st.extra.first.second.first.priv st.extra.first.second.second.params.window
            st.nodes[h]!.get!.first.second.second.epoch
            st.nodes[h]!.get!.first.second.second.ecert () = true ∧
      (stateMerge epcall st.extra.second.priv
          st.nodes[h]!.get!.first.second.second.epoch
          st.nodes[h]!.get!.first.second.second.ecert).isSome = true)

def markSlots (marks : List (SeqNum × Option CoreAPI.Key)) :
    Finset SeqNum :=
  if h : marks.length = 0 then ∅
  else {(marks[0]'(by omega)).1} ∪ markSlots (marks.drop 1)
termination_by marks.length
decreasing_by simp; omega

def keptAbove (xs : Finset SeqNum) (lo lo' : SeqNum) : Finset SeqNum :=
  if lo' > lo then xs.filter (fun n => n ≥ lo') else xs

def AuthenticCV {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (cv : ClientValueCodec.ClientValue) : Prop :=
  ∃ x ∈ vouchedValsOf st, cv ∈ ClientValueCodec.decodeBatch x

def Authentic {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (v : ProtocolDefinitions.Value) : Prop :=
  ∀ cv ∈ ClientValueCodec.decodeBatch v, AuthenticCV st cv

def LogAuthentic {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (lg : SeqNum → Option ViewValue) : Prop :=
  ∀ n, Dafny.IMap.Mem lg n ∧ (lg n).get!.isSome = true →
    Authentic st (lg n).get!.get!

def ValsAuthentic {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (vals : Set ProtocolDefinitions.Value) : Prop :=
  ∀ v, v ∈ vals → Authentic st v

def VouchedFunctional {P1 P2 P4 : Type} (st : State P1 P2 P4) : Prop :=
  ∀ (P : ViewProof) (v v' : ProtocolDefinitions.Value),
    (P, v) ∈ vouchedOf st → (P, v') ∈ vouchedOf st → v = v'

def NodeOk {P1 P2 P4 : Type} (wf : Runtime.Message → Bool) (st : State P1 P2 P4)
    (id : NodeID) : Prop :=
  id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
    let node := st.nodes[id]!.get!
    ExecOk wf st.extra.first.first.log (issuers st)
      node.first.second.first.ledger ∧
    (∀ n, n ∈ node.first.first.done → n ∈ node.first.second.first.ledger.log ∨
        n < node.first.second.first.ledger.low)

def NodesOk {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (st : State P1 P2 P4) : Prop :=
  ∀ id : NodeID, NodeOk wf st id

def WinInvar {P1 P2 P4 : Type} (st : State P1 P2 P4) : Prop :=
  let w := st.extra.first.second.second.params.window
  ∀ h : NodeID, h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
    (∀ n, n ∈ st.nodes[h]!.get!.first.first.active ∧
      n ∉ st.nodes[h]!.get!.first.first.retired →
      n < st.nodes[h]!.get!.first.second.second.wm + w) ∧
    (∀ p, p ∈ st.nodes[h]!.get!.first.first.entered ∧
      p.1 ∉ st.nodes[h]!.get!.first.first.retired →
      p.1 < st.nodes[h]!.get!.first.second.second.wm + w) ∧
    st.nodes[h]!.get!.first.second.first.ledger.low ≤
      st.nodes[h]!.get!.first.second.second.wm

def LiveNodeOk {P1 : Type} (lpcall : AbstractLog.PrivateCall P1) (lpriv : P1)
    (params : AbstractCore.Parameters) (size : Nat) (h : NodeID)
    (ln : AbstractLog.Node) (mn : CoreNodeJ)
    (xn : ExecutionLedger.Ledger) : Prop :=
  LeafStep.AllocOk mn.second size params.allotment ∧
  (∀ k, k ∈ mn.second.held → k.2 ≥ ExecutionLedger.expected xn k.1) ∧
  (∀ m, m ∈ xn.log → m ∈ ln.done ∨ m ∈ mn.first.fetched) ∧
  (∀ p, p ∈ ln.entered → p.2 ≤ mn.second.top) ∧
  (∀ m, m ∈ mn.first.fetched → (certX lpcall lpriv m (mn.first.fetched.get! m).1 1
        (mn.first.fetched.get! m).2).isSome = true)

def LiveInvar {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4) : Prop :=
  ∀ h : NodeID, h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
    LiveNodeOk (pcall0.first.first (logCodec codec)) st.extra.first.first.priv
      st.extra.first.second.second.params
      (issuers st) h st.nodes[h]!.get!.first.first
        st.nodes[h]!.get!.first.second st.nodes[h]!.get!.first.second.first.ledger

def HeldSubAt {P1 P2 P4 : Type} (st : State P1 P2 P4) (h : NodeID) : Prop :=
  ∀ k, k ∈ st.nodes[h]!.get!.first.second.second.held → ClientValueCodec.keyOf
      (ClientValueCodec.decode (st.nodes[h]!.get!.first.second.second.held.get! k).1) =
      k ∧
    ClientValueCodec.isBatch (st.nodes[h]!.get!.first.second.second.held.get! k).1 =
      false

def HeldSubInvar {P1 P2 P4 : Type} (st : State P1 P2 P4) : Prop :=
  ∀ h : NodeID, h < st.nodes.length ∧
    st.nodes[h]!.isSome = true → HeldSubAt st h

def HeldWfAt {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (st : State P1 P2 P4) (h : NodeID) : Prop :=
  ∀ k, k ∈ st.nodes[h]!.get!.first.second.second.held → k.1 < issuers st ∧ wf
      (ClientValueCodec.decode
        (st.nodes[h]!.get!.first.second.second.held.get! k).1).pay = true

def HeldWfInvar {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (st : State P1 P2 P4) : Prop :=
  ∀ h : NodeID, h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
    HeldWfAt wf st h

def maxLowUpTo {P1 P2 P4 : Type} (st : State P1 P2 P4) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let m := maxLowUpTo st n
    if n < st.nodes.length ∧ st.nodes[n]!.isSome = true ∧
        st.nodes[n]!.get!.first.second.first.ledger.low > m then
      st.nodes[n]!.get!.first.second.first.ledger.low
    else
      m

def maxLow {P1 P2 P4 : Type} (st : State P1 P2 P4) : Nat :=
  maxLowUpTo st st.nodes.length

def EpInvar {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4) : Prop :=
  let lpcall := pcall0.first.first (logCodec codec)
  (∀ e, e ∈ st.extra.second.certs →
    ∃ h : NodeID, h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
      st.nodes[h]!.get!.first.second.second.epoch ≥ e) ∧
  (∀ (e : Nat) (id : NodeID),
    id ∈ st.extra.second.cast e →
    stateCP lpcall st.extra.first.first.priv
      (mpc pcall0 codec) st.extra.first.second.first.priv
      st.extra.first.second.second.params.window e
      ((st.extra.second.cast e).get! id) () = true) ∧
  (∀ (e : Nat) (id : NodeID),
    id ∈ st.extra.second.cast e ∧ id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
    e ≤ maxEpoch st) ∧
  (∀ h : NodeID, h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
    (st.nodes[h]!.get!.first.second.second.wm = 0 ∧
      st.nodes[h]!.get!.first.second.second.wmcert = ByteArray.empty) ∨
    ((mpc pcall0 codec).ckcheck st.extra.first.second.first.priv
      st.nodes[h]!.get!.first.second.second.wm
      st.nodes[h]!.get!.first.second.second.wmcert).isSome = true)

def GoodInvar {P1 P2 P4 : Type} (st : State P1 P2 P4) : Prop :=
  st.extra.first.first.params.leader0 = st.extra.first.second.second.params.leader0 ∧
  (∀ h : NodeID, h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
    st.nodes[h]!.get!.first.second.second.time ≤ st.time ∧
    st.nodes[h]!.get!.first.second.second.sent ≤ st.time ∧
    st.nodes[h]!.get!.first.second.second.suspected ≤
      st.nodes[h]!.get!.first.second.second.epoch + 1 ∧
    LeafStep.ArrOk st.nodes[h]!.get!.first.second.second) ∧
  (∀ id, id ∈ st.extra.first.second.second.clocks → st.extra.first.second.second.clocks.get!
      id ≤ st.time) ∧
  (∀ k, Dafny.IMap.Mem st.extra.first.second.second.learn k →
      (st.extra.first.second.second.learn k).get! ≤ st.time + st.delay) ∧
  (∀ k, Dafny.IMap.Mem st.extra.first.first.sent k → k.2 ≤ maxEpoch st) ∧
  (∀ k, k ∈ st.extra.first.first.unstable →
    k.2 ≤ maxEpoch st ∨ ¬ AbstractLog.LeaderHonest (lSt st) k.2 ∨
      k.1 < maxLow st)

def TimeNodeOk (node : AbstractLogManager.Node)
    (p : SeqNum) (time : Time) : Prop :=
  (∀ d, d ∈ node.answered → (node.answered.get! d).2 ≤ time) ∧
  LeafStep.SnapsCover node p

def TimeInvar {P1 P2 P4 : Type} (st : State P1 P2 P4) : Prop :=
  let x := st.extra.first.second.first
  (∀ k, Dafny.IMap.Mem x.ckreach k → (x.ckreach k).get! ≤ st.time + st.delay) ∧
  (∀ k, Dafny.IMap.Mem x.fetchreach k → (x.fetchreach k).get! ≤
      st.time + st.delay) ∧
  (∀ k, Dafny.IMap.Mem x.decreach k → (x.decreach k).get! ≤
      st.time + st.delay) ∧
  (∀ k, Dafny.IMap.Mem x.stablereach k → (x.stablereach k).get! ≤
      st.time + st.delay) ∧
  (∀ (n : SeqNum) (h : NodeID),
    Dafny.IMap.Mem x.ckcast n ∧ h ∈ (x.ckcast n).get! → period st > 0 →
      n % period st = 0) ∧
  (∀ h : NodeID, h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
    period st > 0 → st.nodes[h]!.get!.first.second.first.ledger.low % period st = 0) ∧
  (∀ h : NodeID, h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
    TimeNodeOk st.nodes[h]!.get!.first.second.first (period st) st.time)

def InvarHelper {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) : Prop :=
  LogBounded st.extra.first.first.log ∧
  LogAuthentic st st.extra.first.first.log ∧
  ValsAuthentic st st.extra.first.first.vals ∧
  NodesOk wf st ∧
  IXInvar st ∧
  PfsInvar pcall0 codec st ∧
  PropsSealed pcall0 codec st ∧
  EcertInvar pcall0 codec st ∧
  VouchedFunctional st ∧
  CountedInvar pcall0 codec st ∧
  LiveInvar pcall0 codec st ∧
  HeldSubInvar st ∧
  HeldWfInvar wf st ∧
  EpInvar pcall0 codec st ∧
  GoodInvar st ∧
  CkInvar wf st ∧
  WinInvar st ∧
  TimeInvar st ∧
  CoreInvar codec st

theorem coreStepOk_of {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true)
    (h3 : match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False)
    (h4 : InvarHelper wf pcall0 codec st) :
    CoreStepOk wf pcall0 crypto codec st tr qy := by
  refine ⟨h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, ?_⟩
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact h1.elim
  | local_ dest ctx l =>
    obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.1 h2
    exact ⟨by simpa using h1, fun q' hq => by cases hq; exact h3⟩

theorem coreStepOk_qv {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy)
    (h4 : InvarHelper wf pcall0 codec st) :
    CoreStepOk wf pcall0 crypto codec st tr qy :=
  ⟨h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hqv⟩

theorem invarHelper_core {M P1 P2 P4 : Type} {wf : Runtime.Message → Bool}
    {pcall0 : PrePrivateCall M P1 P2 P4} {codec : Codec.Bytes (Message M)}
    {st : State P1 P2 P4} (h4 : InvarHelper wf pcall0 codec st) : CoreInvar codec st :=
  h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem coreStepOk_core {M P1 P2 P4 Nonce : Type} {wf : Runtime.Message → Bool}
    {pcall0 : PrePrivateCall M P1 P2 P4} {crypto : Cryptosystem Nonce}
    {codec : Codec.Bytes (Message M)} {st : State P1 P2 P4}
    {tr : Transition P1 P2 P4 Nonce} {qy : Option Query}
    (h : CoreStepOk wf pcall0 crypto codec st tr qy) : CoreInvar codec st := h.1

set_option hygiene false in
macro "core_step_ok" : tactic => `(tactic| first
  | assumption
  | exact coreStepOk_qv _ _ _ _ _ _ _ ‹_› ‹_›
  | exact coreStepOk_of _ _ _ _ _ _ _ ‹_› (by first | assumption | rfl) ‹_› ‹_›
  | exact coreStepOk_p1 _ _ _ _ _ _ _ _ _ _ _ ‹_›
  | exact coreStepOk_p2 _ _ _ _ _ _ _ _ _ _ _ ‹_›
  | exact coreStepOk_gs _ _ _ _ _ _ _ _ _ _ _ ‹_›
  | exact coreStepOk_vh _ _ _ _ _ _ _ _ _ _ _ ‹_›
  | exact coreStepOk_vl _ _ _ _ _ _ _ _ _ _ _ ‹_›
  | exact coreStepOk_adopt _ _ _ _ _ _ _ _ _ _ _ ‹_›)

set_option hygiene false in
macro "core_invar" : tactic => `(tactic| first
  | assumption
  | (apply invarHelper_core; assumption)
  | (apply coreStepOk_core; assumption))

def Invar {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4) : Prop :=
  InvarHelper wf pcall0 codec st

noncomputable def aVx {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool) :
    LedgerLogService.Vertex (Codec.Bytes (Message M) →
        LedgerLogService.PrivateCall (Private P1 P2 P4))
      ReplicatedLogServiceImplementation.PrivateParameters
      (Private P1 P2 P4) (Message M) Nonce :=
  LedgerLogService.spec (Private := Private P1 P2 P4)
    (Message := Message M)
    (Nonce := Nonce) wf

end ReplicatedLogServiceRestriction
