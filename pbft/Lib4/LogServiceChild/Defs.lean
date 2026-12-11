import Lib4.LogServiceChild.Join
import Lib4.Core.Spec
import Lib4.ReplicatedLogService.Spec
import Lib4.Pbft3.ReplicatedLogServiceJoin
import Lib4.Pbft3.JoinToExample

open Runtime (NodeID Time Event)
open ProtocolDefinitions (SeqNum ViewValue ViewProof ValueCertificate Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ReplicatedLogServiceRestriction

export AbstractReplicatedLogService (Tally AppliesCV applyCV applyValue initLogged fold)

abbrev Message (M : Type) := ReplicatedLogServiceAPI.Message3 M

abbrev ExtraState (P1 P2 P4 : Type) := LogServiceJoin.ExtraState P1 P2 P4

abbrev Node := LogServiceJoin.Node

abbrev State (P1 P2 P4 : Type) :=
    ProofBuilder.AbstractState (ExtraState P1 P2 P4) Node

def AppliesKey (wf : Runtime.Message → Bool) (size : Nat) (l : Tally)
    (v : ViewValue) (src : NodeID) (cnt : Counter) : Prop :=
  ∃ x pre cv post, v = some x ∧
    ClientValueCodec.decodeBatch x = pre ++ cv :: post ∧
    cv.src = src ∧ cv.cnt = cnt ∧
    AppliesCV wf size (pre.foldl (applyCV wf size) l) cv

def HasSlot (xn : ExecutionLedger.Ledger) (m : SeqNum) : Prop :=
  m ∈ xn.log ∨ m < xn.low

def exec0 (wf : Runtime.Message → Bool) (size : Nat)
    (period : SeqNum) (xn : ExecutionLedger.Ledger) :
    ExecutionLedger.Ledger × List ExecutionLedger.Command ×
      List ExecutionLedger.Key :=
  ExecutionLedger.run wf size period xn

def period {P1 P2 P4 : Type} (st : State P1 P2 P4) : SeqNum :=
  st.extra.first.second.second.params.period

def issuers {P1 P2 P4 : Type} (st : State P1 P2 P4) : Nat :=
  st.extra.first.second.second.params.issuers

def checkpointsOf {P1 P2 P4 : Type} (st : State P1 P2 P4) :
    Set (SeqNum × List ExecutionLedger.Counter × Runtime.Message) :=
  { x | ∃ (num : SeqNum) (h : NodeID),
      Dafny.IMap.Mem st.extra.first.second.first.ckcast num ∧
        h ∈ (st.extra.first.second.first.ckcast num).get! ∧
      x =
           (let cs := CheckpointCodec.decodeState
             ((st.extra.first.second.first.ckcast num).get!.get! h)
           (num, cs.cnts, cs.snapshot)) }

def piecesOf (P : ViewProof) (v : ProtocolDefinitions.Value) :
    List (ViewProof × ProtocolDefinitions.Value) :=
  if ClientValueCodec.isBatch P then
    (ClientValueCodec.unpackList P).zip (ClientValueCodec.batchValues v)
  else [(P, v)]

def proofPieces (pf : ViewProof) (v : ViewValue) :
    List (ViewProof × ProtocolDefinitions.Value) :=
  match EpochProofCodec.decode pf, v with
  | some ep, some x =>
    match ep.request with
    | some P => piecesOf P x
    | none => []
  | _, _ => []

def vouchedOf {P1 P2 P4 : Type} (st : State P1 P2 P4) :
    Set (ViewProof × ProtocolDefinitions.Value) :=
  { x | (∃ h : NodeID, h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
          ∃ k, k ∈ st.nodes[h]!.get!.first.second.second.held ∧
            x = ((st.nodes[h]!.get!.first.second.second.held.get! k).2,
              (st.nodes[h]!.get!.first.second.second.held.get! k).1)) ∨
        (∃ p, p ∈ st.extra.first.first.pfs ∧ x ∈ proofPieces p.2.2.1 p.2.2.2) }

def vouchedValsOf {P1 P2 P4 : Type} (st : State P1 P2 P4) :
    Set ProtocolDefinitions.Value :=
  { x | (∃ (num : SeqNum) (e : Nat), (num, e, some x) ∈ st.extra.first.first.props) ∨
        ∃ n : SeqNum, st.extra.first.first.log n = some (some x) }

def CtxOk {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (ctx : ReplicatedLogServiceAPI.Context) : Prop :=
  (∀ p v, (p, v) ∈ vouchedOf st → ctx.checkRequest p () = some v) ∧
  (∀ x, x ∈ vouchedValsOf st →
    ∃ P, AbstractReplicatedLogService.batchCheck ctx.checkRequest P = some x) ∧
  (∀ p c, ctx.readRequest p = some c →
    c.proof = p ∧ ReplicatedLogServiceAPI.keyOfVal c.val = c.key ∧
    (c.ok () = true ↔ ctx.checkRequest p () = some c.val)) ∧
  (∀ p v, ctx.checkRequest p () = some v →
    ∃ c, ctx.readRequest p = some c ∧ c.val = v) ∧
  (∀ c, ctx.incoming () = some c → c.ok () = true →
    ctx.checkRequest c.proof () = some c.val ∧
      ReplicatedLogServiceAPI.keyOfVal c.val = c.key) ∧
  (∀ p v, ctx.checkRequest p () = some v →
    ClientValueCodec.isBatch p = false ∧ ClientValueCodec.isBatch v = false)

def CastsAgreeR {P1 P2 P4 : Type} (st : State P1 P2 P4) : Prop :=
  ∀ c1 c2, c1 ∈ checkpointsOf st ∧ c2 ∈ checkpointsOf st ∧ c1.1 = c2.1 → c1 = c2

def Runs {P1 P2 P4 : Type} (wf : Runtime.Message → Bool) (st : State P1 P2 P4)
    (src at_ : NodeID) : Prop :=
  at_ < st.nodes.length ∧
  st.nodes[at_]!.isSome = true ∧
  let xn := st.nodes[at_]!.get!.first.second.first.ledger
  ExecutionLedger.expected (exec0 wf (issuers st) (period st) xn).1 src >
    ExecutionLedger.expected xn src

def ClocksFresh {P1 P2 P4 : Type} (st : State P1 P2 P4) : Prop :=
  ∀ id : NodeID, id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
    id ∈ st.extra.first.second.second.clocks ∧
      st.time ≤ st.extra.first.second.second.clocks.get! id + st.delay + 1

def maxEpochUpTo {P1 P2 P4 : Type} (st : State P1 P2 P4) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let m := maxEpochUpTo st n
    if n < st.nodes.length ∧ st.nodes[n]!.isSome = true ∧
        st.nodes[n]!.get!.first.second.second.epoch > m then
      st.nodes[n]!.get!.first.second.second.epoch
    else
      m

def maxEpoch {P1 P2 P4 : Type} (st : State P1 P2 P4) : Nat :=
  maxEpochUpTo st st.nodes.length

def RecordedSomewhere {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (m : SeqNum) : Prop :=
  ∃ h : NodeID, h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
    HasSlot st.nodes[h]!.get!.first.second.first.ledger m

def ReadyAt {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (st : State P1 P2 P4) (src at_ : NodeID) (n : SeqNum) : Prop :=
  let lg := st.extra.first.first.log
  let size := issuers st
  (∀ m : SeqNum, m ≤ n → RecordedSomewhere st m) ∧
  Dafny.IMap.Mem lg n ∧
  AppliesKey wf size (fold wf lg size n) (lg n).get! src
    (ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src)

def FetchReady {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (st : State P1 P2 P4) (src at_ : NodeID) : Prop :=
  at_ < st.nodes.length ∧ st.nodes[at_]!.isSome = true ∧
  ∃ n : SeqNum, ReadyAt wf st src at_ n

def CaughtUp {P1 P2 P4 : Type} (st : State P1 P2 P4) (src at_ h : NodeID) : Prop :=
  let j0 := ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src
  ExecutionLedger.expected st.nodes[h]!.get!.first.second.first.ledger src = j0 ∧
  (src, j0) ∈ st.nodes[h]!.get!.first.second.second.held

end ReplicatedLogServiceRestriction

namespace CoreView

abbrev LMNode := AbstractLogManager.Node

abbrev CRNode := AbstractCoreReq.Node

def mk (lm : LMNode) (cr : CRNode) : AbstractCore.Node :=
  { time := cr.time, sent := cr.sent, held := cr.held, arrivals := cr.arrivals,
    inflight := cr.inflight, load := cr.load, allocation := cr.allocation,
    since := cr.since, proposed := cr.proposed, fetched := lm.fetched,
    epoch := cr.epoch, ecert := cr.ecert, suspected := cr.suspected,
    top := cr.top, slots := cr.slots, ledger := lm.ledger, scert := lm.scert,
    sstate := lm.sstate, snaps := lm.snaps, ckvotes := lm.ckvotes,
    answered := lm.answered, wm := cr.wm, wmcert := cr.wmcert }

def mergeNode (n : JoinProgram2Sum.X2 LMNode CRNode) : AbstractCore.Node :=
  mk n.first n.second

end CoreView

namespace ReplicatedLogServiceRestriction

abbrev CoreNodeJ := LogServiceJoin.CoreNode

abbrev NodeJ := LogServiceJoin.Node

abbrev CoreExtraJ (P2 : Type) := LogServiceJoin.CoreExtraState P2

abbrev ExtraStateJ (P1 P2 P4 : Type) := LogServiceJoin.ExtraState P1 P2 P4

abbrev CoreTrJ (P2 : Type) := LogServiceJoin.CoreExtraTransition P2

abbrev ExtraTransitionJ (P1 P2 P4 : Type) := LogServiceJoin.ExtraTransition P1 P2 P4

abbrev TaskJ := LogServiceJoin.Task

abbrev PrePrivateCallJ (M P1 P2 P4 : Type) := LogServiceJoin.PrePrivateCall M P1 P2 P4

abbrev sigJ (PC P1 P2 P4 M : Type) := LogServiceJoin.sig PC P1 P2 P4 M

abbrev StateJ (P1 P2 P4 : Type) :=
  ProofBuilder.AbstractState (ExtraStateJ P1 P2 P4) NodeJ

abbrev TransitionJ (P1 P2 P4 Nonce : Type) :=
  AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
    (ExtraTransitionJ P1 P2 P4)

def mergeX {P2 : Type} (x : CoreExtraJ P2) : AbstractCore.ExtraState P2 :=
  { params := x.second.params, priv := x.first.priv,
    clocks := x.second.clocks, learn := x.second.learn,
    ckreach := x.first.ckreach, fetchreach := x.first.fetchreach,
    decreach := x.first.decreach,
    stablereach := x.first.stablereach, ckcast := x.first.ckcast }

noncomputable def relabel {Nonce : Type} (l : EnumeratedNetwork.LocalTransition Nonce)
    (keep : Prop) : EnumeratedNetwork.LocalTransition Nonce :=
  if (match l with | .message _ _ _ _ => True | _ => False) ∧
    ¬ keep then .interrupt else l

noncomputable def coreLabel {M Nonce : Type} (codec : Codec.Bytes (Message M))
    (l : EnumeratedNetwork.LocalTransition Nonce) : EnumeratedNetwork.LocalTransition Nonce :=
  relabel (relabel l (match l with
      | .message _ _ msg _ => ∃ x, codec.dec msg = some (.view x)
      | _ => True)) (match relabel l (match l with
      | .message _ _ msg _ => ∃ x, codec.dec msg = some (.view x)
      | _ => True) with
      | .message _ _ msg _ => ∃ x, (AbstractProtocol2Sum.codec1 codec).dec msg = some (.client x)
      | _ => True)

end ReplicatedLogServiceRestriction

namespace AbstractLogServiceChild

open ReplicatedLogServiceRestriction

variable {P1 P2 P4 : Type}

def SlotEnabledI (s : StateJ P1 P2 P4) (x : NodeID) (num : SeqNum) : Prop :=
  x < s.nodes.length ∧ s.nodes[x]!.isSome = true ∧
  s.nodes[x]!.get!.first.second.second.held.size > 0 ∧ s.stable = true ∧
  s.nodes[x]!.get!.first.second.first.ledger.exec = num ∧
  RecordedSomewhere s num

def FairSlotI (s s' : StateJ P1 P2 P4) (x : NodeID) (num : SeqNum) : Prop :=
  SlotEnabledI s x num → num < s'.nodes[x]!.get!.first.second.first.ledger.exec

end AbstractLogServiceChild
