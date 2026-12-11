import Lib4.LogServiceChild.Defs
import Lib4.Pbft3.ReplicatedLogServiceImplementation
import Framework.Pbftaux.Spec.AbstractProtocol2Sum
import Lib4.Pbft3.CoreImplementation
import Lib4.LogManager.Spec
import Lib4.CoreReq.Spec
import Lib4.Pbft3.ReplicatedLogServiceJoin
import Framework.Link.Spec
import Lib4.LogServiceChild.Join
import Lib4.Core.Window.Heartbeat

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace CoreView

variable {Private Nonce : Type}

abbrev LMQuery := AbstractLogManager.Query
abbrev CRQuery := AbstractCoreReq.Query

abbrev LMPC (Private : Type) := LogServiceJoin.LMPC Private
abbrev CRPC := LogServiceJoin.CRPC
abbrev JSig (Private : Type) := LogServiceJoin.CoreSig Private

abbrev CSig (Private : Type) :=
  AbstractCore.sig (Codec.Bytes ReplicatedLogServiceAPI.SplitMessage → AbstractCore.PrivateCall Private)
    Private ReplicatedLogServiceAPI.SplitMessage

abbrev JState (Private : Type) := (JSig Private).State

def mergePcall (lp : AbstractLogManager.PrivateCall Private)
    (cp : AbstractCoreReq.PrivateCall) : AbstractCore.PrivateCall Private :=
  { relay := cp.relay, epochcert := cp.epochcert, fetch := lp.fetch,
    decision := lp.decision, ckvote := lp.ckvote, ckcheck := lp.ckcheck,
    stablemsg := lp.stablemsg, nowstable := lp.nowstable }

def apcall (pc : JoinProgram2Sum.X2 (LMPC Private) CRPC) :
    Codec.Bytes ReplicatedLogServiceAPI.SplitMessage → AbstractCore.PrivateCall Private :=
  fun codec => mergePcall (pc.first (AbstractProtocol2Sum.codec1 codec))
    (pc.second (AbstractProtocol2Sum.codec2 codec))

def refst (_codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (st : JState Private) :
    AbstractCore.ExtraState Private :=
  { params := st.extra.second.params, priv := st.extra.first.priv,
    clocks := st.extra.second.clocks, learn := st.extra.second.learn,
    ckreach := st.extra.first.ckreach, fetchreach := st.extra.first.fetchreach,
    decreach := st.extra.first.decreach,
    stablereach := st.extra.first.stablereach, ckcast := st.extra.first.ckcast }

def refn (_codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (_st : JState Private)
    (_id : NodeID) (n : JoinProgram2Sum.X2 LMNode CRNode) : AbstractCore.Node :=
  mergeNode n

def reftr (_crypto : Cryptosystem Nonce) (_codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (_st : JState Private)
    (tr : AbstractNetwork.Transition CoreAPI.Context Nonce
      (JoinProgram2Sum.X2 (AbstractLogManager.ExtraTransition Private)
        AbstractCoreReq.ExtraTransition))
    (_qy : Option (JoinProgram2Sum.X2 LMQuery CRQuery)) :
    AbstractCore.ExtraTransition Private :=
  { priv := tr.abs.first.priv, learn := tr.abs.second.learn,
    ckreach := tr.abs.first.ckreach, fetchreach := tr.abs.first.fetchreach,
    decreach := tr.abs.first.decreach, stablereach := tr.abs.first.stablereach }

abbrev astOf (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (st : JState Private) :
    (CSig Private).State :=
  ProofBuilder.semiInterpretStateExtra codec refst refn st

export ReplicatedLogServiceImplementation (lmCtx crCtx ctxFn qyFn)

def EvtRel (e evt : Event) : Prop :=
  evt = e ∨ ((∃ m s, e = .message m s) ∧ evt = .interrupt)

def qokE (pc : JoinProgram2Sum.X2 (LMPC Private) CRPC) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (st : JState Private)
    (id : NodeID) (evt : Event) (q : JoinProgram2Sum.X2 LMQuery CRQuery) : Prop :=
  ∃ e, EvtRel e evt ∧
    (LogServiceJoin.coreSpec (Private := Private) (Nonce := Nonce)).Qyp crypto codec pc st id e q

def InvarS (st : JState Private) : Prop :=
  ((∃ id n, HonestNode st.nodes id n) →
    st.extra.first.params = st.extra.second.params) ∧
  st.extra.first.clocks = st.extra.second.clocks ∧
  (∀ id n, HonestNode st.nodes id n →
    n.first.awake = n.second.awake ∧
    (n.second.awake = false →
      AbstractLogManager.Initial n.first ∧ AbstractCoreReq.Initial n.second)) ∧
  (∀ id (h : id ∈ st.extra.second.clocks), st.extra.second.clocks.get id h ≤ st.time) ∧
  (∀ id n, HonestNode st.nodes id n →
    n.first.time = n.second.time ∧ n.first.sent = n.second.sent)

abbrev Invar (_crypto : Cryptosystem Nonce) (_codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (st : JState Private) : Prop :=
  InvarS st

def SuspectEnabled (st : AbstractCore.State Private) (tr : AbstractCore.Transition Private Nonce)
    (id : NodeID) (key : CoreAPI.Key) (epoch : Nat) : Prop :=
  ∃ node, HonestNode st.nodes id node ∧
  node.epoch = epoch ∧
  node.suspected ≤ node.epoch ∧
  key ∈ node.held ∧
  (match tr.base with
    | .local_ d ctx _ => d = id → key.2 = ctx.expected key.1 ∧
        key ∉ ctx.executed
    | .global _ => True) ∧
  st.stable = true

def GossipEnabled (st : AbstractCore.State Private) (tr : AbstractCore.Transition Private Nonce)
    (src : NodeID) (dest : NodeID) (epoch : Nat) : Prop :=
  ∃ snode dnode, HonestNode st.nodes src snode ∧
    HonestNode st.nodes dest dnode ∧
  snode.epoch = epoch ∧
  dnode.epoch < epoch ∧
  snode.held.size > 0 ∧
  (match tr.base with
    | .local_ d ctx _ => d = dest → ctx.checkEpoch epoch snode.ecert () = true
    | .global _ => True) ∧
  st.stable = true

def SyncEnabledM (pcall : AbstractCore.PrivateCall Private) (st : AbstractCore.State Private)
    (tr : AbstractCore.Transition Private Nonce) (x : NodeID) (num : SeqNum) : Prop :=
  ∃ xn, HonestNode st.nodes x xn ∧ xn.held.size > 0 ∧ xn.ledger.exec = num ∧
  (∃ h hn, HonestNode st.nodes h hn ∧ (num ∈ hn.ledger.log ∨ num < hn.ledger.low)) ∧
  st.stable = true ∧
  (∀ h hn, HonestNode st.nodes h hn → num ∈ hn.ledger.log →
    num ∈ hn.fetched ∨
    (match tr.base with
      | .local_ d ctx _ => d = h → (ctx.decisionOf num).isSome = true
      | .global _ => True)) ∧
  (match tr.base with
    | .local_ d ctx l => d = x → ctx.base = num ∧
      (match l with
        | .message _ _ m _ =>
          ctx.run = true ∧
          (∀ h hn, HonestNode st.nodes h hn → num ∈ hn.fetched →
            pcall.decision m = some (num, (hn.fetched.get! num).1, (hn.fetched.get! num).2) →
            (ctx.record).map (·.1) = some num) ∧
          (∀ sv, pcall.stablemsg m = some sv → sv.1 > xn.ledger.low →
            AbstractCore.StableUsable pcall st.extra.priv xn sv →
            ∃ sv', ctx.stable = some sv' ∧ sv'.1 ≥ sv.1 ∧
              pcall.ckcheck st.extra.priv sv'.1 sv'.2.1 = some sv'.2.2)
        | _ => True)
    | .global _ => True)

def HeartbeatEnabled (st : AbstractCore.State Private) (h : NodeID) : Prop :=
  ∃ node, HonestNode st.nodes h node ∧
  node.held.size > 0 ∧
  st.stable = true

def SyncFairM (pcall : AbstractCore.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (x : NodeID) (num : SeqNum)
    (st : AbstractCore.State Private) (tr : AbstractCore.Transition Private Nonce) : Prop :=
  SyncEnabledM pcall st tr x num →
    num < (AbstractCore.nextNode pcall crypto codec st tr x (st.nodes[x]!.get!)).ledger.exec

def HeartbeatFair (pcall : AbstractCore.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (h : NodeID) (st : AbstractCore.State Private)
    (tr : AbstractCore.Transition Private Nonce) : Prop :=
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  HeartbeatEnabled st h
  →
  match tr.base, evt with
  | .local_ d _ _, .message msg _ => d = h ∧ ∃ b, pcall.fetch msg = some (h, b)
  | _, _ => False

def LMFairM (pcall : AbstractCore.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) :
    AbstractLogManager.Task → AbstractCore.State Private → AbstractCore.Transition Private Nonce →
      Prop
  | .syncF x num => SyncFairM pcall crypto codec x num
  | .heartbeatF h => HeartbeatFair pcall crypto h

theorem suspectEnabled_iff (st : AbstractCore.State Private) (tr : AbstractCore.Transition Private Nonce)
    (id : NodeID) (key : CoreAPI.Key) (epoch : Nat) :
    SuspectEnabled st tr id key epoch ↔ (id < st.nodes.length ∧
      st.nodes[id]!.isSome = true ∧
      let node := st.nodes[id]!.get!
      node.epoch = epoch ∧
      node.suspected ≤ node.epoch ∧
      key ∈ node.held ∧
      (match tr.base with
        | .local_ d ctx _ => d = id → key.2 = ctx.expected key.1 ∧
            key ∉ ctx.executed
        | .global _ => True) ∧
      st.stable = true) := by
  unfold SuspectEnabled
  refine (exists_honestNode_iff_get! st.nodes id _).trans ?_
  try exact Iff.rfl

theorem gossipEnabled_iff (st : AbstractCore.State Private) (tr : AbstractCore.Transition Private Nonce)
    (src : NodeID) (dest : NodeID) (epoch : Nat) :
    GossipEnabled st tr src dest epoch ↔ (src < st.nodes.length ∧
      st.nodes[src]!.isSome = true ∧ dest < st.nodes.length ∧
      st.nodes[dest]!.isSome = true ∧ (st.nodes[src]!.get!).epoch = epoch ∧
      (st.nodes[dest]!.get!).epoch < epoch ∧ (st.nodes[src]!.get!).held.size > 0 ∧
      (match tr.base with
        | .local_ d ctx _ => d = dest →
            ctx.checkEpoch epoch (st.nodes[src]!.get!).ecert () = true
        | .global _ => True) ∧
      st.stable = true) := by
  unfold GossipEnabled
  refine (AbstractCore.exists2_honestNode_iff st.nodes src dest _).trans ?_
  try simp only [and_assoc]
  try exact Iff.rfl

def CRFairM (pcall : AbstractCore.PrivateCall Private) (crypto : Cryptosystem Nonce) :
    AbstractCoreReq.Task → AbstractCore.State Private → AbstractCore.Transition Private Nonce →
      Prop
  | .suspectF id key epoch, st, tr =>
    SuspectEnabled st tr id key epoch
    →
    match tr.base with
    | .local_ d ctx (.timeout ltime) =>
      d = id ∧
      ltime ≤ st.time ∧
      (AbstractCore.suspect (st.nodes[id]!.get!) st.extra.params st.nodes.length
          ctx.expected
        (if ltime > (st.nodes[id]!.get!).time then
            ltime else (st.nodes[id]!.get!).time)).suspected
        = (st.nodes[id]!.get!).epoch + 1
    | _ => False
  | .gossipF src dest epoch, st, tr =>
    GossipEnabled st tr src dest epoch
    →
    match tr.base with
    | .local_ d _ (.message _ _ _ _) =>
      d = dest ∧
      AbstractCore.LearnOk pcall (st.nodes[dest]!.get!) tr
        (EnumeratedNetwork.transitionEvent crypto tr.base) ∧
      (match EnumeratedNetwork.transitionEvent crypto tr.base with
        | .message msg _ => (pcall.epochcert msg).get!.1 ≥ epoch
        | _ => False)
    | _ => False

noncomputable def childContextStep :
    (JSig Private).ContextStep Nonce :=
  none

end CoreView

open Runtime (NodeID Time Event)
open ProtocolDefinitions (SeqNum)

namespace ReplicatedLogServiceRestriction

def mergeT {P2 : Type} (t : CoreTrJ P2) : AbstractCore.ExtraTransition P2 :=
  { priv := t.first.priv, learn := t.second.learn,
    ckreach := t.first.ckreach, fetchreach := t.first.fetchreach,
    decreach := t.first.decreach, stablereach := t.first.stablereach }

def vQ {M : Type} (codec : Codec.Bytes (Message M))
    (q : ReplicatedLogServiceAPI.QueryJ) : ReplicatedLogServiceImplementation.Query3 :=
  ReplicatedLogServiceImplementation.viewQuery codec .interrupt q

def coreSt {P1 P2 P4 : Type} (st : StateJ P1 P2 P4) : CoreView.JState P2 :=
  AbstractProtocol2Sum.state2 (AbstractProtocol2Sum.state1 st)

end ReplicatedLogServiceRestriction
