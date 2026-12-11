import Lib4.LogServiceChild.Join
import Lib4.LogServiceChild.Defs

open Runtime (NodeID Time Event)
open ProtocolDefinitions (SeqNum ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractLogServiceChild

open ReplicatedLogServiceRestriction

variable {M P1 P2 P4 Nonce : Type}

structure Ghost where
  good : Set (NodeID × NodeID)
  goodEpochs : Set Nat

structure LogX (P1 : Type) where
  params : AbstractLog.Parameters
  priv : P1
  log : SeqNum → Option ViewValue
  pfs : Set (SeqNum × Nat × ViewProof × ViewValue)
  sent : SeqNum × Nat → Option ViewValue
  props : Set (SeqNum × Nat × ViewValue)

structure LMX (P2 : Type) where
  params : AbstractLogManager.Parameters
  priv : P2
  clocks : Dafny.Map NodeID Time
  ckcast : SeqNum → Option (Dafny.Map NodeID Runtime.Message)

structure CRX where
  params : AbstractCoreReq.Parameters
  clocks : Dafny.Map NodeID Time

abbrev KeptX (P1 P2 P4 : Type) :=
  JoinToExample.X2 (JoinToExample.X2 (LogX P1) (JoinProgram2Sum.X2 (LMX P2) CRX))
    (AbstractEpochs.ExtraState P4)

def keepX (x : ExtraStateJ P1 P2 P4) : KeptX P1 P2 P4 :=
  { first :=
      { first :=
          { params := x.first.first.params, priv := x.first.first.priv, log := x.first.first.log,
            pfs := x.first.first.pfs, sent := x.first.first.sent, props := x.first.first.props },
        second :=
          { first :=
              { params := x.first.second.first.params, priv := x.first.second.first.priv,
                clocks := x.first.second.first.clocks,
                ckcast := x.first.second.first.ckcast },
            second :=
              { params := x.first.second.second.params,
                clocks := x.first.second.second.clocks } } },
    second := x.second }

def fillX (x : KeptX P1 P2 P4) : ExtraStateJ P1 P2 P4 :=
  { first :=
      { first :=
          { params := x.first.first.params, priv := x.first.first.priv, log := x.first.first.log,
            pfs := x.first.first.pfs, sent := x.first.first.sent, unstable := ∅,
            deadlines := fun _ => none, props := x.first.first.props },
        second :=
          { first :=
              { params := x.first.second.first.params, priv := x.first.second.first.priv,
                clocks := x.first.second.first.clocks, ckreach := fun _ => none,
                fetchreach := fun _ => none, decreach := fun _ => none,
                stablereach := fun _ => none,
                ckcast := x.first.second.first.ckcast },
            second :=
              { params := x.first.second.second.params,
                clocks := x.first.second.second.clocks, learn := fun _ => none } } },
    second := x.second }

abbrev ExtraState (P1 P2 P4 : Type) := JoinToExample.X2 (KeptX P1 P2 P4) Ghost

structure LogT (P1 : Type) where
  priv : P1
  pfs : Set (SeqNum × Nat × ViewProof × ViewValue)
  flags : Set (SeqNum × Nat × ViewValue)
  started : Option SeqNum
  decision : Option (SeqNum × Nat × ViewValue)
  entered : Set (SeqNum × Nat)
  retired : Set SeqNum
  kdone : Set SeqNum
  kactive : Set SeqNum
  kentered : Set (SeqNum × Nat)
  sent : SeqNum × Nat → Option ViewValue
  props : Set (SeqNum × Nat × ViewValue)

structure LMT (P2 : Type) where
  priv : P2

abbrev KeptT (P1 P2 P4 : Type) :=
  JoinToExample.X2 (JoinToExample.X2 (LogT P1) (JoinProgram2Sum.X2 (LMT P2) Unit))
    (AbstractEpochs.ExtraTransition P4)

def keepT (t : ExtraTransitionJ P1 P2 P4) : KeptT P1 P2 P4 :=
  { first :=
      { first :=
          { priv := t.first.first.priv, pfs := t.first.first.pfs,
            flags := t.first.first.flags, started := t.first.first.started,
            decision := t.first.first.decision, entered := t.first.first.entered,
            retired := t.first.first.retired, kdone := t.first.first.kdone,
            kactive := t.first.first.kactive, kentered := t.first.first.kentered,
            sent := t.first.first.sent, props := t.first.first.props },
        second :=
          { first :=
              { priv := t.first.second.first.priv },
            second := () } },
    second := t.second }

def fillT (t : KeptT P1 P2 P4) : ExtraTransitionJ P1 P2 P4 :=
  { first :=
      { first :=
          { priv := t.first.first.priv, pfs := t.first.first.pfs,
            flags := t.first.first.flags, started := t.first.first.started,
            decision := t.first.first.decision, entered := t.first.first.entered,
            unstable := ∅, deadlines := fun _ => none,
            retired := t.first.first.retired, kdone := t.first.first.kdone,
            kactive := t.first.first.kactive, kentered := t.first.first.kentered,
            sent := t.first.first.sent, props := t.first.first.props },
        second :=
          { first :=
              { priv := t.first.second.first.priv, ckreach := fun _ => none,
                fetchreach := fun _ => none, decreach := fun _ => none,
                stablereach := fun _ => none },
            second := { learn := fun _ => none } } },
    second := t.second }

abbrev ExtraTransition (P1 P2 P4 : Type) :=
  JoinToExample.X2 (KeptT P1 P2 P4) (Set (NodeID × NodeID))

inductive Task where
  | goodF (src at_ : NodeID)
  | badF (src at_ : NodeID)
  | slotF (x : NodeID) (num : SeqNum)
  deriving DecidableEq

abbrev sig (PC P1 P2 P4 M : Type) :
    ProofBuilder.Sig ReplicatedLogServiceAPI.ParametersJ PC M :=
  .mk (ExtraState P1 P2 P4) (ExtraTransition P1 P2 P4) NodeJ
    ReplicatedLogServiceAPI.ContextJ ReplicatedLogServiceAPI.QueryJ Task

abbrev SigI (M P1 P2 P4 : Type) := sig (PrePrivateCallJ M P1 P2 P4) P1 P2 P4 (Message M)

abbrev State (P1 P2 P4 : Type) := ProofBuilder.AbstractState (ExtraState P1 P2 P4) NodeJ

abbrev Transition (P1 P2 P4 Nonce : Type) :=
  AbstractNetwork.Transition ReplicatedLogServiceAPI.ContextJ Nonce (ExtraTransition P1 P2 P4)

abbrev TransitionC (P1 P2 P4 Nonce : Type) :=
  AbstractNetwork.Transition ReplicatedLogServiceAPI.ContextJ Nonce (ExtraTransitionJ P1 P2 P4)

def jSt (st : State P1 P2 P4) : StateJ P1 P2 P4 :=
  { stable := st.stable, delay := st.delay, time := st.time, extra := fillX st.extra.first,
    nodes := st.nodes }

def resetJ (s : StateJ P1 P2 P4) : StateJ P1 P2 P4 :=
  { stable := s.stable, delay := s.delay, time := s.time, extra := fillX (keepX s.extra),
    nodes := s.nodes }

def jTr (tr : Transition P1 P2 P4 Nonce) : TransitionC P1 P2 P4 Nonce :=
  { base := tr.base, abs := fillT tr.abs.first }

noncomputable abbrev J (M P1 P2 P4 Nonce : Type) :=
  LogServiceJoin.spec (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce)

noncomputable def postJ (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (pc : PrePrivateCallJ M P1 P2 P4) (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) :
    StateJ P1 P2 P4 :=
  resetJ <| ProofBuilder.next (J M P1 P2 P4 Nonce).Tickp ((J M P1 P2 P4 Nonce).extra' crypto codec pc)
    ((J M P1 P2 P4 Nonce).node' crypto codec pc) (jSt st) (jTr tr)

def Decided (wf : Runtime.Message → Bool) (s : StateJ P1 P2 P4) (p : NodeID × NodeID) :
    Prop :=
  Runs wf s p.1 p.2 ∨ FetchReady wf s p.1 p.2

def GoodCtx (wf : Runtime.Message → Bool) (s : StateJ P1 P2 P4) (p : NodeID × NodeID) :
    Prop :=
  s.stable = true ∧ ClocksFresh s ∧
  p.2 < s.nodes.length ∧ s.nodes[p.2]!.isSome = true ∧
  (∀ h : NodeID, h < s.nodes.length ∧ s.nodes[h]!.isSome = true →
    CaughtUp s p.1 p.2 h) ∧
  s.extra.first.second.second.params.allotment > 0 ∧
  s.extra.first.second.second.params.allotment * issuers s <
    s.extra.first.second.second.params.capacity ∧
  0 < period s ∧ period s < s.extra.first.second.second.params.window ∧
  CastsAgreeR s ∧ ¬ Runs wf s p.1 p.2 ∧ ¬ FetchReady wf s p.1 p.2

def Moves (s s' : StateJ P1 P2 P4) (p : NodeID × NodeID) : Prop :=
  p.2 < s.nodes.length ∧ s.nodes[p.2]!.isSome = true ∧
  p.2 < s'.nodes.length ∧ s'.nodes[p.2]!.isSome = true ∧
  ExecutionLedger.expected s'.nodes[p.2]!.get!.first.second.first.ledger p.1 ≠
    ExecutionLedger.expected s.nodes[p.2]!.get!.first.second.first.ledger p.1

noncomputable def epochOf (s : StateJ P1 P2 P4) : Nat := maxEpoch s

def Required (wf : Runtime.Message → Bool) (good : Set (NodeID × NodeID))
    (goodEpochs : Set Nat) (s s' : StateJ P1 P2 P4) : Set (NodeID × NodeID) :=
  {p | p ∈ good ∧ GoodCtx wf s p ∧ ¬ Decided wf s' p ∧ ¬ Moves s s' p} ∪
  {p | GoodCtx wf s p ∧ epochOf s' = epochOf s + 1 ∧ epochOf s' ∈ goodEpochs ∧
    ¬ Decided wf s' p ∧ ¬ Moves s s' p}

noncomputable def tickI : (SigI M P1 P2 P4).TickP :=
  fun st => (J M P1 P2 P4 Nonce).Tickp (jSt st)

noncomputable def extraI (wf : Runtime.Message → Bool) : (SigI M P1 P2 P4).ExtraStep Nonce :=
  fun crypto codec pc st tr =>
    { first := keepX ((J M P1 P2 P4 Nonce).extra' crypto codec pc (jSt st) (jTr tr)),
      second :=
        { good := tr.abs.second ∪ Required wf st.extra.second.good st.extra.second.goodEpochs
            (jSt st) (postJ crypto codec pc st tr),
          goodEpochs := st.extra.second.goodEpochs } }

noncomputable def nodeI : (SigI M P1 P2 P4).NodeStep Nonce :=
  fun crypto codec pc st tr id n =>
    (J M P1 P2 P4 Nonce).node' crypto codec pc (jSt st) (jTr tr) id n

noncomputable def postI (wf : Runtime.Message → Bool) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (pc : PrePrivateCallJ M P1 P2 P4)
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) : State P1 P2 P4 :=
  ProofBuilder.next (tickI (M := M) (Nonce := Nonce)) (extraI wf crypto codec pc)
    (nodeI crypto codec pc) st tr

noncomputable def fairI (wf : Runtime.Message → Bool) : (SigI M P1 P2 P4).FairP Nonce :=
  fun crypto codec pc task st tr =>
    let st' := postI wf crypto codec pc st tr
    match task with
    | .goodF src at_ =>
      (src, at_) ∈ st.extra.second.good → GoodCtx wf (jSt st) (src, at_) →
        Decided wf (jSt st') (src, at_) ∨ Moves (jSt st) (jSt st') (src, at_)
    | .badF src at_ =>
      (src, at_) ∉ st.extra.second.good → GoodCtx wf (jSt st) (src, at_) →
        epochOf (jSt st') > epochOf (jSt st) ∨ Decided wf (jSt st') (src, at_) ∨
          (src, at_) ∈ st'.extra.second.good ∨ Moves (jSt st) (jSt st') (src, at_)
    | .slotF x num => FairSlotI (jSt st) (jSt st') x num

def EpochsOk (st : State P1 P2 P4) : Prop :=
  (∃ h, h < st.nodes.length ∧ st.nodes[h]!.isSome = true) →
    ∀ e, ∃ e', e' > e ∧ e' ∈ st.extra.second.goodEpochs

noncomputable def initI : (SigI M P1 P2 P4).InitP :=
  fun pc params st => (J M P1 P2 P4 Nonce).Init pc params (jSt st) ∧ EpochsOk st

noncomputable def spec (wf : Runtime.Message → Bool) :
    ProofBuilder.Vertex (SigI M P1 P2 P4) Nonce :=
  { ctx0 := (J M P1 P2 P4 Nonce).ctx0, Eqvctx := (J M P1 P2 P4 Nonce).Eqvctx,
    Eqvqy := (J M P1 P2 P4 Nonce).Eqvqy,
    Init := initI (M := M) (Nonce := Nonce), Tickp := tickI (M := M) (Nonce := Nonce),
    Qyp := fun crypto codec pc st id evt q =>
      (J M P1 P2 P4 Nonce).Qyp crypto codec pc (jSt st) id evt q,
    extra' := extraI wf, node' := nodeI, Fair := fairI wf }

abbrev ParamsOk {P2 Nonce : Type} :
    List (Option ReplicatedLogServiceAPI.ParametersJ) → Prop :=
  LogServiceJoin.ParamsOk (P2 := P2) (Nonce := Nonce)

noncomputable def contextStep (wf : Runtime.Message → Bool) :
    (SigI M P1 P2 P4).ContextStep Nonce :=
  some fun crypto codec pc st tr =>
    match tr.base with
    | .local_ dest ctx l =>
      dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true →
      ∃ (lsctx : ReplicatedLogServiceAPI.Context) (q : ReplicatedLogServiceAPI.QueryJ),
        (J M P1 P2 P4 Nonce).Qyp crypto codec pc (jSt st) dest
          (EnumeratedNetwork.transitionEvent crypto tr.base) q ∧
        CtxOk (jSt st) lsctx ∧
        (match l with | .message _ _ _ _ => lsctx.incoming () = none | _ => True) ∧
        ctx = ReplicatedLogServiceImplementation.contextJ wf codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q lsctx
    | .global _ => True

noncomputable def proofSpec (wf : Runtime.Message → Bool) :
    ProofBuilder.Spec (SigI M P1 P2 P4) Nonce :=
  { ParamsOk := ParamsOk (P2 := P2) (Nonce := Nonce), vx := spec wf }

end AbstractLogServiceChild
