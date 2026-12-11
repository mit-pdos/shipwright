import Lib4.Pbft3.JoinToExample
import Lib4.ReplicatedLogService.Defs
import Lib4.Core.Window.RV
import Lib4.Core.Window.Kept
import Lib4.ReplicatedLogService.Pair

open Runtime (NodeID Time)
open ProtocolDefinitions (SeqNum ViewValue ViewProof ValueCertificate Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical
open CoreStep
open CoreWindow (dueBoundOf)

namespace ReplicatedLogServiceRestriction

noncomputable def StepViewsM {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) : Prop :=
  match tr.base, qy with
  | .local_ id _ _, some q =>
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    let mtr := mTr wf pcall0 cparams crypto codec st tr qy
    let mpcall := mpc pcall0 codec
    st'.nodes.length = st.nodes.length ∧
    (∀ i : Nat, i < st.nodes.length → st'.nodes[i]!.isSome =
        st.nodes[i]!.isSome) ∧
    (match mtr.base with
     | .local_ mdest mctx ml =>
       mdest = id ∧
       (match ml with | .timeout _ => true | _ => false) =
         (match evt with | .timeout _ => true | _ => false) ∧
       mctx = (cCtx wf crypto codec tr q).first.second
     | .global _ => False) ∧
    CoreView.mergeNode st'.nodes[id]!.get!.first.second =
      AbstractCore.nextNodeLocal mpcall crypto
        (coreCodec codec) (mSt st) mtr (CoreView.mergeNode st.nodes[id]!.get!.first.second) ∧
    (mSt st).nodes.length = st.nodes.length ∧
        (mSt st).extra.params = st.extra.first.second.second.params ∧
    (∀ i : Nat, i < st.nodes.length ∧ i ≠ id ∧ st.nodes[i]!.isSome = true →
      st'.nodes[i]!.get!.first.second = st.nodes[i]!.get!.first.second)
  | _, _ => False

noncomputable def StepViewsX {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) : Prop :=
  match tr.base, qy with
  | .local_ id ctx _, some q =>
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    let xn := st.nodes[id]!.get!.first.second.first.ledger
    st'.nodes.length = st.nodes.length ∧
    (∀ i : Nat, i < st.nodes.length → st'.nodes[i]!.isSome =
        st.nodes[i]!.isSome) ∧
    st'.nodes[id]!.get!.first.second.first.ledger =
      (if !(match evt with | .timeout _ => true | _ => false) then
        stepLedger wf pcall0 codec st id evt q ctx.checkRequest
      else xn) ∧
    (∀ i : Nat, i < st.nodes.length ∧ i ≠ id ∧ st.nodes[i]!.isSome = true →
      st'.nodes[i]!.get!.first.second.first.ledger =
        st.nodes[i]!.get!.first.second.first.ledger)
  | _, _ => False

noncomputable def nStar {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (st : State P1 P2 P4) (src at_ : NodeID) : SeqNum :=
  if h : ∃ n : SeqNum, ReadyAt wf st src at_ n ∧
      ∀ j : SeqNum, j < n → ¬ ReadyAt wf st src at_ j then
    Classical.choose h
  else
    0

theorem least_witness (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ j, j < n → ¬ P j :=
  ⟨Nat.find h, Nat.find_spec h, fun _ hj => Nat.find_min h hj⟩

theorem nStar_spec {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (st : State P1 P2 P4) (src at_ : NodeID) (h : FetchReady wf st src at_) :
    ReadyAt wf st src at_ (nStar wf st src at_) ∧
    ∀ j : SeqNum, j < nStar wf st src at_ → ¬ ReadyAt wf st src at_ j := by
  obtain ⟨_, _, hex⟩ := h
  have hl := least_witness _ hex
  unfold nStar
  simp only [hl, ↓reduceDIte]
  exact Classical.choose_spec hl

noncomputable def SrcMoves {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) : Prop :=
  let st' := nextState wf pcall0 cparams crypto codec st tr qy
  at_ < st.nodes.length ∧ st.nodes[at_]!.isSome = true ∧
  at_ < st'.nodes.length ∧ st'.nodes[at_]!.isSome = true ∧
  ExecutionLedger.expected st'.nodes[at_]!.get!.first.second.first.ledger src ≠
    ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src

def dueBound {P1 P2 P4 : Type} (st : State P1 P2 P4) (src : NodeID) : Nat :=
  LeafStep.dueBoundOf st.extra.first.second.second.clocks src
    st.nodes[src]!.get!.first.second.second.sent st.extra.first.second.second.params.duration
    st.delay

def sat (a : Int) : Nat := if a > 0 then a.toNat else 0

def HbArmed {P1 P2 P4 : Type} (st : State P1 P2 P4) (h : NodeID) : Prop :=
  ∃ b : SeqNum, Dafny.IMap.Mem st.extra.first.second.first.fetchreach (h, h, b)

noncomputable def hbDl {P1 P2 P4 : Type} (st : State P1 P2 P4) (h : NodeID) :
    Nat :=
  if hx : ∃ d : Nat, ∃ b : SeqNum,
      Dafny.IMap.Mem st.extra.first.second.first.fetchreach (h, h, b) ∧
      (st.extra.first.second.first.fetchreach (h, h, b)).get! = d then
    Nat.find hx
  else 0

def lsView {P1 P2 P4 : Type} (st : State P1 P2 P4) : CoreSH.View P2 :=
  { ex := mergeX st.extra.first.second,
    nd := fun i => CoreView.mergeNode st.nodes[i]!.get!.first.second,
    alive := fun i => st.nodes[i]!.isSome, size := st.nodes.length,
    time := st.time, delay := st.delay }

noncomputable def hbNext {P1 P2 P4 : Type} (st : State P1 P2 P4) (h : NodeID) :
    Nat :=
  if HbArmed st h then hbDl st h + 1
  else dueBound st h + st.delay + 2

noncomputable def P1Ctx {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src : NodeID) (cnt : Counter) (at_ : NodeID) : Prop :=
  InvarHelper wf pcall0 codec st ∧
  ProofBuilder.QueryValidity crypto codec
    ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
      crypto codec pcall0) st tr.base qy ∧
  st.stable = true ∧
  at_ < st.nodes.length ∧ st.nodes[at_]!.isSome = true ∧
  ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src = cnt ∧
  (∀ h : NodeID, h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
    CaughtUp st src at_ h) ∧
  st.extra.first.second.second.params.allotment > 0 ∧
  st.extra.first.second.second.params.allotment * issuers st <
    st.extra.first.second.second.params.capacity ∧
  0 < period st ∧ period st < st.extra.first.second.second.params.window ∧
  CastsAgreeR st ∧
  ¬ Runs wf st src at_ ∧
  ¬ SrcMoves wf pcall0 cparams crypto codec st tr qy src at_ ∧
  AbstractReplicatedLogService.ContextStep (aState wf codec st)
    { base := tr.base, abs := interpretTransition wf pcall0 cparams crypto
        codec st tr qy }

noncomputable def P1Dec {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src : NodeID) (cnt : Counter) (at_ : NodeID) : Prop :=
  let st' := nextState wf pcall0 cparams crypto codec st tr qy
  let _vx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf
  let _rtr := rTr wf pcall0 cparams crypto codec tr qy
  at_ < st'.nodes.length ∧ st'.nodes[at_]!.isSome = true ∧
  FetchReady wf st' src at_ ∧
  let n := nStar wf st src at_
  let n' := nStar wf st' src at_
  let e := st.nodes[at_]!.get!.first.second.first.ledger.exec
  let e' := st'.nodes[at_]!.get!.first.second.first.ledger.exec
  (n' + 1 - e' < n + 1 - e ∨ (n' + 1 - e' = n + 1 - e ∧ e' = e ∧
    ¬ FairU wf pcall0 cparams crypto codec (.extraF (.slotF at_ e)) st tr qy))

noncomputable def leastOf (xs : Finset Nat) : Nat :=
  if h : ∃ x, x ∈ xs ∧ ∀ y, y ∈ xs → x ≤ y then Classical.choose h else 0

theorem leastOf_spec (xs : Finset Nat) (h : xs ≠ ∅) :
    leastOf xs ∈ xs ∧ ∀ y, y ∈ xs → leastOf xs ≤ y := by
  have hne : xs.Nonempty := Finset.nonempty_iff_ne_empty.mpr h
  have hl : ∃ x, x ∈ xs ∧ ∀ y, y ∈ xs → x ≤ y :=
    ⟨xs.min' hne, xs.min'_mem hne, fun y hy => xs.min'_le y hy⟩
  unfold leastOf
  simp only [hl, ↓reduceDIte]
  exact Classical.choose_spec hl

def gMul (a b : Nat) : Nat :=
  a * b

def gLeader {P1 P2 P4 : Type} (st : State P1 P2 P4) : Nat :=
  ProtocolDefinitions.leader st.extra.first.second.second.params.leader0
    st.nodes.length (maxEpoch st)

def gk {P1 P2 P4 : Type} (st : State P1 P2 P4) : Nat :=
  5 * st.delay + 7

def gp {P1 P2 P4 : Type} (st : State P1 P2 P4) : Nat :=
  st.extra.first.second.second.params.duration + 2 * st.delay + 3

def gBud4 {P1 P2 P4 : Type} (st : State P1 P2 P4) : Nat :=
  gp st + st.extra.first.second.second.params.capacity * gp st + gk st + 1

def cm {P1 P2 P4 : Type} (st : State P1 P2 P4) : Nat :=
  st.extra.first.second.second.params.duration + 2 * st.delay + 3

def max2 (a b : Nat) : Nat := if a > b then a else b

def min2 (a b : Nat) : Nat := if a < b then a else b

def tsgmax {P1 P2 P4 : Type} (st : State P1 P2 P4) : Nat :=
  st.extra.first.second.second.params.duration + 2 * st.delay + 3 + cm st

def cC {P1 P2 P4 : Type} (st : State P1 P2 P4) : Nat :=
  cm st + tsgmax st

def cf {P1 P2 P4 : Type} (st : State P1 P2 P4) : Nat :=
  gp st + cm st + 1

def askmax {P1 P2 P4 : Type} (st : State P1 P2 P4) : Nat :=
  gp st + cm st + period st * cf st + 1

def tshmax {P1 P2 P4 : Type} (st : State P1 P2 P4) : Nat :=
  st.extra.first.second.second.params.duration + 2 * st.delay + 3 + askmax st

def cf2 {P1 P2 P4 : Type} (st : State P1 P2 P4) : Nat :=
  st.extra.first.second.second.params.duration + 4 * cm st + 6 * st.delay + 10

def vm {P1 P2 P4 : Type} (st : State P1 P2 P4) : Nat :=
  st.delay + 2

def tbmax {P1 P2 P4 : Type} (st : State P1 P2 P4) : Nat :=
  gMul (period st) (cf2 st) + cf2 st + vm st + cm st

def k5 {P1 P2 P4 : Type} (st : State P1 P2 P4) : Nat :=
  5 * st.delay + 7

def tamax {P1 P2 P4 : Type} (st : State P1 P2 P4) : Nat :=
  gp st + period st * gp st + k5 st

def tr {P1 P2 P4 : Type} (st : State P1 P2 P4) : Nat :=
  tamax st + tbmax st + tshmax st + 3

def qb {P1 P2 P4 : Type} (st : State P1 P2 P4) : Nat :=
  gp st + 5 * st.delay + 6

def uu {P1 P2 P4 : Type} (st : State P1 P2 P4) : Nat :=
  tr st + qb st + tshmax st + 2

def rmax1 {P1 P2 P4 : Type} (st : State P1 P2 P4) : Nat :=
  st.extra.first.second.second.params.capacity + 1

def bPost {P1 P2 P4 : Type} (st : State P1 P2 P4) : Nat :=
  gBud4 st + gMul (rmax1 st) (uu st)

def bLate {P1 P2 P4 : Type} (st : State P1 P2 P4) : Nat :=
  cC st + 1 + bPost st

def bStar {P1 P2 P4 : Type} (st : State P1 P2 P4) : Nat :=
  (st.delay + 1) + gk st + bLate st

def GoodStatic {P1 P2 P4 : Type} (st : State P1 P2 P4) (e : Nat) : Prop :=
  let params := st.extra.first.second.second.params
  let leader := ProtocolDefinitions.leader params.leader0 st.nodes.length e
  leader < st.nodes.length ∧ st.nodes[leader]!.isSome = true ∧
  ProtocolDefinitions.duration params.vduration st.nodes.length e >
    2 * bStar st + st.delay + 2

def s2Set {P1 P2 P4 : Type} (st : State P1 P2 P4) : Finset Nat :=
  (Finset.range st.nodes.length).filter (fun h =>
    st.nodes[h]!.isSome = true ∧
        st.nodes[h]!.get!.first.second.second.epoch < maxEpoch st)

def s3Set {P1 P2 P4 : Type} (st : State P1 P2 P4) : Finset Nat :=
  (Finset.range st.nodes.length).filter (fun h =>
    st.nodes[h]!.isSome = true ∧
        st.nodes[h]!.get!.first.second.second.suspected ≤ maxEpoch st)

noncomputable def s4Set {P1 P2 P4 : Type} (st : State P1 P2 P4) : Finset Nat :=
  (Finset.range st.nodes.length).filter (fun h =>
    st.nodes[h]!.isSome = true ∧ maxEpoch st ∉ st.nodes[h]!.get!.second.voted)

noncomputable def tCount {P1 P2 P4 : Type} (st : State P1 P2 P4) : Nat :=
  (s2Set st).card + (s3Set st).card + (s4Set st).card

noncomputable def srcSlot {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (st : State P1 P2 P4) (src at_ : NodeID) : Nat :=
  let xn := st.nodes[at_]!.get!.first.second.first.ledger
  let lg := st.extra.first.first.log
  let size := issuers st
  let ks := (Finset.range (xn.exec + 1)).filter (fun k =>
    src < (fold wf lg size k).done.length ∧
    ((fold wf lg size k).done[src]!).length = ExecutionLedger.expected xn src)
  if ks = ∅ then 0 else leastOf ks

def CanFetch {P1 P2 P4 : Type} (st : State P1 P2 P4) (y : NodeID) : Prop :=
  st.nodes[y]!.get!.first.second.second.held.size > 0

noncomputable def badMeasure {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (st : State P1 P2 P4) (src at_ : NodeID) :
    Nat × ProofBuilder.AbstractTask Task :=
  let j0 := ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src
  let key0 := (src, j0)
  let e := maxEpoch st
  let t := tCount st
  if s2Set st ≠ ∅ then
    let y := leastOf (s2Set st)
    let atE := (Finset.range st.nodes.length).filter (fun h =>
      st.nodes[h]!.isSome = true ∧ st.nodes[h]!.get!.first.second.second.epoch = e)
    let n := if atE ≠ ∅ then leastOf atE else 0
    (t, .extraF (.view (.client (.view (.gossipF n y e)))))
  else if s3Set st ≠ ∅ then
    let y := leastOf (s3Set st)
    (t, .extraF (.view (.client (.view (.suspectF y key0 e)))))
  else if s4Set st ≠ ∅ then
    let y := leastOf (s4Set st)
    (t, .extraF (.view (.client (.client (.heartbeatF y)))))
  else
    (t, .extraF (.client (.certifyF e)))

def leaderDist (l h size : Nat) : Nat :=
  if l ≤ h then h - l else sat ((h : Int) + size - l)

noncomputable def nextGood {P1 P2 P4 : Type} (st : State P1 P2 P4) (e : Nat) :
    Nat :=
  if h : ∃ k : Nat, k > e ∧ GoodStatic st k ∧ ∀ j : Nat, e < j ∧ j < k →
    ¬ GoodStatic st j then
    Classical.choose h
  else
    e + 1

noncomputable def P2Ctx {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src : NodeID) (cnt : Counter) (at_ : NodeID) : Prop :=
  P1Ctx wf pcall0 cparams crypto codec st tr qy src cnt at_ ∧
  ClocksFresh st ∧
  ¬ FetchReady wf st src at_

theorem coreStepOk_p1 {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src : NodeID) (cnt : Counter) (at_ : NodeID)
    (h : P1Ctx wf pcall0 cparams crypto codec st tr qy src cnt at_) :
    CoreStepOk wf pcall0 crypto codec st tr qy :=
  coreStepOk_qv wf pcall0 crypto codec st tr qy h.2.1 h.1

theorem coreStepOk_p2 {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src : NodeID) (cnt : Counter) (at_ : NodeID)
    (h : P2Ctx wf pcall0 cparams crypto codec st tr qy src cnt at_) :
    CoreStepOk wf pcall0 crypto codec st tr qy :=
  coreStepOk_p1 wf pcall0 cparams crypto codec st tr qy src cnt at_ h.1

noncomputable def P2Same {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src : NodeID) (cnt : Counter) (at_ : NodeID) : Prop :=
  let st' := nextState wf pcall0 cparams crypto codec st tr qy
  st'.nodes.length = st.nodes.length ∧
  (∀ i : Nat, i < st.nodes.length → st'.nodes[i]!.isSome =
      st.nodes[i]!.isSome) ∧
  st'.stable = true ∧ ClocksFresh st' ∧
  InvarHelper wf pcall0 codec st' ∧
  LogExtends st.extra.first.first.log st'.extra.first.first.log ∧
  ExecutionLedger.expected st'.nodes[at_]!.get!.first.second.first.ledger src =
    ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src ∧
  ¬ Runs wf st' src at_ ∧
  ¬ FetchReady wf st' src at_ ∧
  maxEpoch st' = maxEpoch st ∧
  (∀ h : Nat, h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
    (∀ m, m ∈ st.nodes[h]!.get!.first.second.first.ledger.log ∧
      m ≥ st'.nodes[h]!.get!.first.second.first.ledger.low →
      m ∈ st'.nodes[h]!.get!.first.second.first.ledger.log) ∧
    (∀ m, HasSlot st.nodes[h]!.get!.first.second.first.ledger m →
        HasSlot st'.nodes[h]!.get!.first.second.first.ledger m) ∧
    st'.nodes[h]!.get!.first.second.first.ledger.low ≥
      st.nodes[h]!.get!.first.second.first.ledger.low ∧
    st'.nodes[h]!.get!.first.second.first.ledger.low ≤
      st'.nodes[h]!.get!.first.second.first.ledger.exec ∧
    st'.nodes[h]!.get!.first.second.first.ledger.exec ≥
      st.nodes[h]!.get!.first.second.first.ledger.exec ∧
    st'.nodes[h]!.get!.first.second.second.epoch ≥
      st.nodes[h]!.get!.first.second.second.epoch ∧
    st'.nodes[h]!.get!.first.second.second.suspected ≥
      st.nodes[h]!.get!.first.second.second.suspected ∧
    st.nodes[h]!.get!.second.voted ⊆ st'.nodes[h]!.get!.second.voted ∧
    (∀ s : NodeID, s < issuers st →
      ExecutionLedger.expected st'.nodes[h]!.get!.first.second.first.ledger s ≥
        ExecutionLedger.expected st.nodes[h]!.get!.first.second.first.ledger s))

def BadRestDec (same fair : Prop) : Prop :=
  same ∧ ¬ fair

noncomputable def P2Level {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (src : NodeID)
    (cnt : Counter) (at_ : NodeID) : Prop :=
  P2Ctx wf pcall0 cparams crypto codec st tr qy src cnt at_ ∧
  P2Same wf pcall0 cparams crypto codec st tr qy src cnt at_ ∧
  let st' := nextState wf pcall0 cparams crypto codec st tr qy
  s2Set st' = s2Set st ∧ s3Set st' = s3Set st ∧ s4Set st' = s4Set st

noncomputable def BadStepOk {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) : Prop :=
  let st' := nextState wf pcall0 cparams crypto codec st tr qy
  let _vx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf
  let _rtr := rTr wf pcall0 cparams crypto codec tr qy
  at_ < st'.nodes.length ∧ st'.nodes[at_]!.isSome = true ∧
  let bm := badMeasure wf st src at_
  let bm' := badMeasure wf st' src at_
  BadRestDec (bm'.2 = bm.2)
    (FairV wf pcall0 cparams crypto codec bm.2 st tr qy)

noncomputable def gMax (xs : Finset Nat) : Nat :=
  if xs = ∅ then 0
  else if h : ∃ x, x ∈ xs ∧ ∀ y, y ∈ xs → x ≥ y then Classical.choose h
  else 0

theorem gMax_spec (xs : Finset Nat) : (xs = ∅ → gMax xs = 0) ∧
    (xs ≠ ∅ → gMax xs ∈ xs ∧ ∀ y, y ∈ xs → y ≤ gMax xs) := by
  refine ⟨fun h => by simp [gMax, h], fun h => ?_⟩
  have hne : xs.Nonempty := Finset.nonempty_iff_ne_empty.mpr h
  have hl : ∃ x, x ∈ xs ∧ ∀ y, y ∈ xs → x ≥ y :=
    ⟨xs.max' hne, xs.max'_mem hne, fun y hy => xs.le_max' y hy⟩
  unfold gMax
  simp only [h, hl, ↓reduceIte, ↓reduceDIte]
  exact Classical.choose_spec hl

noncomputable def gn {P1 P2 P4 : Type} (st : State P1 P2 P4) (src : NodeID) : Nat :=
  let raw := hbNext st (gLeader st)
  if raw > st.time then raw else st.time

def GBase {P1 P2 P4 : Type} (st : State P1 P2 P4) (src at_ : NodeID) : Prop :=
  at_ < st.nodes.length ∧ st.nodes[at_]!.isSome = true ∧
  GoodStatic st (maxEpoch st)

def GLearnOk {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (c : ViewProof) : Prop :=
  let lpcall := pcall0.first.first (logCodec codec)
  let epcall := pcall0.second (epochCodec codec)
  Dafny.IMap.Mem st.extra.first.second.second.learn (gLeader st, maxEpoch st, c) ∧
  stateCE epcall st.extra.second.priv lpcall st.extra.first.first.priv
    (mpc pcall0 codec)
    st.extra.first.second.first.priv st.extra.first.second.second.params.window
    (maxEpoch st) c () = true

def gLv {P1 P2 P4 : Type} (st : State P1 P2 P4) (c : ViewProof) : Nat :=
  let x := (st.extra.first.second.second.learn (gLeader st, maxEpoch st, c)).get!
  if x + 1 ≥ st.time then x else st.time - 1

def GLearnMin {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4) (v : Nat) : Prop :=
  (∃ c, GLearnOk pcall0 codec st c ∧ gLv st c = v) ∧
  (∀ c, GLearnOk pcall0 codec st c → v ≤ gLv st c)

noncomputable def gDl5 {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4) : Nat :=
  if ∃ c, GLearnOk pcall0 codec st c then
    if h : ∃ v : Nat, GLearnMin pcall0 codec st v then Classical.choose h else 0
  else
    0

noncomputable def gMissing {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (st : State P1 P2 P4) (src at_ : NodeID) : Finset Nat :=
  let xl := st.nodes[gLeader st]!.get!.first.second.first.ledger
  (Finset.range (srcSlot wf st src at_)).filter (fun m => ¬ HasSlot xl m)

def countAhead : List CoreAPI.Key → CoreAPI.Key →
    Dafny.Map CoreAPI.Key SeqNum → Nat
  | [], _, _ => 0
  | x :: rest, key, inflight =>
    if x = key then 0
    else (if x ∈ inflight then 0 else 1) + countAhead rest key inflight

noncomputable def gDl0 {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (src at_ : NodeID) : Nat :=
  let ml := st.nodes[gLeader st]!.get!.first.second
  let key0 :=
    (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src)
  let dl := st.extra.first.first.deadlines
  let e := maxEpoch st
  let ns := if key0 ∈ ml.inflight then ml.inflight.get! key0 else 0
  gMax (((Finset.range (ns + 1)).filter (fun m =>
      ¬ RecordedSomewhere st m ∧ Dafny.IMap.Mem dl (m, e))).image
    (fun m => (dl (m, e)).get!))

def GS5 {P1 P2 P4 : Type} (st : State P1 P2 P4) (src : NodeID) : Prop :=
  st.nodes[gLeader st]!.get!.first.second.second.epoch < maxEpoch st

def GS32 {P1 P2 P4 : Type} (st : State P1 P2 P4) (src at_ : NodeID) : Prop :=
  let j0 := ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src
  ExecutionLedger.expected st.nodes[gLeader st]!.get!.first.second.first.ledger src <
    j0 ∨ (src, j0) ∉ st.nodes[gLeader st]!.get!.first.second.second.held

def GS1 {P1 P2 P4 : Type} (st : State P1 P2 P4) (src at_ : NodeID) : Prop :=
  (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src) ∉
    st.nodes[gLeader st]!.get!.first.second.second.inflight

def LOk {P1 P2 P4 : Type} (st : State P1 P2 P4) : Prop :=
  gLeader st < st.nodes.length ∧ st.nodes[gLeader st]!.isSome = true

def rLo {P1 P2 P4 : Type} (st : State P1 P2 P4) : Nat :=
  st.nodes[gLeader st]!.get!.first.second.first.ledger.low

def rb {P1 P2 P4 : Type} (st : State P1 P2 P4) : Nat :=
  rLo st + period st

def cop {P1 P2 P4 : Type} (st : State P1 P2 P4) (h : NodeID) : Nat :=
  let l := gLeader st
  let k := (l, h, rb st)
  max2 (if Dafny.IMap.Mem st.extra.first.second.first.ckreach k then (st.extra.first.second.first.ckreach k).get! + 1
    else dueBound st l + st.delay + 2) st.time

def vCop {P1 P2 P4 : Type} (st : State P1 P2 P4) (h : NodeID) : Nat :=
  let l := gLeader st
  let k := (h, l, rb st)
  max2 (if Dafny.IMap.Mem st.extra.first.second.first.ckreach k then (st.extra.first.second.first.ckreach k).get! + 1
    else dueBound st h + st.delay + 2) st.time

def AnsAny {P1 P2 P4 : Type} (st : State P1 P2 P4) (th : Nat) : Prop :=
  ∃ x : Nat, x ≥ th ∧
    Dafny.IMap.Mem st.extra.first.second.first.stablereach (gLeader st, x)

def AnsIs {P1 P2 P4 : Type} (st : State P1 P2 P4) (th v : Nat) : Prop :=
  let sr := st.extra.first.second.first.stablereach
  let l := gLeader st
  (∃ x : Nat, x ≥ th ∧ Dafny.IMap.Mem sr (l, x) ∧ (sr (l, x)).get! = v) ∧
  (∀ x : Nat, x ≥ th ∧ Dafny.IMap.Mem sr (l, x) → v ≤ (sr (l, x)).get!)

noncomputable def ans {P1 P2 P4 : Type} (st : State P1 P2 P4) (th : Nat) :
    Nat :=
  if AnsAny st th then
    if h : ∃ v : Nat, AnsIs st th v then Classical.choose h else 0
  else
    0

def rLh {P1 P2 P4 : Type} (st : State P1 P2 P4) (h : NodeID) : Nat :=
  let a := st.nodes[h]!.get!.first.second.first.answered
  let l := gLeader st
  if l ∈ a ∧ (a.get! l).1 ≥ st.nodes[h]!.get!.first.second.first.ledger.low then
    (a.get! l).2 + st.extra.first.second.second.params.duration + st.delay + 2
  else 0

noncomputable def gMin (xs : Finset Nat) : Nat :=
  if xs = ∅ then 0
  else if h : ∃ x, x ∈ xs ∧ ∀ y, y ∈ xs → x ≤ y then Classical.choose h
  else 0

theorem gMin_spec (xs : Finset Nat) : (xs = ∅ → gMin xs = 0) ∧
    (xs ≠ ∅ → gMin xs ∈ xs ∧ ∀ y, y ∈ xs → gMin xs ≤ y) := by
  refine ⟨fun h => by simp [gMin, h], fun h => ?_⟩
  have hne : xs.Nonempty := Finset.nonempty_iff_ne_empty.mpr h
  have hl : ∃ x, x ∈ xs ∧ ∀ y, y ∈ xs → x ≤ y :=
    ⟨xs.min' hne, xs.min'_mem hne, fun y hy => xs.min'_le y hy⟩
  unfold gMin
  simp only [h, hl, ↓reduceIte, ↓reduceDIte]
  exact Classical.choose_spec hl

noncomputable def fAsks {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (h : NodeID) : Finset Nat :=
  let fr := st.extra.first.second.first.fetchreach
  let l := gLeader st
  ((Finset.range st.nodes[h]!.get!.first.second.first.ledger.low).filter
      (fun s => Dafny.IMap.Mem fr (l, h, s))).image
    (fun s => max2 ((fr (l, h, s)).get! + 1) st.time)

def LAsks {P1 P2 P4 : Type} (st : State P1 P2 P4) : Prop :=
  let ml := st.nodes[gLeader st]!.get!.first.second
  ml.held.size > 0 ∨ ml.ledger.hi > ml.ledger.exec

noncomputable def nextAskA {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (src : NodeID) : Nat :=
  let l := gLeader st
  let xl := st.nodes[l]!.get!.first.second.first.ledger
  let rest := if xl.exec < rb st then rb st - xl.exec else 0
  (if LAsks st then dueBound st l + st.delay + 2 else gn st src + cm st) +
                                                            rest * cf st

noncomputable def askX {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (src h : NodeID) : Nat :=
  let xl := st.nodes[gLeader st]!.get!.first.second.first.ledger
  let nxt := if xl.exec ≥ rb st then cop st h else nextAskA st src
  let fa := fAsks st h
  if fa ≠ ∅ then min2 (gMin fa) nxt else nxt

noncomputable def ts {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (src h : NodeID) : Nat :=
  max2 (askX st src h) (rLh st h + askmax st) + st.delay + 1

def cands {P1 P2 P4 : Type} (st : State P1 P2 P4) (th : Nat) : Finset NodeID :=
  (Finset.range st.nodes.length).filter (fun h =>
    st.nodes[h]!.isSome = true ∧ st.nodes[h]!.get!.first.second.first.ledger.low ≥ th)

noncomputable def tSs {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (src : NodeID) (th : Nat) : Finset Nat :=
  (cands st th).image (fun h => ts st src h)

noncomputable def tsh {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (src : NodeID) (th : Nat) : Nat :=
  let c := gMin (tSs st src th)
  if AnsAny st th then min2 (max2 (ans st th + 1) st.time) c else c

noncomputable def aDl {P1 P2 P4 : Type} (st : State P1 P2 P4) : Nat :=
  let xl := st.nodes[gLeader st]!.get!.first.second.first.ledger
  let e := maxEpoch st
  let dl := st.extra.first.first.deadlines
  let sent := st.extra.first.first.sent
  gMax (((Finset.range (rb st)).filter (fun s =>
      xl.exec ≤ s ∧ s ∉ xl.log ∧ Dafny.IMap.Mem sent (s, e) ∧
          Dafny.IMap.Mem dl (s, e))).image
    (fun s => max2 ((dl (s, e)).get! + 1) st.time))

noncomputable def aFree {P1 P2 P4 : Type} (st : State P1 P2 P4) : Nat :=
  let xl := st.nodes[gLeader st]!.get!.first.second.first.ledger
  let e := maxEpoch st
  let sent := st.extra.first.first.sent
  ((Finset.range (rb st)).filter (fun s =>
    xl.exec ≤ s ∧ s ∉ xl.log ∧ ¬ Dafny.IMap.Mem sent (s, e))).card

noncomputable def ta {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (src : NodeID) : Nat :=
  let xl := st.nodes[gLeader st]!.get!.first.second.first.ledger
  let g := if aFree st > 0 ∨ xl.exec ∈ xl.log then gn st src + aFree st * gp st + k5 st else 0
  max2 (aDl st) g

def nextFH {P1 P2 P4 : Type} (st : State P1 P2 P4) (h : NodeID) : Nat :=
  let mh := st.nodes[h]!.get!.first.second
  if gLeader st ∈ AbstractLogManager.votes mh.first
    (rb st) then cop st h else cop st h + cm st

noncomputable def fAsksL {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (h : NodeID) : Finset Nat :=
  let fr := st.extra.first.second.first.fetchreach
  let l := gLeader st
  ((Finset.range (rLo st)).filter (fun s => Dafny.IMap.Mem fr (h, l, s))).image
    (fun s => max2 ((fr (h, l, s)).get! + 1) st.time)

def rll {P1 P2 P4 : Type} (st : State P1 P2 P4) (h : NodeID) : Nat :=
  let a := st.nodes[gLeader st]!.get!.first.second.first.answered
  if h ∈ a ∧ (a.get! h).1 ≥ rLo st then
    (a.get! h).2 + st.extra.first.second.second.params.duration + st.delay + 2
  else 0

def AnsHAny {P1 P2 P4 : Type} (st : State P1 P2 P4) (h : NodeID) : Prop :=
  ∃ x : Nat, x ≥ rLo st ∧
    Dafny.IMap.Mem st.extra.first.second.first.stablereach (h, x)

def AnsHIs {P1 P2 P4 : Type} (st : State P1 P2 P4) (h : NodeID)
    (v : Nat) : Prop :=
  let sr := st.extra.first.second.first.stablereach
  (∃ x : Nat, x ≥ rLo st ∧ Dafny.IMap.Mem sr (h, x) ∧ (sr (h, x)).get! = v) ∧
  (∀ x : Nat, x ≥ rLo st ∧ Dafny.IMap.Mem sr (h, x) → v ≤ (sr (h, x)).get!)

noncomputable def ansH {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (h : NodeID) : Nat :=
  if AnsHAny st h then
    if hv : ∃ v : Nat, AnsHIs st h v then Classical.choose hv else 0
  else
    0

def ask2 {P1 P2 P4 : Type} (st : State P1 P2 P4) : Nat :=
  2 * cm st + 2 * st.delay + 3

noncomputable def askS {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (h : NodeID) : Nat :=
  let fa := fAsksL st h
  let nxt := nextFH st h + st.delay + 2
  if fa ≠ ∅ then min2 (gMin fa) nxt else nxt

noncomputable def catS {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (h : NodeID) : Nat :=
  let c := max2 (askS st h) (rll st h + ask2 st) + st.delay + 1
  if AnsHAny st h then min2 (max2 (ansH st h + 1) st.time) c else c

def DecOk {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (k : NodeID × SeqNum × Nat × ValueCertificate) : Prop :=
  (certX (pcall0.first.first (logCodec codec)) st.extra.first.first.priv k.2.1
      k.2.2.1 1 k.2.2.2).isSome = true

def DAnsAny {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4) (h : NodeID)
    (s : Nat) : Prop :=
  ∃ k, Dafny.IMap.Mem st.extra.first.second.first.decreach k ∧ k.1 = h ∧ k.2.1 = s ∧
    DecOk pcall0 codec st k

def DAnsIs {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4) (h : NodeID)
    (s v : Nat) : Prop :=
  let dr := st.extra.first.second.first.decreach
  (∃ k, Dafny.IMap.Mem dr k ∧ k.1 = h ∧ k.2.1 = s ∧ DecOk pcall0 codec st k ∧
      (dr k).get! = v) ∧
  (∀ k, Dafny.IMap.Mem dr k ∧ k.1 = h ∧ k.2.1 = s ∧ DecOk pcall0 codec st k →
      v ≤ (dr k).get!)

noncomputable def dAns {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4) (h : NodeID)
    (s : Nat) : Nat :=
  if DAnsAny pcall0 codec st h s then
    if hv : ∃ v :
        Nat, DAnsIs pcall0 codec st h s v then Classical.choose hv else 0
  else
    0

def c1 {P1 P2 P4 : Type} (st : State P1 P2 P4) (h : NodeID) (s : Nat) : Nat :=
  let l := gLeader st
  let fr := st.extra.first.second.first.fetchreach
  let nxt := nextFH st h + 2 * st.delay + 3
  if Dafny.IMap.Mem fr (h, l, s) then
    min2 (max2 ((fr (h, l, s)).get! + 1) st.time + st.delay + 1) nxt
  else nxt

noncomputable def catD {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4) (h : NodeID)
    (s : Nat) : Nat :=
  let c1 := ReplicatedLogServiceRestriction.c1 st h s
  if DAnsAny pcall0 codec st h s then
    min2 (max2 (dAns pcall0 codec st h s + 1) st.time) c1
  else c1

noncomputable def cat {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (h : NodeID) : Nat :=
  let xh := st.nodes[h]!.get!.first.second.first.ledger
  if xh.exec < rLo st then catS st h
  else if xh.exec ∈ xh.log then cop st h
  else catD pcall0 codec st h xh.exec + cm st

def rem {P1 P2 P4 : Type} (st : State P1 P2 P4) (h : NodeID) : Nat :=
  let xh := st.nodes[h]!.get!.first.second.first.ledger
  if xh.exec ≥ rb st then 0
  else if xh.exec ≥ rLo st then rb st - 1 - xh.exec
  else rb st - rLo st

noncomputable def vh {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (h : NodeID) : Nat :=
  let xh := st.nodes[h]!.get!.first.second.first.ledger
  if h ∈ AbstractLogManager.votes st.nodes[gLeader st]!.get!.first.second.first (rb st) then 0
  else if xh.exec ≥ rb st then vCop st h
  else cat pcall0 codec st h + gMul (rem st h) (cf2 st) + vm st

noncomputable def trvb {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4) : Nat :=
  gMax (((Finset.range st.nodes.length).filter
    (fun h => st.nodes[h]!.isSome = true)).image
    (fun h => vh pcall0 codec st h))

noncomputable def trv {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (src : NodeID) : Nat :=
  let xl := st.nodes[gLeader st]!.get!.first.second.first.ledger
  if xl.exec < rb st then ta st src + tbmax st + 1 else trvb pcall0 codec st

noncomputable def roundD {M P1 P2 P4 : Type}
    (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (src : NodeID) : Nat :=
  if cands st (rb st) ≠
    ∅ then tsh st src (rb st) else trv pcall0 codec st src + tshmax st + 1

noncomputable def lMerge {M P1 P2 P4 : Type}
    (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4) :
      Option SummaryCodec.Merged :=
  stateMerge (pcall0.second (epochCodec codec))
    st.extra.second.priv (maxEpoch st)
    st.nodes[gLeader st]!.get!.first.second.second.ecert

noncomputable def mhOf {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4) : Nat :=
  let om := lMerge pcall0 codec st
  if maxEpoch st > 0 ∧ om.isSome = true then om.get!.hi else 0

noncomputable def vAsks {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (h : NodeID) : Finset Nat :=
  let ck := st.extra.first.second.first.ckreach
  let l := gLeader st
  ((Finset.range (st.nodes[h]!.get!.first.second.first.ledger.low + 1)).filter
      (fun c => 0 < c ∧ Dafny.IMap.Mem ck (l, h, c))).image
    (fun c => max2 ((ck (l, h, c)).get! + 1) st.time)

noncomputable def askG {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (h : NodeID) : Nat :=
  let nxt := dueBound st (gLeader st) + st.delay + 2
  let fa := fAsks st h ∪ vAsks st h
  if fa ≠ ∅ then min2 (gMin fa) nxt else nxt

noncomputable def tsg {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (h : NodeID) : Nat :=
  max2 (askG st h) (rLh st h + cm st) + st.delay + 1

noncomputable def tsGs {P1 P2 P4 : Type} (st : State P1 P2 P4) (th : Nat) :
    Finset Nat :=
  (cands st th).image (fun h => tsg st h)

noncomputable def tshg {P1 P2 P4 : Type} (st : State P1 P2 P4) (th : Nat) :
    Nat :=
  let c := gMin (tsGs st th)
  if AnsAny st th then min2 (max2 (ans st th + 1) st.time) c else c

def NAnsAny {P1 P2 P4 : Type} (st : State P1 P2 P4) (th : Nat) : Prop :=
  ∃ d x : Nat, d < st.nodes.length ∧ st.nodes[d]!.isSome = true ∧ x ≥ th ∧
    Dafny.IMap.Mem st.extra.first.second.first.stablereach (d, x)

def NAnsIs {P1 P2 P4 : Type} (st : State P1 P2 P4) (th v : Nat) : Prop :=
  let sr := st.extra.first.second.first.stablereach
  (∃ d x : Nat, d < st.nodes.length ∧ st.nodes[d]!.isSome = true ∧ x ≥ th ∧
    Dafny.IMap.Mem sr (d, x) ∧ (sr (d, x)).get! = v) ∧
  (∀ d x : Nat, d < st.nodes.length ∧ st.nodes[d]!.isSome = true ∧ x ≥ th ∧
    Dafny.IMap.Mem sr (d, x) → v ≤ (sr (d, x)).get!)

noncomputable def nAns {P1 P2 P4 : Type} (st : State P1 P2 P4) (th : Nat) :
    Nat :=
  if NAnsAny st th then
    if h : ∃ v : Nat, NAnsIs st th v then Classical.choose h else 0
  else
    0

noncomputable def dN {P1 P2 P4 : Type} (st : State P1 P2 P4) (th : Nat) : Nat :=
  let nxt := dueBound st (gLeader st) + st.delay + 2
  if NAnsAny st th then min2 (max2 (nAns st th + 1) st.time) nxt else nxt

def win {P1 P2 P4 : Type} (st : State P1 P2 P4) : Nat :=
  rLo st + st.extra.first.second.second.params.window

def Lag {P1 P2 P4 : Type} (st : State P1 P2 P4) : Prop :=
  maxLow st > rLo st

def freeFrom (taken : Finset Nat) (n : Nat) : Nat → Nat
  | 0 => n
  | fuel + 1 => if n ∉ taken then n else freeFrom taken (n + 1) fuel

noncomputable def taken {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4) : Finset Nat :=
  let ml := st.nodes[gLeader st]!.get!.first.second
  let om := lMerge pcall0 codec st
  ml.proposed ∪ ml.ledger.log.keys ∪
    (if maxEpoch st > 0 ∧ om.isSome = true then om.get!.m.keys else ∅)

noncomputable def fsOf {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4) : Nat :=
  let ml := st.nodes[gLeader st]!.get!.first.second
  let om := lMerge pcall0 codec st
  let base :=
    if maxEpoch st > 0 ∧ om.isSome = true ∧ om.get!.low > ml.ledger.exec then om.get!.low
    else ml.ledger.exec
  let t := taken pcall0 codec st
  freeFrom t base (t.card + 1)

def caOf {P1 P2 P4 : Type} (st : State P1 P2 P4) (src at_ : NodeID) : Nat :=
  let ml := st.nodes[gLeader st]!.get!.first.second
  countAhead ml.arrivals
    (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src)
    ml.inflight

noncomputable def r1 {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (src at_ : NodeID) : Nat :=
  sat ((max2 (mhOf pcall0 codec st) (fsOf pcall0 codec st) : Int) +
      caOf st src at_ + 1 - win st)

noncomputable def d1 {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (src at_ : NodeID) : Nat :=
  let ca := caOf st src at_
  let r1 := ReplicatedLogServiceRestriction.r1 pcall0 codec st src at_
  if fsOf pcall0 codec st ≥ win st then
    roundD pcall0 codec st src + gMul (sat ((r1 : Int) - 1)) (uu st) +
      gMul (ca + 1) (gp st) + gk st + 1
  else gn st src + gMul ca (gp st) + gk st + gMul r1 (uu st)

noncomputable def thC {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4) : Nat :=
  (lMerge pcall0 codec st).get!.low

def GSC {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4) (src : NodeID) :
    Prop :=
  ¬ GS5 st src ∧ maxEpoch st > 0 ∧ (lMerge pcall0 codec st).isSome = true ∧
    rLo st < (lMerge pcall0 codec st).get!.low

noncomputable def dC {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4) : Nat :=
  let th := thC pcall0 codec st
  if cands st th ≠ ∅ then tshg st th else dN st th + tsgmax st + 1

noncomputable def gdTotal {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (src at_ : NodeID) : Nat :=
  let post := bPost st
  if GS5 st src then gDl5 pcall0 codec st + gk st + bLate st
  else if GSC pcall0 codec st src then dC pcall0 codec st + 1 + post
  else if GS1 st src at_ then d1 pcall0 codec st src at_
  else gDl0 st src at_

def AllDone {P1 P2 P4 : Type} (st : State P1 P2 P4) (num : SeqNum) : Prop :=
  ∀ h : NodeID, h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
    num ∈ st.nodes[h]!.get!.first.first.done

def CGVote {P1 P2 P4 : Type} (st : State P1 P2 P4) : Prop :=
  ∀ h : NodeID, h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
    st.nodes[h]!.get!.first.second.second.suspected ≤ maxEpoch st ∧
    maxEpoch st ∉ st.nodes[h]!.get!.second.voted

def CGStable {P1 P2 P4 : Type} (st : State P1 P2 P4) : Prop :=
  ∀ n : SeqNum, n ≥ maxLow st → (n, maxEpoch st) ∉ st.extra.first.first.unstable

def CGWin {P1 P2 P4 : Type} (st : State P1 P2 P4) : Prop :=
  let dl := st.extra.first.first.deadlines
  ∀ n : SeqNum,
    Dafny.IMap.Mem st.extra.first.first.sent (n, maxEpoch st) ∧ ¬ AllDone st n ∧
      n ≥ maxLow st →
    Dafny.IMap.Mem dl (n, maxEpoch st) ∧
      st.time ≤ (dl (n, maxEpoch st)).get! + 1 ∧
    (dl (n, maxEpoch st)).get! ≤ st.time + 5 * st.delay + 6

def CGS5 {M P1 P2 P4 : Type}
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) : Prop :=
  (∃ c, GLearnOk pcall0 codec st c) ∧
  (∀ n : SeqNum, ¬ Dafny.IMap.Mem st.extra.first.first.sent (n, maxEpoch st))

def CGSent {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (st : State P1 P2 P4) (src : NodeID) : Prop :=
  let e := maxEpoch st
  let ml := st.nodes[gLeader st]!.get!.first.second
  let sent := st.extra.first.first.sent
  ∀ n : SeqNum, n ≥ ml.ledger.low →
    (Dafny.IMap.Mem sent (n, e) ↔ n ∈ ml.proposed)

noncomputable def CGWinFacts {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (src at_ : NodeID) : Prop :=
  let e := maxEpoch st
  let ml := st.nodes[gLeader st]!.get!.first.second
  let om := lMerge pcall0 codec st
  let merged := e > 0 ∧ om.isSome = true
  (merged → om.get!.low ≤ ml.ledger.low ∧ ∀ n, n ∈ om.get!.m → n < om.get!.hi) ∧
  (∀ n : SeqNum, Dafny.IMap.Mem st.extra.first.first.sent (n, e) → n < win st) ∧
  (∀ n, n ∈ ml.proposed → n ≥ ml.ledger.low) ∧
  (∀ k, k ∈ ml.inflight → ml.inflight.get! k ≥ ml.ledger.low) ∧
  (∀ n, n ∈ ml.proposed → n < fsOf pcall0 codec st ∨ (merged ∧ n ∈ om.get!.m)) ∧
  (∀ n, n ∈ ml.ledger.log → n ∈ ml.proposed ∨ (merged ∧ n ∈ om.get!.m)) ∧
  mhOf pcall0 codec st ≤ rLo st + st.extra.first.second.second.params.window

noncomputable def CGFactsC {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (src at_ : NodeID) : Prop :=
  let e := maxEpoch st
  let ml := st.nodes[gLeader st]!.get!.first.second
  let om := (lMerge pcall0 codec st).get!
  let w := st.extra.first.second.second.params.window
  (∀ n, n ∈ om.m → n < om.hi) ∧
  (∀ n : SeqNum, Dafny.IMap.Mem st.extra.first.first.sent (n, e) →
      n ∈ om.m ∧ n < om.low + w) ∧
  (∀ n, n ∈ ml.proposed → n ≥ ml.ledger.low ∧ n ∈ om.m) ∧
  ml.inflight = Dafny.Map.empty ∧
  (∀ n, n ∈ ml.ledger.log → n ≥ om.low → n ∈ om.m) ∧
  om.hi ≤ om.low + w ∧
  om.low ≤ ml.second.wm

def CGFlight {M P1 P2 P4 : Type}
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (src at_ : NodeID) : Prop :=
  let e := maxEpoch st
  let ml := st.nodes[gLeader st]!.get!.first.second
  let xl := st.nodes[gLeader st]!.get!.first.second.first.ledger
  let sent := st.extra.first.first.sent
  let om := stateMerge (pcall0.second (epochCodec codec))
    st.extra.second.priv e ml.ecert
  let key0 :=
    (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src)
  (∀ k, k ∈ ml.inflight → k ∈ ml.held ∧
    Dafny.IMap.Mem sent (ml.inflight.get! k, e) ∧
    (∃ x, (sent (ml.inflight.get! k, e)).get! = some x ∧
      (ml.held.get! k).1 ∈ ClientValueCodec.batchValues x) ∧
    (e > 0 ∧ om.isSome = true → ml.inflight.get! k ∉ om.get!.m)) ∧
  (∀ k, k ∈ ml.inflight → xl.exec ≤ ml.inflight.get! k ∧
      ExecutionLedger.expected xl k.1 ≥ k.2) ∧
  (key0 ∈ ml.inflight →
    ExecutionLedger.expected xl src ≥ ExecutionLedger.expected
      st.nodes[at_]!.get!.first.second.first.ledger src ∧
    xl.exec ≤ ml.inflight.get! key0 ∧
    (∀ m : SeqNum, m ≤ ml.inflight.get! key0 →
      RecordedSomewhere st m ∨ m ∈ ml.proposed) ∧
    (∃ m : SeqNum, m ≤ ml.inflight.get! key0 ∧ ¬ RecordedSomewhere st m))

def CGLife {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (src at_ : NodeID) : Prop :=
  let d := gdTotal wf pcall0 codec st src at_
  ∀ (h : NodeID) (k : CoreAPI.Key),
    h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
      st.nodes[h]!.get!.first.second.second.epoch = maxEpoch st ∧
        k ∈ st.nodes[h]!.get!.first.second.second.since →
    st.nodes[h]!.get!.first.second.second.since.get! k + bStar st + st.delay + 1 ≥ d

def CGStages {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (src at_ : NodeID) : Prop :=
  if GS5 st src then CGS5 pcall0 codec st
  else if GSC pcall0 codec st src then
    CGSent wf st src ∧ CGFlight pcall0 codec st src at_ ∧
        CGFactsC wf pcall0 codec st src at_
  else
    CGSent wf st src ∧ CGFlight pcall0 codec st src at_ ∧
        CGWinFacts wf pcall0 codec st src at_

def CGVotes {P1 P2 P4 : Type} (st : State P1 P2 P4) : Prop :=
  CastsAgreeR st →
    ∀ c : Nat, c > rLo st →
      ∃ h : NodeID, h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
        h ∉ AbstractLogManager.votes st.nodes[gLeader st]!.get!.first.second.first c

def CurrentGoodAt {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (src at_ : NodeID) : Prop :=
  GBase st src at_ ∧
  st.stable = true ∧ ClocksFresh st ∧
  CGVote st ∧ CGStable st ∧ CGWin st ∧
  CGStages wf pcall0 codec st src at_ ∧
  CGLife wf pcall0 codec st src at_ ∧
  CGVotes st

def GoodPre {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (src at_ : NodeID) : Prop :=
  GBase st src at_ ∧
  st.stable = true ∧ ClocksFresh st ∧
  CGVote st ∧ CGStable st ∧ CGWin st ∧
  CGStages wf pcall0 codec st src at_ ∧
  CGVotes st

def NodeFlagsActive (node : AbstractLog.Node) : Prop :=
  ∀ f : SeqNum × Nat × ViewValue,
    f ∈ node.flags ∧ f.1 ∉ node.retired → f.1 ∈ node.active

def AllFlagsActive {P : Type} (lst : AbstractLog.State P) : Prop :=
  ∀ h : NodeID, h < lst.nodes.length ∧ lst.nodes[h]!.isSome = true →
    NodeFlagsActive lst.nodes[h]!.get!

def IsSelfFetch {M : Type} (codec : Codec.Bytes (Message M))
    (msg : Runtime.Message) (y : NodeID) : Prop :=
  ∃ b : SeqNum, codec.dec msg = some (.view (.client (.first (.fetch y b))))

end ReplicatedLogServiceRestriction
