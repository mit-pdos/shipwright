import Lib4.ReplicatedLogService.LiveDefs

open Runtime (NodeID Time)
open ProtocolDefinitions (SeqNum ViewProof Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical
open CoreStep

namespace ReplicatedLogServiceRestriction

noncomputable def DeliversStable {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2)
    (crypto : Cryptosystem Nonce) (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (k : NodeID × SeqNum) : Prop :=
  match mtr.base with
  | .local_ dest _ _ =>
    let evt := EnumeratedNetwork.transitionEvent crypto mtr.base
    let s := match evt with
      | .message msg _ => pcall.stablemsg msg
      | _ => none
    dest = k.1 ∧ s.isSome = true ∧ s.get!.1 ≥ k.2 ∧
      AbstractCore.StableDelivered pcall mst.extra.priv mst.nodes[k.1]!.get!
        s.get!
  | .global _ => False

def RoundFactsSH {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (src at_ : NodeID) : Prop :=
  InvarHelper wf pcall0 codec st ∧
  GBase st src at_ ∧
  ClocksFresh st

def RoundFacts {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (src at_ : NodeID) : Prop :=
  RoundFactsSH wf pcall0 codec st src at_ ∧
  CGWin st

def SomeUncounted {P1 P2 P4 : Type} (st : State P1 P2 P4) : Prop :=
  ∃ h : NodeID, h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
    h ∉ AbstractLogManager.votes st.nodes[gLeader st]!.get!.first.second.first
      (rb st)

def AsksKept {P1 P2 P4 : Type} (st st' : State P1 P2 P4) (h : NodeID) : Prop :=
  let l := gLeader st
  let lo := st.nodes[h]!.get!.first.second.first.ledger.low
  (∀ c : Nat, 0 < c ∧ c ≤ lo ∧ Dafny.IMap.Mem st.extra.first.second.first.ckreach
    (l, h, c) → Dafny.IMap.Mem st'.extra.first.second.first.ckreach (l, h, c) ∧
    (st'.extra.first.second.first.ckreach (l, h, c)).get! ≤
      (st.extra.first.second.first.ckreach (l, h, c)).get!) ∧
  (∀ s : Nat, s < lo ∧ Dafny.IMap.Mem st.extra.first.second.first.fetchreach
    (l, h, s) → Dafny.IMap.Mem st'.extra.first.second.first.fetchreach (l, h, s) ∧
    (st'.extra.first.second.first.fetchreach (l, h, s)).get! ≤
      (st.extra.first.second.first.fetchreach (l, h, s)).get!)

def RFrame {P1 P2 P4 : Type} (st st' : State P1 P2 P4) : Prop :=
  LOk st ∧ LOk st' ∧ gLeader st' = gLeader st ∧ rLo st' = rLo st ∧
  st'.time = st.time ∧ st'.delay = st.delay ∧ st'.extra.first.second.second.params =
    st.extra.first.second.second.params

def CkOk {P1 P2 P4 : Type} (st st' : State P1 P2 P4)
    (k : NodeID × NodeID × SeqNum) : Prop :=
  let m := st.extra.first.second.first.ckreach
  let m' := st'.extra.first.second.first.ckreach
  (Dafny.IMap.Mem m k → Dafny.IMap.Mem m' k ∧ (m' k).get! ≤ (m k).get!) ∧
  (Dafny.IMap.Mem m' k ∧ ¬ Dafny.IMap.Mem m k →
      (m' k).get! ≤ st.time + st.delay)

def VhHFacts {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st st' : State P1 P2 P4) (src at_ h : NodeID) : Prop :=
  RFrame st st' ∧ st'.nodes.length = st.nodes.length ∧ h < st.nodes.length ∧
    st.nodes[h]!.isSome = true ∧ st'.nodes[h]!.isSome = true ∧
  h ≠ gLeader st ∧ period st > 0 ∧
  st'.nodes[gLeader st]!.get!.first.second =
    st.nodes[gLeader st]!.get!.first.second ∧
  dueBound st' (gLeader st) = dueBound st (gLeader st) ∧
  RoundFactsSH wf pcall0 codec st src at_ ∧ RoundFactsSH wf pcall0 codec st' src at_ ∧
  GoodInvar st ∧ GoodInvar st' ∧ TimeInvar st ∧ TimeInvar st' ∧
    ClocksFresh st' ∧
  st.stable = true ∧
  st.time ≤ dueBound st (gLeader st) + 1 ∧ st.time ≤ dueBound st h + 1 ∧
  (∀ k, DecOk pcall0 codec st k → DecOk pcall0 codec st' k) ∧
  st.nodes[h]!.get!.first.second.first.ledger.low ≤
    st.nodes[h]!.get!.first.second.first.ledger.exec ∧
  st'.nodes[h]!.get!.first.second.first.ledger.low ≤
    st'.nodes[h]!.get!.first.second.first.ledger.exec ∧
  st'.nodes[h]!.get!.first.second.first.ledger.exec ≥
    st.nodes[h]!.get!.first.second.first.ledger.exec ∧
  st'.nodes[h]!.get!.first.second.first.ledger.low ≥
    st.nodes[h]!.get!.first.second.first.ledger.low ∧
  rLo st % period st = 0 ∧ rb st % period st = 0 ∧
  st.nodes[h]!.get!.first.second.first.ledger.low % period st = 0 ∧
    st'.nodes[h]!.get!.first.second.first.ledger.low % period st = 0

noncomputable def GoodStepCtx {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (src : NodeID)
    (cnt : Counter) (at_ : NodeID) : Prop :=
  P2Ctx wf pcall0 cparams crypto codec st tr qy src cnt at_ ∧
  CurrentGoodAt wf pcall0 codec st src at_ ∧
  (match tr.base with
   | .local_ dest _ _ => dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true
   | .global _ => False) ∧
  ¬ Runs wf (nextState wf pcall0 cparams crypto codec st tr qy) src at_ ∧
  ¬ FetchReady wf (nextState wf pcall0 cparams crypto codec st tr qy) src at_

noncomputable def VhHCtx {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src : NodeID) (cnt : Counter) (at_ : NodeID) : Prop :=
  GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_ ∧
  match tr.base with
  | .local_ dest _ _ =>
    VhHFacts wf pcall0 codec st
        (nextState wf pcall0 cparams crypto codec st tr qy) src at_ dest ∧
    st.nodes[dest]!.get!.first.second.first.ledger.low < rb st ∧
    (nextState wf pcall0 cparams crypto codec st tr
        qy).nodes[dest]!.get!.first.second.first.ledger.low < rb st
  | .global _ => False

def VhLFacts {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st st' : State P1 P2 P4) (src at_ : NodeID) : Prop :=
  RFrame st st' ∧ st'.nodes.length = st.nodes.length ∧
  (∀ i : Nat, i < st.nodes.length → st'.nodes[i]!.isSome =
      st.nodes[i]!.isSome) ∧
  0 < period st ∧ period st < st.extra.first.second.second.params.window ∧
  RoundFactsSH wf pcall0 codec st src at_ ∧ RoundFactsSH wf pcall0 codec st' src at_ ∧
  GoodInvar st ∧ GoodInvar st' ∧ TimeInvar st ∧ TimeInvar st' ∧ ClocksFresh st ∧
    ClocksFresh st' ∧
  st.stable = true ∧
  (∀ h : NodeID, h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
    st.time ≤ dueBound st h + 1) ∧
  (∀ k, DecOk pcall0 codec st k → DecOk pcall0 codec st' k) ∧
  st.nodes[gLeader st]!.get!.first.second.first.ledger.exec ≥ rb st ∧
  st'.nodes[gLeader st]!.get!.first.second.first.ledger.exec ≥ rb st ∧
  rLo st % period st = 0 ∧ rb st % period st = 0 ∧
  (∀ h : NodeID, h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
    h ≠ gLeader st →
    st'.nodes[h]!.get!.first.second = st.nodes[h]!.get!.first.second ∧
      dueBound st' h = dueBound st h)

noncomputable def VhLCtx {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src : NodeID) (cnt : Counter) (at_ : NodeID) : Prop :=
  GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_ ∧
  (match tr.base with
   | .local_ dest _ _ => dest = gLeader st
   | .global _ => False) ∧
  VhLFacts wf pcall0 codec st
      (nextState wf pcall0 cparams crypto codec st tr qy) src at_

theorem coreStepOk_gs {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src : NodeID) (cnt : Counter) (at_ : NodeID)
    (h : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) :
    CoreStepOk wf pcall0 crypto codec st tr qy :=
  coreStepOk_p2 wf pcall0 cparams crypto codec st tr qy src cnt at_ h.1

theorem coreStepOk_vh {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src : NodeID) (cnt : Counter) (at_ : NodeID)
    (h : VhHCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) :
    CoreStepOk wf pcall0 crypto codec st tr qy :=
  coreStepOk_gs wf pcall0 cparams crypto codec st tr qy src cnt at_ h.1

theorem coreStepOk_vl {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src : NodeID) (cnt : Counter) (at_ : NodeID)
    (h : VhLCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) :
    CoreStepOk wf pcall0 crypto codec st tr qy :=
  coreStepOk_gs wf pcall0 cparams crypto codec st tr qy src cnt at_ h.1

def RVAOk {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4) : Prop :=
  let xl := st.nodes[gLeader st]!.get!.first.second.first.ledger
  let e := maxEpoch st
  ∀ s : Nat, xl.exec ≤ s ∧ s < rb st ∧ s ∉ xl.log ∧
    ¬ Dafny.IMap.Mem st.extra.first.first.sent (s, e) →
    e > 0 ∧ (lMerge pcall0 codec st).isSome = true ∧
      s ∈ (lMerge pcall0 codec st).get!.m

noncomputable def tAg {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (src : NodeID) : Nat :=
  let xl := st.nodes[gLeader st]!.get!.first.second.first.ledger
  if aFree st > 0 ∨
    xl.exec ∈ xl.log then gn st src + aFree st * gp st + k5 st else 0

def GoodTickRel {P1 P2 P4 : Type} (st st' : State P1 P2 P4) : Prop :=
  st'.nodes = st.nodes ∧ st'.extra.first = st.extra.first ∧
    st'.extra.second = st.extra.second ∧
  st'.stable = st.stable ∧ st'.delay = st.delay ∧ st'.time = st.time + 1 ∧
  (∀ k, Dafny.IMap.Mem st.extra.first.first.deadlines k → st.time ≤
      (st.extra.first.first.deadlines k).get!) ∧
  (∀ k, Dafny.IMap.Mem st.extra.first.second.second.learn k → st.time ≤
      (st.extra.first.second.second.learn k).get!) ∧
  (∀ k, Dafny.IMap.Mem st.extra.first.second.first.ckreach k → st.time ≤
      (st.extra.first.second.first.ckreach k).get!) ∧
  (∀ k, Dafny.IMap.Mem st.extra.first.second.first.fetchreach k → st.time ≤
      (st.extra.first.second.first.fetchreach k).get!) ∧
  (∀ k, Dafny.IMap.Mem st.extra.first.second.first.decreach k → st.time ≤
      (st.extra.first.second.first.decreach k).get!) ∧
  (∀ k, Dafny.IMap.Mem st.extra.first.second.first.stablereach k →
    st.time ≤ (st.extra.first.second.first.stablereach k).get!) ∧
  (∀ id : NodeID, id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
    id ∈ st.extra.first.second.second.clocks ∧
      st.time ≤ st.extra.first.second.second.clocks.get! id + st.delay)

def GoodFrameRel {P1 P2 P4 : Type} (st st' : State P1 P2 P4) : Prop :=
  st'.nodes = st.nodes ∧ st'.extra.first = st.extra.first ∧
    st'.extra.second = st.extra.second ∧
  st'.stable = st.stable ∧ st'.delay = st.delay ∧ st'.time = st.time

def aheadSet : List CoreAPI.Key → CoreAPI.Key →
  Finset CoreAPI.Key
  | [], _ => ∅
  | x :: rest, key => if x = key then ∅ else {x} ∪ aheadSet rest key

def NoDupK (arr : List CoreAPI.Key) : Prop :=
  ∀ i j : Nat, i < j ∧ j < arr.length → arr[i]! ≠ arr[j]!

def PoolKept (node n' : AbstractCoreReq.Node) (key : CoreAPI.Key) :
    Prop :=
  (key ∈ node.arrivals → key ∈ n'.arrivals) ∧
  aheadSet n'.arrivals key ⊆ aheadSet node.arrivals key ∧
  (∀ x, x ∈ n'.arrivals → x ∈ node.arrivals) ∧
  (∀ x, x ∈ aheadSet n'.arrivals key ∧ x ∈ node.inflight → x ∈ n'.inflight) ∧
  (∀ k, k ∈ n'.inflight → k ∈ node.inflight ∧ n'.inflight.get! k =
      node.inflight.get! k) ∧
  (key ∈ node.inflight ∧ key ∈ n'.held → key ∈ n'.inflight) ∧
  (∀ k, k ∈ n'.held → k ∈ node.held ∧ n'.held.get! k = node.held.get! k) ∧
  (∀ k, k ∈ node.held ∧ k ∉ n'.held → k ∉ n'.arrivals)

def Key0Clause {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (src at_ l : NodeID) : Prop :=
  let ml := st.nodes[l]!.get!.first.second
  let xl := st.nodes[l]!.get!.first.second.first.ledger
  let key0 :=
    (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src)
  key0 ∈ ml.inflight →
    ExecutionLedger.expected xl src ≥ ExecutionLedger.expected
      st.nodes[at_]!.get!.first.second.first.ledger src ∧
    xl.exec ≤ ml.inflight.get! key0 ∧
    (∀ m : SeqNum, m ≤ ml.inflight.get! key0 →
      RecordedSomewhere st m ∨ m ∈ ml.proposed) ∧
    (∃ m : SeqNum, m ≤ ml.inflight.get! key0 ∧ ¬ RecordedSomewhere st m)

noncomputable def DeliversKey0At {M P1 P2 P4 Nonce : Type}
    (_wf : Runtime.Message → Bool) (_pcall0 : PrePrivateCall M P1 P2 P4)
    (_cparams : List (Option Parameters3)) (_crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (_st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (_qy : Option Query)
    (_key0 : CoreAPI.Key) (y : NodeID) : Prop :=
  match tr.base with
  | .local_ dest _ (.message _ _ msg _) => dest = y ∧ IsSelfFetch codec msg y
  | _ => False

def CAPoolOk (mn node2 ml : AbstractCoreReq.Node)
    (key0 : CoreAPI.Key) : Prop :=
  NoDupK mn.arrivals ∧ NoDupK ml.arrivals ∧
  aheadSet ml.arrivals key0 ⊆ aheadSet node2.arrivals key0 ∧
  aheadSet node2.arrivals key0 ⊆ aheadSet mn.arrivals key0 ∧
  (∀ x, x ∈ aheadSet ml.arrivals key0 ∧ x ∈ mn.inflight → x ∈ ml.inflight) ∧
  (∀ k, k ∈ mn.held ∧ k ∉ node2.held → k ∉ node2.arrivals) ∧
  (∀ x, x ∈ mn.arrivals → x ∈ mn.held)

def InvH {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) : Prop :=
  InvarHelper wf pcall0 codec st

noncomputable def d1Arith (blk : Prop) (rd gn ca r P U K : Nat) : Nat :=
  if blk then rd + gMul (sat ((r : Int) - 1)) U + gMul (ca + 1) P + K + 1
  else gn + gMul ca P + K + gMul r U

noncomputable def AdoptCtx {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (src : NodeID)
    (cnt : Counter) (at_ : NodeID) : Prop :=
  P2Ctx wf pcall0 cparams crypto codec st tr qy src cnt at_ ∧
  match tr.base, qy with
  | .local_ dest _ l, some q =>
    dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true ∧
    ¬ (match l with | .timeout _ => True | _ => False) ∧
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    let a := stepAdopting codec evt q
    a.isSome = true ∧
    a.get!.1 ≥ maxEpoch st ∧
    GoodStatic st a.get!.1 ∧
    dest = ProtocolDefinitions.leader st.extra.first.second.second.params.leader0
        st.nodes.length a.get!.1 ∧
    (∀ n : SeqNum, ¬ Dafny.IMap.Mem st.extra.first.first.sent (n, a.get!.1)) ∧
    (∀ (h : NodeID) (v : Nat),
      h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
        v ∈ st.nodes[h]!.get!.second.voted →
      v < a.get!.1) ∧
    ¬ ReplicatedLogServiceImplementation.stop q.second (stepTop codec evt q)
      (voting codec evt q) a.get!.1 = true ∧
    maxEpoch (nextState wf pcall0 cparams crypto codec st tr qy) = a.get!.1
  | _, _ => False

theorem coreStepOk_adopt {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src : NodeID) (cnt : Counter) (at_ : NodeID)
    (h : AdoptCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) :
    CoreStepOk wf pcall0 crypto codec st tr qy :=
  coreStepOk_p2 wf pcall0 cparams crypto codec st tr qy src cnt at_ h.1

inductive Stage
  | lagging
  | catchingUp
  | ordering
  | staleClocks
  | unstable
  deriving DecidableEq

def Stage.rank : Stage → Nat
  | .lagging => 0
  | .catchingUp => 1
  | .ordering => 2
  | .staleClocks => 3
  | .unstable => 4

theorem Stage.rank_inj : ∀ a b : Stage, a.rank = b.rank → a = b := by
  intro a b; cases a <;> cases b <;> simp [Stage.rank]

theorem stage_order :
    Stage.lagging.rank < Stage.catchingUp.rank ∧ Stage.catchingUp.rank < Stage.ordering.rank ∧ Stage.ordering.rank < Stage.staleClocks.rank ∧
    Stage.staleClocks.rank < Stage.unstable.rank := by decide

abbrev UPfx := Stage × Nat

def ukey (x : UPfx) : Nat × Nat := (x.1.rank, x.2)

def ULess : Order.T UPfx := fun x y => Orders.NatThenN 1 Orders.Nat_ (ukey x) (ukey y)

theorem uLess_wf : Order.WellFounded ULess :=
  (Orders.wellFounded_iff _).2
    (InvImage.wf ukey ((Orders.wellFounded_iff _).1 (Orders.natThenN_spec 1 _ Orders.nat_spec)))

theorem uLess_iff (x y : UPfx) : ULess x y ↔
    x.1.rank < y.1.rank ∨ (x.1.rank = y.1.rank ∧ x.2 < y.2) :=
  Iff.rfl

theorem uLess_rank {x y : UPfx} (h : x.1.rank < y.1.rank) : ULess x y :=
  Or.inl h

theorem uLess_pair (s : Stage) (d d' : Nat) (h : d' < d) :
    ULess (s, d') (s, d) :=
  Or.inr ⟨rfl, h⟩

theorem rank_le_of_uLess {x y : UPfx} (h : ULess x y) : x.1.rank ≤ y.1.rank := by
  rcases h with h | ⟨h, -⟩
  · exact Nat.le_of_lt h
  · exact Nat.le_of_eq h

noncomputable def tSlot {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (st : State P1 P2 P4) (src : NodeID) (T : Nat) : Nat :=
  if h : ∃ k, src < (fold wf st.extra.first.first.log (issuers st) k).done.length ∧
      T ≤ ((fold wf st.extra.first.first.log (issuers st) k).done[src]!).length
  then Nat.find h else 0

def SomeAt {P1 P2 P4 : Type} (st : State P1 P2 P4) (src : NodeID) (T : Nat) :
    Prop :=
  ∃ q, q < st.nodes.length ∧ st.nodes[q]!.isSome = true ∧
    T ≤ ExecutionLedger.expected st.nodes[q]!.get!.first.second.first.ledger src

noncomputable def catchMeasure {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (st : State P1 P2 P4) (h src : NodeID) :
    UPfx × ProofBuilder.AbstractTask AbstractLogServiceChild.Task :=
  let xp := st.nodes[h]!.get!.first.second.first.ledger
  let T := ExecutionLedger.expected xp src + 1
  if CanFetch st h then
    ((.lagging, tSlot wf st src T - xp.exec), .extraF (.slotF h xp.exec))
  else
    ((.lagging, 0), .tickF)

noncomputable def measureCatch {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (st : State P1 P2 P4) (h src : NodeID) :
    UPfx × ProofBuilder.AbstractTask AbstractLogServiceChild.Task :=
  if ¬ st.stable = true then
    ((.unstable, 0), .stabilizeF)
  else
    catchMeasure wf st h src

noncomputable def measureDeliver {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (st : State P1 P2 P4) (src at_ : NodeID) :
    UPfx × ProofBuilder.AbstractTask AbstractLogServiceChild.Task :=
  if ¬ st.stable = true then
    ((.unstable, 0), .stabilizeF)
  else if ¬ ClocksFresh st then
    ((.staleClocks, 0), .tickF)
  else if Runs wf st src at_ ∨ FetchReady wf st src at_ then
    ((.catchingUp,
      nStar wf st src at_ + 1 - st.nodes[at_]!.get!.first.second.first.ledger.exec),
      .extraF (.slotF at_ st.nodes[at_]!.get!.first.second.first.ledger.exec))
  else
    ((.ordering, 0), .tickF)

theorem mAt_catch_stage {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (S : State P1 P2 P4) (h src : NodeID) (hs : S.stable = true) :
    (measureCatch wf S h src).1.1 = .lagging := by
  simp only [measureCatch, hs, not_true_eq_false, ↓reduceIte, catchMeasure]
  split_ifs <;> rfl

theorem mAt_catch_ne {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (S : State P1 P2 P4) (h src : NodeID) :
    (measureCatch wf S h src).1.1 ≠ .ordering := by
  simp only [measureCatch, catchMeasure]
  split_ifs <;> simp

theorem mAt_deliver_rank {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (S : State P1 P2 P4) (src h : NodeID) :
    0 < (measureDeliver wf S src h).1.1.rank := by
  simp only [measureDeliver]
  split_ifs <;> simp [Stage.rank]

theorem mAt_fresh_rank {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (S : State P1 P2 P4) (src h : NodeID)
    (hs : S.stable = true) (hc : ClocksFresh S) :
    (measureDeliver wf S src h).1.1.rank < Stage.staleClocks.rank := by
  simp only [measureDeliver, hs, hc, not_true_eq_false, ↓reduceIte]
  split_ifs <;> simp [Stage.rank]

noncomputable def childContextStep {M P1 P2 P4 Nonce : Type} :
    (sig (PrePrivateCall M P1 P2 P4) P1 P2 P4 (Message M)).ContextStep Nonce :=
  LogServiceJoin.contextStep (M := M) (P1 := P1) (P2 := P2) (P4 := P4) (Nonce := Nonce)

end ReplicatedLogServiceRestriction
