import Lib4.ReplicatedLogService.Spec
import Lib4.Frontend.SpecLemmas
import Framework.HonestNodeProof
import Lib4.Replica.Core
import Lib4.ReplicationService.Interpret

open Runtime (NodeID)
open ProtocolDefinitions (SeqNum ViewValue Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ReplicationServiceRestriction

def AuthenticCV {P1 P3 P5 Machine Result : Type} (st : State P1 P3 P5 Machine Result)
    (cv : ClientValueCodec.ClientValue) : Prop :=
  ∀ h : cv.src < st.nodes.length ∧ st.nodes[cv.src]!.isSome = true,
    cv.cnt < (st.nodes[cv.src]!.get h.2).first.issued.length ∧
    cv.pay = (st.nodes[cv.src]!.get h.2).first.issued[cv.cnt]! ∧
    cv.cnt < (st.nodes[cv.src]!.get h.2).first.submitted

def ReqsAuthentic {P1 P3 P5 Machine Result : Type}
    (st : State P1 P3 P5 Machine Result) : Prop :=
  ∀ cv ∈ st.extra.second.a.first.logReqs, AuthenticCV st cv

def DoneOk {P1 P3 P5 Machine Result : Type}
    (st : State P1 P3 P5 Machine Result) : Prop :=
  st.extra.second.a.first.done.length = st.nodes.length ∧
  ∀ (id : NodeID) (h : id < st.nodes.length ∧ st.nodes[id]!.isSome = true),
    (st.extra.second.a.first.done[id]!).length ≤
      (st.nodes[id]!.get h.2).first.issued.length ∧
    (st.extra.second.a.first.done[id]!).length ≤
      (st.nodes[id]!.get h.2).first.submitted

noncomputable def FeNodeOk {P1 P3 P5 : Type} (A : ReplicationServiceAPI.App)
    (st : State P1 P3 P5 A.Machine A.Result) (id : NodeID) : Prop :=
  ∀ h : id < st.nodes.length ∧ st.nodes[id]!.isSome = true,
    ∀ i : Nat, i < (st.nodes[id]!.get h.2).first.issued.length →
      (A.opcodec.dec (st.nodes[id]!.get h.2).first.issued[i]!).isSome = true

noncomputable def NodeOk {P1 P3 P5 : Type} (A : ReplicationServiceAPI.App)
    (st : State P1 P3 P5 A.Machine A.Result) (i : NodeID) : Prop :=
  ∀ s : StackNode A.Machine A.Result, HonestNode (sSt st).nodes i s →
    st.extra.second.a.first.params.allotment =
      st.extra.second.a.second.params.allotment ∧
    ∀ src, src < st.nodes.length →
      s.frontier src ≤ (st.extra.second.a.first.done[src]!).length

noncomputable def NodesOk {P1 P3 P5 : Type} (A : ReplicationServiceAPI.App)
    (st : State P1 P3 P5 A.Machine A.Result) : Prop :=
  (∀ id : NodeID, FeNodeOk A st id) ∧ ∀ i : NodeID, NodeOk A st i

noncomputable def InvarHelper {P1 P3 P5 : Type} (A : ReplicationServiceAPI.App)
    (st : State P1 P3 P5 A.Machine A.Result) : Prop :=
  ReqsAuthentic st ∧ DoneOk st ∧ NodesOk A st

def ParamsFit {P1 P3 P5 Machine Result : Type}
    (aparams : List (Option (RSMImplementation.ImplParameters Machine)))
    (st : State P1 P3 P5 Machine Result) : Prop :=
  ∀ (i : Nat) node, HonestNode st.nodes i node →
    ∃ p, HonestNode aparams i p ∧
      ((RSMImplementation.stackAt p 0).1.toPublicParameters,
        (RSMImplementation.stackAt p 0).2.toPublicParameters, p.size,
        p.priv.replicas.dir) =
      (st.extra.second.a.first.params, st.extra.second.a.second.params,
        st.nodes.length, rDir st)

noncomputable def RepliedIsLog {P1 P3 P5 : Type} (A : ReplicationServiceAPI.App)
    (st : State P1 P3 P5 A.Machine A.Result) : Prop :=
  ∀ x ∈ st.extra.first.replied,
    ∃ v, (st.extra.second.a.first.done[x.2.1]!)[x.2.2.1]? = some v ∧
      x.2.2.2 = A.rcodec.enc v

noncomputable def NotifiedLe {P1 P3 P5 : Type} (A : ReplicationServiceAPI.App)
    (st : State P1 P3 P5 A.Machine A.Result) : Prop :=
  ∀ (id : NodeID) (h : id < st.nodes.length ∧ st.nodes[id]!.isSome = true),
    (st.nodes[id]!.get h.2).first.notified ≤
      (st.extra.second.a.first.done[id]!).length

def ResultsOk {P1 P3 P5 Machine Result : Type}
    (st : State P1 P3 P5 Machine Result) : Prop :=
  (∀ (h : NodeID) (_ : h < st.nodes.length ∧ st.nodes[h]!.isSome = true)
      (src k : Nat) (r : Runtime.Message),
    (h, src, k, r) ∈ st.extra.first.replied →
    ∃ (i : NodeID) (s : StackNode Machine Result), toF st i = h ∧
      HonestNode (sSt st).nodes i s ∧
      src < st.nodes.length ∧ k < s.frontier src) ∧
  (∀ (i : NodeID) (s : StackNode Machine Result), HonestNode (sSt st).nodes i s →
    ∀ (src c : Nat), src < st.nodes.length →
    c < s.frontier src →
    s.frontier src ≤
      c + st.extra.second.a.first.params.allotment →
    ∃ r, (toF st i, src, c, r) ∈ st.extra.first.replied) ∧
  (∀ (src : NodeID) (hs : src < st.nodes.length ∧ st.nodes[src]!.isSome = true),
    ∃ (i : NodeID) (s : StackNode Machine Result), HonestNode (sSt st).nodes i s ∧
      (st.nodes[src]!.get hs.2).first.notified ≤
        s.frontier src)

def VouchedChecks {LM P1 P3 P5 Machine Result : Type}
    (pcall0 : PrePrivateCall LM P1 P5) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 Machine Result) : Prop :=
  (∀ p v, (p, v) ∈ st.extra.second.a.first.vouched →
    (fepCall pcall0 codec).unseal_ st.extra.first.priv p = some v) ∧
  (∀ cv ∈ st.extra.second.a.first.vouchedReqs, ∃ p,
    (fepCall pcall0 codec).unseal_ st.extra.first.priv p =
      some (ClientValueCodec.encode cv))

def VouchedAuthentic {P1 P3 P5 Machine Result : Type}
    (st : State P1 P3 P5 Machine Result) : Prop :=
  ∀ cv ∈ st.extra.second.a.first.vouchedReqs, AuthenticCV st cv

def HonestSuper {P1 P3 P5 Machine Result : Type}
    (st : State P1 P3 P5 Machine Result) : Prop :=
  Quorum.supermajority (rDir st).size
    (Partition.count ((sSt st).nodes.map Option.isSome)) = true ∧
  repsOf st = (List.range st.nodes.length).filter (fun j => (toM st j).isSome)

def feN {P1 P3 P5 Machine Result : Type} (st : State P1 P3 P5 Machine Result)
    (h : NodeID) : AbstractFrontend.Node :=
  (fSt st).nodes[h]!.get!

def lsN {P1 P3 P5 Machine Result : Type} (st : State P1 P3 P5 Machine Result)
    (h : NodeID) : StackNode Machine Result :=
  (sSt st).nodes[h]!.get!

def FeWin (allot : Nat) (n : AbstractFrontend.Node) : Prop :=
  n.low ≤ n.notified ∧ n.submitted ≤ n.notified + allot ∧
  min n.issued.length (n.notified + allot) ≤ n.submitted

def HonestAt {P1 P3 P5 Machine Result : Type} (st : State P1 P3 P5 Machine Result)
    (i : NodeID) : Prop :=
  i < st.nodes.length ∧ st.nodes[i]!.isSome = true

def FWin {P5 : Type} (fst : AbstractFrontend.State P5) (H : NodeID → Prop) : Prop :=
  ∀ i, H i → FeWin fst.extra.params.allotment (fst.nodes[i]!.get!)

def FColl {P5 : Type} (fst : AbstractFrontend.State P5) (H : NodeID → Prop) : Prop :=
  ∀ i, H i →
    FrontendAPI.winner fst.extra.params.replicas ((fst.nodes[i]!.get!).replies.getD
      (fst.nodes[i]!.get!).notified Dafny.Map.empty) = none ∧
    (∀ c, (fst.nodes[i]!.get!).submitted ≤ c → (fst.nodes[i]!.get!).replies.get? c = none) ∧
    (∀ (c : Nat) (h : NodeID) (r : Runtime.Message),
      ((fst.nodes[i]!.get!).replies.getD c Dafny.Map.empty).get? h = some r →
      H h → (h, i, c, r) ∈ fst.extra.replied)

def FKept {P5 : Type} (fst : AbstractFrontend.State P5) (H : NodeID → Prop) : Prop :=
  ∀ h, H h →
    ∀ (i : NodeID) (k : Nat) (r : Runtime.Message),
      (h, i, k, r) ∈ fst.extra.replied → i < fst.nodes.length →
      ((((fst.nodes[h]!.get!).kept.getD i Dafny.Map.empty).get? k).isSome = true ∨
      ∃ k' r', (h, i, k', r') ∈ fst.extra.replied ∧
        k + fst.extra.params.allotment ≤ k')

def FeOk {P1 P3 P5 Machine Result : Type} (st : State P1 P3 P5 Machine Result) :
    Prop :=
  st.extra.first.params.allotment = st.extra.second.a.first.params.allotment ∧
  FWin (fSt st) (HonestAt st)

def CollectorOk {P1 P3 P5 Machine Result : Type}
    (st : State P1 P3 P5 Machine Result) : Prop :=
  FColl (fSt st) (HonestAt st)

def KeptOk {P1 P3 P5 Machine Result : Type} (st : State P1 P3 P5 Machine Result) :
    Prop :=
  FKept (fSt st) (HonestAt st)

def HeldBounds {P1 P3 P5 Machine Result : Type}
    (st : State P1 P3 P5 Machine Result) : Prop :=
  ∀ (i : NodeID) (s : StackNode Machine Result), HonestNode (sSt st).nodes i s →
    (∀ k ∈ s.held, k.1 < st.nodes.length ∧
      s.frontier k.1 ≤ k.2) ∧
    (∀ src, ReplicatedLogServiceAPI.heldOf s.held src ≤
      st.extra.second.a.first.params.allotment) ∧
    (∀ k ∈ s.held, k.1 < st.nodes.length →
      st.nodes[k.1]!.isSome = true → k.2 < (feN st k.1).submitted)

def LiveOk {P1 P3 P5 Machine Result : Type} (st : State P1 P3 P5 Machine Result) :
    Prop :=
  FeOk st ∧ CollectorOk st ∧ KeptOk st ∧ HeldBounds st

noncomputable def Invar {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (aparams : List (Option (RSMImplementation.ImplParameters A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result) : Prop :=
  InvarHelper A st ∧ ParamsFit aparams st ∧
    st.extra.second.a.second.params.dir.dir.toMembers = crypto.members ∧
    crypto.members.size = st.nodes.length ∧ ZShape crypto st ∧
    RepliedIsLog A st ∧ NotifiedLe A st ∧ ResultsOk st ∧
    VouchedChecks pcall0 codec st ∧ VouchedAuthentic st ∧ HonestSuper st ∧
    LiveOk st

theorem lsIssuers_of_fit {P1 P3 P5 Machine Result : Type}
    {aparams : List (Option (RSMImplementation.ImplParameters Machine))}
    {st : State P1 P3 P5 Machine Result} (h : ParamsFit aparams st)
    {i : Nat} {node : Node Machine Result} (hi : HonestNode st.nodes i node) :
    SizesFit st := by
  obtain ⟨p, -, hp⟩ := h i node hi
  simp only [Prod.mk.injEq] at hp
  obtain ⟨h1, h2, h3, -⟩ := hp
  refine ⟨?_, ?_⟩
  · unfold lsIssuers
    rw [← h1, ← h3]
    rfl
  · rw [← h2, ← h3]
    rfl

theorem nextVouched_sub {P Nonce : Type}
    (st : AbstractReplicatedLogService.State P)
    (tr : AbstractReplicatedLogService.Transition P Nonce)
    (x : ProtocolDefinitions.ViewProof × ProtocolDefinitions.Value)
    (h : x ∈ AbstractReplicatedLogService.nextVouched st tr) :
    x ∈ st.extra.vouched ∨ x ∈ AbstractReplicatedLogService.checkedAt st tr := by
  unfold AbstractReplicatedLogService.nextVouched at h
  split at h
  · next hs => exact hs h
  · exact Or.inl h

theorem checkedReq_authentic {LM P1 P3 P5 Machine Result : Type}
    (pcall0 : PrePrivateCall LM P1 P5) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 Machine Result)
    (hU : AbstractFrontend.UnsealAuthentic (fepCall pcall0 codec) (fSt st))
    (chk : ReplicatedLogServiceAPI.CheckQ)
    (hchk : ∀ p, chk p () = (fepCall pcall0 codec).unseal_ st.extra.first.priv p)
    (p : ProtocolDefinitions.ViewProof) (cv : ClientValueCodec.ClientValue)
    (h : chk p () = some (ClientValueCodec.encode cv)) :
    AuthenticCV st cv := by
  intro hh
  rw [hchk] at h
  obtain ⟨-, -, hU2⟩ := hU p _ h
  simp only [ClientValueCodec.decode_encode] at hU2
  obtain ⟨hlen, hsome, hget⟩ := nodes_honest_fe st
  have h0 : (fSt st).nodes[cv.src]!.isSome = true := by
    rw [hsome _ hh.1]; exact hh.2
  have hn := hU2 _ (honestNode_of_guard ⟨by rw [hlen]; exact hh.1, h0⟩)
  rw [hget _ hh h0] at hn
  exact ⟨hn.1, hn.2.2, hn.2.1⟩

theorem wrap_local {Nonce C S N : Type} (c0 : C)
    (st : ProofBuilder.AbstractState S N)
    (dest : Nat) (c : C) (l : EnumeratedNetwork.LocalTransition Nonce) :
    ∃ c', AbstractProtocol2OptionalBroadcast.wrapTransition c0 st
      (.local_ dest c l) = .local_ dest c' l := by
  unfold AbstractProtocol2OptionalBroadcast.wrapTransition
  dsimp only
  split_ifs
  · exact ⟨c, rfl⟩
  · exact ⟨c0, rfl⟩

theorem lockstep_wrap_local {NN M1 M2 C1 C2 S N : Type}
    (codec : Codec.Bytes (JoinToExample.U2 M1 M2))
    (c0 : JoinToExample.X2 C1 C2) (st : ProofBuilder.AbstractState S N)
    (dest : Nat) (c : JoinToExample.X2 C1 C2)
    (l : EnumeratedNetwork.LocalTransition NN) :
    (∃ c' l', AbstractProtocol2OptionalBroadcast.lockstep1 codec
      (AbstractProtocol2OptionalBroadcast.wrapTransition c0 st
        (.local_ dest c l)) = .local_ dest c' l') ∧
    (∃ c' l', AbstractProtocol2OptionalBroadcast.lockstep2 codec
      (AbstractProtocol2OptionalBroadcast.wrapTransition c0 st
        (.local_ dest c l)) = .local_ dest c' l') := by
  obtain ⟨c1, e1⟩ := wrap_local c0 st dest c l
  rw [e1, lockstep1_local, lockstep2_local]
  exact ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩

theorem child_dest {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (dest : NodeID) (ctx : ReplicationServiceAPI.Context A.Operation)
    (l : EnumeratedNetwork.LocalTransition Nonce) (abs : ExtraTransition P1 P3 P5)
    (qy : Option (Query A.Result)) : ∃ c l',
      (fTr A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy).base =
      .local_ dest c l' := by
  obtain ⟨C, hC⟩ : ∃ C, (rTr A pcall0 cparams crypto codec
      ⟨.local_ dest ctx l, abs⟩ qy).base = .local_ dest C l := by
    simp only [rTr, ProofBuilder.restrictTransition]
    exact ⟨_, rfl⟩
  simp only [fTr, AbstractProtocol2OptionalBroadcast.transition1]
  rw [hC]
  exact (lockstep_wrap_local _ _ _ _ _ _).1

theorem child_dest_member {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (dest : NodeID) (ctx : ReplicationServiceAPI.Context A.Operation)
    (l : EnumeratedNetwork.LocalTransition Nonce) (abs : ExtraTransition P1 P3 P5)
    (qy : Option (Query A.Result)) {i : NodeID} (hv : toM st dest = some i) :
    ∃ c l',
      (lTr A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy).base =
      .local_ i c l' := by
  obtain ⟨c, l', hp⟩ := pTr_member A pcall0 cparams crypto codec st dest ctx l
    abs qy hv
  simp only [lTr, AbstractReplica.lsTr, AbstractReplica.lsBase]
  rw [hp]
  exact ⟨_, _, rfl⟩

theorem child_dest_nonmember {LM P1 P3 P5 Nonce : Type}
    (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (dest : NodeID) (ctx : ReplicationServiceAPI.Context A.Operation)
    (l : EnumeratedNetwork.LocalTransition Nonce) (abs : ExtraTransition P1 P3 P5)
    (qy : Option (Query A.Result)) (hv : toM st dest = none) :
    (lTr A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy).base =
      .global .noop := by
  have hp := pTr_nonmember A pcall0 cparams crypto codec st dest ctx l abs qy hv
  simp only [lTr, AbstractReplica.lsTr, AbstractReplica.lsBase]
  rw [hp]

theorem nextState_other {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (dest : NodeID) (ctx : ReplicationServiceAPI.Context A.Operation)
    (l : EnumeratedNetwork.LocalTransition Nonce) (abs : ExtraTransition P1 P3 P5)
    (qy : Option (Query A.Result)) (j : NodeID) (hj : j < st.nodes.length)
    (hne : j ≠ dest) :
    (nextState A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
      qy).nodes[j]! = st.nodes[j]! := by
  rw [(nextState_nodes A pcall0 cparams crypto codec st dest ctx l abs qy).2 j hj]
  rcases hn : st.nodes[j]! with _ | n
  · rfl
  · simp only [Option.map_some, Option.some.injEq]
    obtain ⟨c3, l3, hb3⟩ := child_dest A pcall0 cparams crypto codec st dest ctx
      l abs qy
    rcases n with ⟨f, g⟩
    show (⟨AbstractFrontend.nextNode (fepCall pcall0 codec) crypto (fSt st)
        (fTr A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy) j f,
      ZeroExtensionSpec.node'
        (stackSpec (LM := LM) (P1 := P1) (P3 := P3) (Nonce := Nonce) A) crypto
        (AbstractProtocol2OptionalBroadcast.codec2 codec) pcall0.second
        (AbstractProtocol2OptionalBroadcast.state2 st)
        (zTr A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy)
        j g⟩ : Node A.Machine A.Result) = ⟨f, g⟩
    have e1 : AbstractFrontend.nextNode (fepCall pcall0 codec) crypto (fSt st)
        (fTr A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy) j f =
        f := by
      simp only [AbstractFrontend.nextNode, hb3, hne, ↓reduceIte]
    rw [e1]
    congr 1
    rcases g with s | _
    · simp only [ZeroExtensionSpec.node']
      split_ifs with hnoop
      · rfl
      · split
        · rename_i k hk
          have hk' : toM st j = some k := hk
          rcases hv : toM st dest with _ | i
          · exfalso
            apply hnoop
            have := pTr_nonmember A pcall0 cparams crypto codec st dest ctx l
              abs qy hv
            show ZeroExtensionSpec.isNoop (pTr A pcall0 cparams crypto codec st
              ⟨.local_ dest ctx l, abs⟩ qy).base = true
            rw [this]; rfl
          · have hki : k ≠ i := by
              intro he
              subst he
              obtain ⟨-, -, e1⟩ := ZeroExtensionRanks.toMember_some hk'
              obtain ⟨-, -, e2⟩ := ZeroExtensionRanks.toMember_some hv
              exact hne (e1.symm.trans e2)
            obtain ⟨c1, l1, hb1⟩ := pTr_member A pcall0
              cparams crypto codec st dest ctx l abs qy hv
            show (ZeroExtensionSpec.Seat.member
              (AbstractReplica.nextNode (wf A.opcodec)
                  (rpCall pcall0 codec (rDir st)) (sCrypto crypto st)
                  (AbstractProtocol2OptionalBroadcast.codec2 codec) (sSt st)
                  (pTr A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy)
                  k s : StackNode A.Machine A.Result)) = .member s
            simp only [AbstractReplica.nextNode, hb1, Ne.symm hki, ↓reduceIte]
        · rfl
    · rfl

theorem relabel_ls {LM Operation Argument' Nonce : Type}
    (codec : Codec.Bytes (MessageL LM))
    (crypto : Cryptosystem Nonce) (d : Runtime.Members) (dA : Runtime.Directory)
    (id i : NodeID) (hv : ZeroExtensionRanks.toMember d dA id = some i)
    (ctx : ReplicationServiceAPI.Context Operation)
    (ctx' : Argument') (l : EnumeratedNetwork.LocalTransition Nonce) :
    let evt := EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l)
    let l1 := relabel (ZeroExtensionSpec.projLocal d dA l)
      (match l with | .message _ _ msg _ => IsLSMsg codec msg | _ => True)
    (match l1 with | .message _ _ _ _ => true | _ => false) =
      RSMImplementation.logMessage codec evt ∧
    ((match l1 with | .timeout _ => True | _ => False) ↔
      (match evt with | .timeout _ => True | _ => False)) ∧
    (RSMImplementation.logMessage codec evt = true →
      EnumeratedNetwork.transitionEvent
        (ZeroExtensionRanks.memberCryptoAt d crypto dA) (.local_ i ctx' l1) = evt ∧
      ∃ msg sigs, evt = .message msg sigs) := by
  intro evt l1
  cases l with
  | interrupt =>
    simp only [l1, ZeroExtensionSpec.projLocal, relabel_interrupt]
    exact ⟨rfl, Iff.rfl, fun h => by cases h⟩
  | timeout t =>
    simp only [l1, ZeroExtensionSpec.projLocal, relabel_timeout]
    exact ⟨rfl, Iff.rfl, fun h => by cases h⟩
  | message created src msg presigs =>
    have hrun :=
        logMessage_is crypto codec (.message created src msg presigs) id ctx
    by_cases hm : IsLSMsg codec msg
    · have hr := hrun.mpr hm
      simp only [l1]
      rw [relabel_keep _ _ hm]
      refine ⟨hr.symm, Iff.rfl, fun _ => ⟨?_, _, _, rfl⟩⟩
      exact (ZeroExtensionNetwork.transitionEvent_projAt crypto hv ctx'
        (.message created src msg presigs)).symm
    · have hr : RSMImplementation.logMessage codec
          (EnumeratedNetwork.transitionEvent crypto
            (.local_ id ctx (.message created src msg presigs))) = false := by
        cases h : RSMImplementation.logMessage codec
          (EnumeratedNetwork.transitionEvent crypto
              (.local_ id ctx (.message created src msg presigs)))
        · rfl
        · exact absurd (hrun.mp h) hm
      simp only [l1, ZeroExtensionSpec.projLocal]
      rw [relabel_drop _ _ _ _ _ hm]
      exact ⟨hr.symm, Iff.rfl, fun h => by
        have h' : RSMImplementation.logMessage codec evt = true := h
        simp only [evt] at h'; rw [hr] at h'; cases h'⟩

theorem issue_fe {LM Operation Argument Nonce : Type}
    (opcodec : Codec.Bytes Operation)
    (codec : Codec.Bytes (MessageL LM)) (crypto : Cryptosystem Nonce)
    (id : NodeID) (ctx' : Argument)
    (ctx : ReplicationServiceAPI.Context Operation)
    (l : EnumeratedNetwork.LocalTransition Nonce) (iss : List Runtime.Message) :
    let evt := EnumeratedNetwork.transitionEvent crypto (.local_ id ctx' l)
    (match relabel l
        (match l with | .message _ _ msg _ => IsFEMsg codec msg | _ => True),
        RSMImplementation.issue opcodec evt ctx () with
     | .interrupt, .sendRequest pay => iss ++ [pay]
     | _, _ => iss) =
      (match evt, ctx.issue () with
       | .interrupt, some op => iss ++ [opcodec.enc op]
       | _, _ => iss) := by
  intro evt
  cases l with
  | interrupt =>
    rw [relabel_interrupt]
    simp only [evt, EnumeratedNetwork.transitionEvent, RSMImplementation.issue]
    cases ctx.issue () <;> rfl
  | timeout t => rw [relabel_timeout]; rfl
  | message created src msg presigs =>
    by_cases hm : IsFEMsg codec msg
    · rw [relabel_keep _ _ hm]; rfl
    · rw [relabel_drop _ _ _ _ _ hm]; rfl

theorem fe_nextNode_issued {Private Nonce : Type}
    (pcall : AbstractFrontend.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (st : AbstractFrontend.State Private) (d : NodeID)
    (c : FrontendAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (a : AbstractFrontend.ExtraTransition Private) (node : AbstractFrontend.Node) :
    (AbstractFrontend.nextNode pcall crypto st
      { base := .local_ d c l, abs := a } d node).issued =
      (match l, c.interrupt () with
       | .interrupt, .sendRequest pay => node.issued ++ [pay]
       | _, _ => node.issued) := by
  simp only [AbstractFrontend.nextNode, ↓reduceIte,
    AbstractFrontend.replyAfter_issued]
  cases l with
  | timeout t =>
    simp only [AbstractFrontend.nextNodeLocal]
    split_ifs <;> rfl
  | interrupt =>
    simp only [AbstractFrontend.nextNodeLocal]
    split_ifs <;>
      (simp only [AbstractFrontend.issue]; cases c.interrupt () <;> rfl)
  | message created src msg presigs =>
    simp only [AbstractFrontend.nextNodeLocal]
    split_ifs <;> rfl

theorem fe_issue_submitted' {Private Nonce : Type} (node : AbstractFrontend.Node)
    (tr : AbstractFrontend.Transition Private Nonce) :
    (AbstractFrontend.issue node tr).submitted = node.submitted := by
  unfold AbstractFrontend.issue
  split
  · split <;> rfl
  · rfl

theorem fe_submitted_ge (n : AbstractFrontend.Node) (p : AbstractFrontend.Parameters)
    (e : Nat) : n.submitted ≤ AbstractFrontend.submitted n p e := by
  unfold AbstractFrontend.submitted
  dsimp only
  split_ifs <;> first | exact le_refl _ | exact Nat.le_of_lt ‹_›

theorem fe_nextNode_submitted_ge {Private Nonce : Type}
    (pcall : AbstractFrontend.PrivateCall Private)
    (crypto : Cryptosystem Nonce)
    (st : AbstractFrontend.State Private) (tr : AbstractFrontend.Transition Private Nonce)
    (i : NodeID) (node : AbstractFrontend.Node) :
    node.submitted ≤ (AbstractFrontend.nextNode pcall crypto st tr i node).submitted := by
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨d, c, l⟩
  · exact le_refl _
  simp only [AbstractFrontend.nextNode]
  split_ifs
  · rw [AbstractFrontend.replyAfter_submitted]
    cases l with
    | timeout t =>
      simp only [AbstractFrontend.nextNodeLocal]; split_ifs <;> simp
    | interrupt =>
      simp only [AbstractFrontend.nextNodeLocal]
      have := fe_submitted_ge (AbstractFrontend.issue (Nonce := Nonce) node
        { base := .local_ d c .interrupt, abs := abs }) st.extra.params
        (AbstractFrontend.notifiedAfter pcall crypto st
          { base := .local_ d c .interrupt, abs := abs } node)
      rw [fe_issue_submitted'] at this
      split_ifs <;> first | exact this | (simp only [fe_issue_submitted']; exact Nat.le_refl _)
    | message a b m p =>
      simp only [AbstractFrontend.nextNodeLocal]
      have := fe_submitted_ge node st.extra.params
        (AbstractFrontend.notifiedAfter pcall crypto st
          { base := .local_ d c (.message a b m p), abs := abs } node)
      split_ifs <;> first | exact this | exact Nat.le_refl _
  · exact le_refl _

theorem ls_local {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce) (qy : Option (Query A.Result))
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce) A).Qyp crypto
        codec pcall0) st tr.base qy)
    (hva : VouchedAuthentic st) (hz : ZShape crypto st) :
    let st' := nextState A pcall0 cparams crypto codec st tr qy
    let ltr := lTr A pcall0 cparams crypto codec st tr qy
    let ftr := fTr A pcall0 cparams crypto codec st tr qy
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    let e := st.extra.second.a.first
    let e' := st'.extra.second.a.first
    let run := RSMImplementation.logMessage codec evt
    let lchk : ReplicatedLogServiceAPI.CheckQ := match ltr.base with
      | .local_ _ lctx _ => lctx.checkRequest
      | .global _ => fun _ => RuntimeLibrary.futureNone
    let allot := st.extra.second.a.second.params.allotment
    st'.extra.second.a.first.params = st.extra.second.a.first.params ∧
    st'.extra.second.a.second.params = st.extra.second.a.second.params ∧
    e.logReqs ⊆ e'.logReqs ∧
    (∀ cv ∈ e'.logReqs, cv ∈ e.logReqs ∨ AuthenticCV st cv) ∧
    (∃ ops : List ClientValueCodec.ClientValue, (∀ cv ∈ ops, cv ∈ e'.logReqs) ∧
      AbstractReplica.LogState.logged (T := A.toServiceType) e' =
        ops.foldl (ReplicaAPI.applyCV A st.extra.second.a.second.params.dir.dir (lsIssuers st))
          (AbstractReplica.LogState.logged (T := A.toServiceType) e)) ∧
    st'.nodes.length = st.nodes.length ∧
    (∀ i : Nat, i < st.nodes.length → st'.nodes[i]!.isSome =
        st.nodes[i]!.isSome) ∧
    (∀ i : Nat, i < st.nodes.length ∧ st.nodes[i]!.isSome = true ∧
      ¬ (match tr.base with | .local_ dest _ _ => i =
                             dest | .global _ => False) →
      st'.nodes[i]! = st.nodes[i]!) ∧
    (∀ j s', HonestNode (sSt st').nodes j s' →
      ¬ (match tr.base with | .local_ dest _ _ => toM st dest = some j
                            | .global _ => False) →
      HonestNode (sSt st).nodes j s') ∧
    (∀ cv ∈ st'.extra.second.a.first.vouchedReqs, AuthenticCV st cv) ∧
    (match tr.base with
     | .local_ id ctx _ =>
       ∀ h : id < st.nodes.length ∧ st.nodes[id]!.isSome = true,
       ∀ h' : st'.nodes[id]!.isSome = true,
         let node := st.nodes[id]!.get h.2
         let node' := st'.nodes[id]!.get h'
         node'.first.issued =
           (match evt, ctx.issue () with
            | .interrupt, some op => node.first.issued ++ [A.opcodec.enc op]
            | _, _ => node.first.issued) ∧
         (toM st id = none →
           (sSt st').extra = (sSt st).extra ∧ (sSt st').nodes = (sSt st).nodes ∧
           (match ftr.base with
            | .local_ dst fctx _ =>
              dst = id ∧ ftr.abs = tr.abs.first ∧ fctx.results () = []
            | .global _ => False)) ∧
         (∀ i, toM st id = some i →
           ∃ s, node.second = .member s ∧ HonestNode (sSt st).nodes i s ∧
           let levt := EnumeratedNetwork.transitionEvent (sCrypto crypto st) ltr.base
           let a := AbstractReplica.advancedAt
             (AbstractProtocol2OptionalBroadcast.codec2 codec)
             (rpCall pcall0 codec (rDir st)) (sSt st) i evt lchk s
           (match ltr.base with
            | .local_ dst _ ll =>
              dst = i ∧ ltr.abs = AbstractReplica.lsWitness tr.abs.second.first ∧
              (match ll with | .message _ _ _ _ => true | _ => false) = run ∧
              ((match ll with | .timeout _ => True | _ => False) ↔
                (match evt with | .timeout _ => True | _ => False)) ∧
              (run = true → levt = evt)
            | .global _ => False) ∧
           (run = false → a = none) ∧
           (match ftr.base with
            | .local_ dst fctx _ =>
              dst = id ∧ ftr.abs = tr.abs.first ∧
              (match a with
               | none => fctx.results () = []
               | some adv =>
                 (∀ kr ∈ fctx.results (), kr.1.1 < lsIssuers st →
                   kr.1.2 < adv.reach kr.1.1 ∧
                   ∃ v, ((e.done[kr.1.1]!)[kr.1.2]? = some v) ∧
                     kr.2 = A.rcodec.enc v) ∧
                 (∀ j, j < lsIssuers st → ∀ c, s.frontier j ≤ c →
                   adv.reach j ≤ c + allot → c < adv.reach j →
                   ∃ r, ((j, c), r) ∈ fctx.results ()))
            | .global _ => False) ∧
           (∃ s', HonestNode (sSt st').nodes i s') ∧
           ∀ s', HonestNode (sSt st').nodes i s' →
             s' =
               (match ltr.base with
                | .local_ _ lctx ll =>
                  match ll with
                  | .timeout _ => s
                  | _ => AbstractReplica.nodeAfter (wf A.opcodec) (sSt st)
                      lctx.incoming lctx.checkRequest ll tr.abs.second.first.relayed s
                      (AbstractReplica.steppedOf a s) (AbstractReplica.reachOf a s)
                | .global _ => s))
     | .global _ => True) := by
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨id, ctx, l⟩
  · exact h1.elim
  obtain ⟨hsub, -, hs⟩ := hz
  have hq : qy.isSome = true := h2.1.mp h1
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hq
  have hqv := h2.2 q rfl
  have hloc := child_step_local A pcall0 cparams crypto codec st
    ⟨.local_ id ctx l, abs⟩ (some q) trivial hsub
  have hlocf := child_step_local_fe A pcall0 cparams crypto codec st
    ⟨.local_ id ctx l, abs⟩ (some q) trivial
  have hlab := child_labels A pcall0 cparams crypto codec st
    ⟨.local_ id ctx l, abs⟩ (some q) trivial h1 rfl hs
  have hqf := query_parts_fe A pcall0 crypto codec st id
    (EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l)) q hqv h1
  obtain ⟨-, -, -, hstk, hlen, hsome⟩ := hloc
  obtain ⟨-, hnodef⟩ := hlocf
  simp only at hlab hstk
  obtain ⟨hlabm, hlabz, hftr⟩ := hlab
  obtain ⟨hstkm, hstkz⟩ := hstk
  rw [hftr] at hnodef ⊢
  have hchk : ∀ p, q.first.checkRequest p () =
      (fepCall pcall0 codec).unseal_ st.extra.first.priv p := hqf.2.2.1
  have hU : AbstractFrontend.UnsealAuthentic (fepCall pcall0 codec) (fSt st) :=
    hqf.2.2.2.2.1
  have hint : (cCtx A.opcodec crypto codec ⟨.local_ id ctx l, abs⟩ q).first.interrupt
      = RSMImplementation.issue A.opcodec
        (EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l)) ctx := by
    show (RSMImplementation.contextHelper A.opcodec codec _ q ctx).first.interrupt
      = _
    unfold RSMImplementation.contextHelper
    split <;> rfl
  have hiss : ∀ (h : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
      (h' : (nextState A pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩
        (some q)).nodes[id]!.isSome = true),
      ((nextState A pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩
        (some q)).nodes[id]!.get h').first.issued =
        (match EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l),
            ctx.issue () with
         | .interrupt, some op =>
           (st.nodes[id]!.get h.2).first.issued ++ [A.opcodec.enc op]
         | _, _ => (st.nodes[id]!.get h.2).first.issued) := by
    intro h h'
    refine (congrArg AbstractFrontend.Node.issued (hnodef id h h')).trans ?_
    rw [fe_nextNode_issued, hint]
    have hi := issue_fe A.opcodec codec crypto id ctx ctx l
      (st.nodes[id]!.get h.2).first.issued
    simp only at hi ⊢
    convert hi using 2
    cases ctx.issue () <;> cases EnumeratedNetwork.transitionEvent crypto
      (EnumeratedNetwork.Transition.local_ id ctx l) <;> rfl
  have hother : ∀ i : Nat, i < st.nodes.length ∧ st.nodes[i]!.isSome = true ∧
      ¬ i = id →
      (nextState A pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩
        (some q)).nodes[i]! = st.nodes[i]! := by
    rintro i ⟨hi1, -, hi3⟩
    exact nextState_other A pcall0 cparams crypto codec st id ctx l abs (some q) i
      hi1 hi3
  rcases hv : toM st id with _ | i
  ·
    have hltr := hlabz hv
    obtain ⟨hse, hsn⟩ := hstkz hv
    have hq2 : q.second = none := query_parts_zero A pcall0 crypto codec st id
      (EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l)) q hqv hv
    rw [hltr]
    intro st' ltr ftr evt e e' run lchk allot
    have hee : e' = e := by
      show (sSt st').extra.first = (sSt st).extra.first
      rw [hse]
    refine ⟨?_, ?_, ?_, ?_, ?_, hlen, hsome, hother, ?_, ?_, ?_⟩
    · show (sSt st').extra.first.params = (sSt st).extra.first.params
      rw [hse]
    · show (sSt st').extra.second.params = (sSt st).extra.second.params
      rw [hse]
    · rw [hee]
    · intro cv hcv; rw [hee] at hcv; exact Or.inl hcv
    · exact ⟨[], fun _ h => (List.not_mem_nil h).elim, by rw [hee]; rfl⟩
    · intro j s' hj _
      rw [hsn] at hj; exact hj
    · intro cv hcv
      have hcv' : cv ∈ (sSt st).extra.first.vouchedReqs := by
        rw [← hse]; exact hcv
      exact hva cv hcv'
    · intro h h' node node'
      refine ⟨hiss h h', fun _ => ⟨hse, hsn, rfl, rfl, ?_⟩, fun i hi => by
        rw [hv] at hi; cases hi⟩
      show (RSMImplementation.contextHelper A.opcodec codec _ q ctx).first.results
        () = []
      unfold RSMImplementation.contextHelper
      rw [hq2]
      rfl
  ·
    obtain ⟨q2, s, hq2, hsm, hsi, hqr⟩ := query_parts A pcall0 cparams
      crypto codec st id (EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l))
      q hqv hs (honestNode_of_guard h1) hv
    have hltr := hlabm i hv s hsi
    obtain ⟨hv1, hiff⟩ := hstkm i hv
    obtain ⟨cP, lP, hp1⟩ := pTr_member A pcall0 cparams crypto codec st id ctx l abs
      (some q) hv
    have hltr' : AbstractReplica.lsTr (AbstractProtocol2OptionalBroadcast.codec2 codec)
        (pTr A pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩ (some q)) = _ :=
      hltr
    have hF := AbstractReplica.nextExtra_facts A (AbstractProtocol2OptionalBroadcast.codec2 codec)
      (sSt st) (pTr A pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩ (some q))
    rw [← hv1, hltr'] at hF
    obtain ⟨hF1, hF2, hF3, hF4, hF5, hF6⟩ := hF
    rw [hltr]
    have hCtx : cCtx A.opcodec crypto codec ⟨.local_ id ctx l, abs⟩ q =
        RSMImplementation.contextHelperS A.opcodec codec
          (EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l))
          ⟨q.first, q2⟩ ctx := by
      show RSMImplementation.contextHelper A.opcodec codec _ q ctx = _
      unfold RSMImplementation.contextHelper
      rw [hq2]
    have hchk' : ∀ p,
        (cCtx A.opcodec crypto codec ⟨.local_ id ctx l, abs⟩ q).second.checkRequest
          p () = (fepCall pcall0 codec).unseal_ st.extra.first.priv p := by
      intro p; rw [hCtx]; exact hchk p
    intro st' ltr ftr evt e e' run lchk allot
    have hvr : ∀ cv ∈ st'.extra.second.a.first.vouchedReqs,
        cv ∈ st.extra.second.a.first.vouchedReqs ∨
          cv ∈ AbstractReplica.checkedReqsAt (lSt st) ltr := fun cv h => hF6 h
    have hNV : ∀ cv ∈ st'.extra.second.a.first.vouchedReqs, AuthenticCV st cv := by
      intro cv hcv
      rcases hvr cv hcv with hx | hx
      · exact hva cv hx
      · simp only [ltr, AbstractReplica.checkedReqsAt] at hx
        split_ifs at hx
        · obtain ⟨p, hp⟩ := hx
          exact checkedReq_authentic pcall0 codec st hU _ hchk' p cv hp
        · simp at hx
    have hsother : ∀ j s', HonestNode (sSt st').nodes j s' → ¬ some i = some j →
        HonestNode (sSt st).nodes j s' := by
      intro j s' hj hne
      obtain ⟨n, hn, he⟩ := (hiff j s').1 hj
      have hji : ¬ i = j := fun e => hne (e ▸ rfl)
      simp only [AbstractReplica.nextNode, hp1, hji, ↓reduceIte] at he
      rw [← he]; exact hn
    refine ⟨hF1, hF2, hF3, fun cv hcv => ?_, hF5, hlen, hsome, hother,
      fun j s' hj hne => hsother j s' hj (by simp only at hne; rwa [hv] at hne),
      hNV, ?_⟩
    · rcases hF4 hcv with h | h
      · exact Or.inl h
      · exact Or.inr (hNV cv h)
    · intro h h' node node'
      refine ⟨hiss h h', fun hn => (by rw [hv] at hn; cases hn), fun i' hi' => ?_⟩
      rw [hv] at hi'
      cases hi'
      refine ⟨s, hsm, hsi, ?_⟩
      intro levt a
      obtain ⟨hR1, hR2, hR3⟩ := relabel_ls codec crypto (nDir st) (rDir st) id i hv
        ctx (AbstractReplica.lsCtxOf
          (cCtx A.opcodec crypto codec ⟨.local_ id ctx l, abs⟩ q).second) l
      have hlchk : lchk = q.first.checkRequest := by
        show (cCtx A.opcodec crypto codec ⟨.local_ id ctx l, abs⟩ q).second.checkRequest
          = _
        rw [hCtx]; rfl
      have hr' : ReplicaAPI.logMessage
          (AbstractProtocol2OptionalBroadcast.codec2 codec) evt = run := by
        rw [show AbstractProtocol2OptionalBroadcast.codec2 codec =
          SumCodec2Example.codec2 codec from rfl,
          RSMImplementation.logMessage_codec2]
      have hnone : run = false → a = none := fun hr =>
        AbstractReplica.advancedAt_none _ _ _ _ _ _ _ (by rw [hr', hr])
      refine ⟨⟨rfl, rfl, hR1, hR2, fun hr => (hR3 hr).1⟩, hnone, ⟨rfl, rfl, ?_⟩,
        ⟨_, (hiff i _).2 ⟨s, hsi, rfl⟩⟩, fun s' hs' => ?_⟩
      ·
        have hres : (cCtx A.opcodec crypto codec ⟨.local_ id ctx l, abs⟩ q).first.results
            () = q2.results q.first.checkRequest := by
          rw [hCtx]; rfl
        rw [hres]
        have hq := hqr q.first.checkRequest
        simp only [a, hlchk]
        exact hq
      · obtain ⟨n, hn, he⟩ := (hiff i s').1 hs'
        have hns : n = s := hn.unique hsi
        subst hns
        rw [← he]
        simp only [AbstractReplica.nextNode, hp1, ↓reduceIte]
        rw [AbstractReplica.stepNode_lsTr _ _ _ _ _ _ _ _ _ _ hp1]
        have hb := congrArg AbstractNetwork.Transition.base hltr'
        simp only [AbstractReplica.lsTr, AbstractReplica.lsBase, hp1, EnumeratedNetwork.Transition.local_.injEq]
          at hb
        obtain ⟨-, hbc, hbl⟩ := hb
        have hae : AbstractReplica.advancedAt (AbstractProtocol2OptionalBroadcast.codec2 codec)
            (rpCall pcall0 codec (rDir st)) (sSt st) i
            (EnumeratedNetwork.transitionEvent (sCrypto crypto st)
              (EnumeratedNetwork.Transition.local_ i cP lP))
            (AbstractReplica.lsCtxOf
              (cCtx A.opcodec crypto codec ⟨.local_ id ctx l, abs⟩ q).second).checkRequest
            n = a := by
          have hlm := AbstractReplica.logMessage_lsLabel (sCrypto crypto st)
            (AbstractProtocol2OptionalBroadcast.codec2 codec) i cP lP
          rw [hbl] at hlm
          cases hr : run
          · rw [hnone hr]
            exact AbstractReplica.advancedAt_none _ _ _ _ _ _ _ (hlm.trans (hR1.trans hr))
          · have hm : (match AbstractReplica.lsLabel
                (AbstractProtocol2OptionalBroadcast.codec2 codec) lP with
                | .message _ _ _ _ => true | _ => false) = true := by
              rw [hbl]; exact hR1.trans hr
            have he := AbstractReplica.lsLabel_event (sCrypto crypto st)
              (AbstractProtocol2OptionalBroadcast.codec2 codec) i
              (AbstractReplica.lsCtxOf cP) cP lP hm
            rw [← he, hbl, hbc]
            exact congrArg (fun e => AbstractReplica.advancedAt
              (AbstractProtocol2OptionalBroadcast.codec2 codec)
              (rpCall pcall0 codec (rDir st)) (sSt st) i e lchk n) (hR3 hr).1
        rw [hltr']
        simp only
        rw [hae]
        rfl

theorem checked_not_honest {P Nonce : Type}
    (st : AbstractReplicatedLogService.State P)
    (tr : AbstractReplicatedLogService.Transition P Nonce) (dest : NodeID)
    (c : ReplicatedLogServiceAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ dest c l)
    (hn : ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true)) :
    AbstractReplicatedLogService.checkedAt st tr = ∅ ∧
    AbstractReplica.checkedReqsAt st tr = ∅ := by
  have hnh : ¬ ∃ node, HonestNode st.nodes dest node := by
    rw [honestNode_iff_guard]; exact hn
  simp only [AbstractReplicatedLogService.checkedAt,
    AbstractReplica.checkedReqsAt, hb, hnh, ↓reduceIte, and_self]

theorem lSt_not_honest {P1 P3 P5 Machine Result : Type}
    (st : State P1 P3 P5 Machine Result) {dest i : NodeID}
    (hv : toM st dest = some i)
    (h : ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true)) :
    ¬ (i < (lSt st).nodes.length ∧ (lSt st).nodes[i]!.isSome = true) := by
  intro hh
  obtain ⟨a, ha⟩ := honestNode_iff_guard.2 hh
  obtain ⟨b, hn, -⟩ := (nodes_honest st).2.2 i a ha
  obtain ⟨-, f, hf⟩ := (honest_sSt st i b).1 hn
  obtain ⟨-, -, he⟩ := ZeroExtensionRanks.toMember_some hv
  have he' : toF st i = dest := he
  rw [he'] at hf
  exact h hf.guard

theorem byzantine_local {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce) (qy : Option (Query A.Result))
    (h : match tr.base with
      | .local_ dest _ _ =>
          ¬ (dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true)
      | .global _ => False)
    (hva : VouchedAuthentic st)
    (hsub : ZeroExtensionRanks.Sub (rDir st) (nDir st)) :
    let st' := nextState A pcall0 cparams crypto codec st tr qy
    let e := st.extra.second.a.first
    let e' := st'.extra.second.a.first
    e.logReqs ⊆ e'.logReqs ∧
    (∀ cv ∈ e'.logReqs, cv ∈ e.logReqs ∨ AuthenticCV st cv) ∧
    (∃ ops : List ClientValueCodec.ClientValue, (∀ cv ∈ ops, cv ∈ e'.logReqs) ∧
      AbstractReplica.LogState.logged (T := A.toServiceType) e' =
        ops.foldl (ReplicaAPI.applyCV A st.extra.second.a.second.params.dir.dir (lsIssuers st))
          (AbstractReplica.LogState.logged (T := A.toServiceType) e)) ∧
    st'.extra.second.a.first.params = st.extra.second.a.first.params ∧
    st'.extra.second.a.second.params = st.extra.second.a.second.params ∧
    st'.nodes = st.nodes ∧
    st'.extra.second.a.first.vouchedReqs ⊆ st.extra.second.a.first.vouchedReqs ∧
    st'.extra.second.a.first.vouched ⊆ st.extra.second.a.first.vouched ∧
    st'.extra.first.priv = st.extra.first.priv := by
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h.elim
  have hlocf := child_step_local_fe A pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ qy trivial
  have hloc := child_step_local A pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ qy trivial hsub
  obtain ⟨-, -, -, hstk, hlen, hsome⟩ := hloc
  simp only at hstk
  obtain ⟨hstkm, hstkz⟩ := hstk
  obtain ⟨c3, l3, hb3⟩ := child_dest A pcall0 cparams crypto codec st dest ctx l
    abs qy
  intro st'
  have hnodes : st'.nodes = st.nodes := by
    apply List.ext_getElem hlen
    intro i hi1 hi2
    have e1 := getElem!_pos st'.nodes i hi1
    have e2 := getElem!_pos st.nodes i hi2
    rw [← e1, ← e2]
    by_cases hne : i = dest
    · subst hne
      have hs : st.nodes[i]!.isSome = false := by
        cases hh : st.nodes[i]!.isSome
        · rfl
        · exact absurd ⟨hi2, hh⟩ h
      have hs' : st'.nodes[i]!.isSome = false := by rw [hsome i hi2]; exact hs
      have a : st'.nodes[i]! = none :=
        Option.not_isSome_iff_eq_none.mp (by simpa using hs')
      have b : st.nodes[i]! = none :=
        Option.not_isSome_iff_eq_none.mp (by simpa using hs)
      rw [a, b]
    · exact nextState_other A pcall0 cparams crypto codec st dest ctx l abs qy i
        hi2 hne
  have hpriv : st'.extra.first.priv = st.extra.first.priv := by
    obtain ⟨hfe, -⟩ := hlocf
    simp only [st']
    rw [hfe]
    simp only [hb3, AbstractFrontend.nextBase]
    have hnf : ¬ ∃ node, HonestNode (fSt st).nodes dest node := by
      rw [honestNode_iff_guard]
      simp only [fSt, AbstractProtocol2OptionalBroadcast.state1,
        AbstractProtocol2OptionalBroadcast.nodes1_length,
        AbstractProtocol2OptionalBroadcast.nodes1_getElem!, Option.isSome_map]
      exact h
    simp only [hnf, not_false_eq_true, ↓reduceIte]
    rfl
  rcases hv : toM st dest with _ | i
  ·
    obtain ⟨hse, -⟩ := hstkz hv
    have hx : st'.extra.second.a = st.extra.second.a := hse
    intro e e'
    have hee : e' = e := by show st'.extra.second.a.first = _; rw [hx]
    refine ⟨by rw [hee], fun cv hcv => by rw [hee] at hcv; exact Or.inl hcv,
      ⟨[], fun _ h => (List.not_mem_nil h).elim, by rw [hee]; rfl⟩, ?_, ?_, hnodes,
      ?_, ?_, hpriv⟩
    · show st'.extra.second.a.first.params = _
      rw [hx]
    · show st'.extra.second.a.second.params = _
      rw [hx]
    · show st'.extra.second.a.first.vouchedReqs ⊆ _
      rw [hx]
    · show st'.extra.second.a.first.vouched ⊆ _
      rw [hx]
  ·
    obtain ⟨hv1, -⟩ := hstkm i hv
    have hF := AbstractReplica.nextExtra_facts A (AbstractProtocol2OptionalBroadcast.codec2 codec)
      (sSt st) (pTr A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy)
    rw [← hv1] at hF
    obtain ⟨hF1, hF2, hF3, hF4, hF5, hF6⟩ := hF
    obtain ⟨c1, l1, hb1⟩ := child_dest_member A pcall0 cparams crypto codec
      st dest ctx l abs qy hv
    have hnl := lSt_not_honest st hv h
    obtain ⟨hce, hcvv⟩ := checked_not_honest (lSt st)
      (lTr A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy) i c1
      l1 hb1 hnl
    have hvv : st'.extra.second.a.first.vouchedReqs ⊆
        st.extra.second.a.first.vouchedReqs := by
      intro cv hcv
      rcases hF6 hcv with hx | hx
      · exact hx
      · have hx' : cv ∈ AbstractReplica.checkedReqsAt (lSt st)
            (lTr A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy) := hx
        rw [hcvv] at hx'; simp at hx'
    intro e e'
    refine ⟨hF3, fun cv hcv => ?_, hF5, hF1, hF2, hnodes, hvv, ?_, hpriv⟩
    · rcases hF4 hcv with h | h
      · exact Or.inl h
      · exact Or.inr (hva cv (hvv h))
    · intro x hx
      have hx' : x ∈ AbstractReplicatedLogService.nextVouched (lSt st)
          (lTr A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy) := by
        change x ∈ (sSt st').extra.first.vouched at hx
        rw [hv1] at hx
        exact (congrArg (x ∈ ·) (AbstractReplica.nextVouched_eq
          (AbstractProtocol2Sum.codec2 codec) (sSt st)
          (pTr A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy))).mp hx
      rcases nextVouched_sub _ _ x hx' with hx | hx
      · exact hx
      · rw [hce] at hx; simp at hx

def IssuedGrows {P1 P3 P5 Machine Result : Type} (st : State P1 P3 P5 Machine Result)
    (st' : State P1 P3 P5 Machine Result) : Prop :=
  st'.nodes.length = st.nodes.length ∧
  (∀ i : Nat, i < st.nodes.length → st'.nodes[i]!.isSome =
      st.nodes[i]!.isSome) ∧
  (∀ i : Nat, ∀ h : i < st.nodes.length ∧ st.nodes[i]!.isSome = true,
    ∀ h' : st'.nodes[i]!.isSome = true,
      (st.nodes[i]!.get h.2).first.issued.length ≤
        (st'.nodes[i]!.get h').first.issued.length ∧
      (st'.nodes[i]!.get h').first.issued.take
        (st.nodes[i]!.get h.2).first.issued.length =
        (st.nodes[i]!.get h.2).first.issued ∧
      (st.nodes[i]!.get h.2).first.submitted ≤
        (st'.nodes[i]!.get h').first.submitted)

theorem authenticCV_grows {P1 P3 P5 Machine Result : Type}
    (st : State P1 P3 P5 Machine Result)
    (st' : State P1 P3 P5 Machine Result) (cv : ClientValueCodec.ClientValue)
    (h1 : IssuedGrows st st') (h2 : AuthenticCV st cv) :
    AuthenticCV st' cv := by
  obtain ⟨hlen, hsome, hgrow⟩ := h1
  intro h'
  have hs : cv.src < st.nodes.length := by rw [← hlen]; exact h'.1
  have hss : st.nodes[cv.src]!.isSome = true := by rw [← hsome _ hs]; exact h'.2
  obtain ⟨hc, hp, hsb⟩ := h2 ⟨hs, hss⟩
  obtain ⟨hl, ht, hsl⟩ := hgrow _ ⟨hs, hss⟩ h'.2
  refine ⟨lt_of_lt_of_le hc hl, ?_, lt_of_lt_of_le hsb hsl⟩
  rw [hp]
  generalize (st.nodes[cv.src]!.get hss).first.issued = iss at hc hl ht
  generalize (st'.nodes[cv.src]!.get h'.2).first.issued = iss' at hl ht
  conv_lhs => rw [← ht]
  simp [getElem!_def, hc]

theorem option_get_congr {α : Type _} {o o' : Option α} (e : o = o')
    (h : o.isSome = true) (h' : o'.isSome = true) : o.get h = o'.get h' := by
  subst e; rfl

theorem applyCV_own_le (A : ReplicationServiceAPI.App) (dir : Runtime.Directory)
    (size : Nat)
    (l : ReplicationServiceAPI.Logged A.toServiceType)
    (cv : ClientValueCodec.ClientValue) (id B : Nat)
    (hB : cv.src = id → cv.cnt < B) (hf : (l.done[id]!).length ≤ B) :
    ((ReplicaAPI.applyCV A dir size l cv).done[id]!).length ≤ B := by
  unfold ReplicaAPI.applyCV
  split
  next ha =>
    obtain ⟨_, hlt, hcnt, _⟩ := ha
    simp only
    by_cases he : cv.src = id
    · subst he
      have h1 := hB rfl
      rw [getElem!_pos _ _ (by simpa using hlt), List.getElem_set_self]
      simp only [List.length_append, List.length_cons, List.length_nil]
      rw [← hcnt]
      exact h1
    · simp only [getElem!_def, List.getElem?_set_ne he] at hf ⊢
      exact hf
  · exact hf

theorem foldl_own_le (A : ReplicationServiceAPI.App) (dir : Runtime.Directory)
    (size : Nat) (cvs : List ClientValueCodec.ClientValue) (id B : Nat)
    (hB : ∀ cv ∈ cvs, cv.src = id → cv.cnt < B) :
    ∀ l : ReplicationServiceAPI.Logged A.toServiceType,
    (l.done[id]!).length ≤ B →
    ((cvs.foldl (ReplicaAPI.applyCV A dir size) l).done[id]!).length ≤ B := by
  induction cvs with
  | nil => intro l hf; exact hf
  | cons cv cvs ih =>
    intro l hf
    rw [List.foldl_cons]
    exact ih (fun c hc => hB c (List.mem_cons_of_mem _ hc)) _
      (applyCV_own_le A dir size l cv id B (hB cv (List.mem_cons_self ..)) hf)

theorem stack_stepOk {P1 P3 P5 : Type} (A : ReplicationServiceAPI.App)
    (st : State P1 P3 P5 A.Machine A.Result)
    (e e' : AbstractReplica.LogState P1 A.Machine A.Result) (dir : Runtime.Directory)
    (size : Nat)
    (h2 : ∀ cv ∈ e'.logReqs, cv ∈ e.logReqs ∨ AuthenticCV st cv)
    (h3 : ∃ ops : List ClientValueCodec.ClientValue, (∀ cv ∈ ops, cv ∈ e'.logReqs) ∧
      AbstractReplica.LogState.logged (T := A.toServiceType) e' =
        ops.foldl (ReplicaAPI.applyCV A dir size)
          (AbstractReplica.LogState.logged (T := A.toServiceType) e))
    (ha : ∀ cv ∈ e.logReqs, AuthenticCV st cv)
    (hd : e.done.length = st.nodes.length ∧
      ∀ (id : NodeID) (h : id < st.nodes.length ∧ st.nodes[id]!.isSome = true),
        (e.done[id]!).length ≤ (st.nodes[id]!.get h.2).first.issued.length ∧
        (e.done[id]!).length ≤ (st.nodes[id]!.get h.2).first.submitted) :
    (∀ cv ∈ e'.logReqs, AuthenticCV st cv) ∧
    (e'.done.length = st.nodes.length ∧
      ∀ (id : NodeID) (h : id < st.nodes.length ∧ st.nodes[id]!.isSome = true),
        (e'.done[id]!).length ≤ (st.nodes[id]!.get h.2).first.issued.length ∧
        (e'.done[id]!).length ≤ (st.nodes[id]!.get h.2).first.submitted) ∧
    DoneExtends st.nodes.length (AbstractReplica.LogState.logged (T := A.toServiceType) e)
      (AbstractReplica.LogState.logged (T := A.toServiceType) e') := by
  have hauth : ∀ cv ∈ e'.logReqs, AuthenticCV st cv := fun cv hcv =>
    (h2 cv hcv).elim (ha cv) id
  obtain ⟨ops, hops, heq⟩ := h3
  have hdone : e'.done = (ops.foldl (ReplicaAPI.applyCV A dir size)
      (AbstractReplica.LogState.logged (T := A.toServiceType) e)).done :=
    congrArg ReplicationServiceAPI.Logged.done heq
  have hB : ∀ (id : NodeID) (h : id < st.nodes.length ∧ st.nodes[id]!.isSome = true),
      ∀ cv ∈ ops, cv.src = id →
        cv.cnt < (st.nodes[id]!.get h.2).first.issued.length ∧
        cv.cnt < (st.nodes[id]!.get h.2).first.submitted := by
    intro id h cv hcv he
    have hau := hauth cv (hops cv hcv) ⟨by rw [he]; exact h.1, by rw [he]; exact h.2⟩
    have hp := And.intro hau.1 hau.2.2
    revert hp
    generalize hg : st.nodes[cv.src]!.get _ = nd
    have : nd = st.nodes[id]!.get h.2 := by subst he; exact hg.symm
    subst this
    exact fun h => h
  refine ⟨hauth, ⟨?_, fun id h => ?_⟩, ?_⟩
  · rw [hdone, foldl_applyCV_size]; exact hd.1
  · rw [hdone]
    exact ⟨foldl_own_le A dir size ops id _ (fun cv hcv he => (hB id h cv hcv he).1) _
        (hd.2 id h).1,
      foldl_own_le A dir size ops id _ (fun cv hcv he => (hB id h cv hcv he).2) _
        (hd.2 id h).2⟩
  · rw [heq]; exact doneExtends_foldlN A dir size _ ops _

theorem authenticCV_nodes {P1 P3 P5 Machine Result : Type}
    (st st' : State P1 P3 P5 Machine Result)
    (cv : ClientValueCodec.ClientValue) (h : st'.nodes = st.nodes) :
    AuthenticCV st' cv ↔ AuthenticCV st cv := by
  cases st; cases st'
  simp only at h
  subst h
  exact Iff.rfl

theorem interpretParams_eq {P1 P3 P5 Machine Result : Type}
    (st st' : State P1 P3 P5 Machine Result)
    (h1 : st'.nodes.length = st.nodes.length)
    (h2 : st'.extra.second.a.first.params = st.extra.second.a.first.params)
    (h3 : st'.extra.second.a.second.params = st.extra.second.a.second.params) :
    interpretParams st' = interpretParams st := by
  simp only [interpretParams, h3]

theorem invar_local {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    [DecidableEq A.Operation] [DecidableEq A.Machine] [DecidableEq A.Result]
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce) (qy : Option (Query A.Result))
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce) A).Qyp crypto
        codec pcall0) st tr.base qy)
    (h3 : InvarHelper A st)
    (h4 : Codec.Invertible A.opcodec)
    (hva : VouchedAuthentic st) (hI : SizesFit st) (hz : ZShape crypto st) :
    let st' := nextState A pcall0 cparams crypto codec st tr qy
    InvarHelper A st' ∧
    (∀ cv ∈ st'.extra.second.a.first.logReqs, AuthenticCV st cv) ∧
    DoneExtends st.nodes.length
      (AbstractReplica.LogState.logged (T := A.toServiceType) st.extra.second.a.first)
      (AbstractReplica.LogState.logged (T := A.toServiceType) st'.extra.second.a.first) ∧
    interpretParams st' = interpretParams st ∧
    IssuedGrows st st' ∧ VouchedAuthentic st' := by
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨id, ctx, l⟩
  · exact h1.elim
  have hL := ls_local A pcall0 cparams crypto codec st
    ⟨.local_ id ctx l, abs⟩ qy h1 h2 hva hz
  intro st'
  obtain ⟨hpv, hpc, -, hR2, hops, hlen, hsome, hother, hsother, hvv, hstep⟩ := hL
  obtain ⟨hauth, hdone, hnodes⟩ := h3
  obtain ⟨ha', hd', hdx⟩ := stack_stepOk A st _ _ _ _ hR2 hops hauth hdone
  have hst := hstep h1 ((hsome id h1.1).trans h1.2)
  obtain ⟨hiss, -, hmem⟩ := hst
  have hsame : ∀ i (hi : i < st.nodes.length ∧ st.nodes[i]!.isSome = true)
      (hi' : st'.nodes[i]!.isSome = true), ¬ i = id →
      st'.nodes[i]!.get hi' = st.nodes[i]!.get hi.2 := by
    intro i hi hi' hne
    exact option_get_congr (hother i ⟨hi.1, hi.2, hne⟩) hi' hi.2
  have hgrow : IssuedGrows st st' := by
    refine ⟨hlen, hsome, fun i hi hi' => ?_⟩
    by_cases hne : i = id
    · subst hne
      have e : (st'.nodes[i]!.get hi').first = AbstractFrontend.nextNode
          (fepCall pcall0 codec) crypto (fSt st)
          (fTr A pcall0 cparams crypto codec st ⟨.local_ i ctx l, abs⟩ qy) i
          (st.nodes[i]!.get hi.2).first :=
        (child_step_local_fe A pcall0 cparams crypto codec st
          ⟨.local_ i ctx l, abs⟩ qy trivial).2 i hi hi'
      have hsg : (st.nodes[i]!.get hi.2).first.submitted ≤
          (st'.nodes[i]!.get hi').first.submitted := by
        rw [e]; exact fe_nextNode_submitted_ge _ _ _ _ _ _
      refine ⟨?_, ?_, hsg⟩ <;> rw [hiss] <;> split <;> simp
    · rw [hsame i hi hi' hne]
      simp
  have hI' : (sSt st).extra.first.params.issuers = st.nodes.length := hI.1
  refine ⟨⟨fun cv hcv => authenticCV_grows st st' _ hgrow (ha' cv hcv),
    ⟨by rw [hlen]; exact hd'.1, fun i hi => ?_⟩, ?_, ?_⟩, ha', hdx,
    interpretParams_eq st st' hlen hpv hpc, hgrow,
    fun cv hcv => authenticCV_grows st st' cv hgrow (hvv cv hcv)⟩
  ·
    have hi0 : i < st.nodes.length ∧ st.nodes[i]!.isSome = true :=
      ⟨by rw [← hlen]; exact hi.1, by
           rw [← hsome i (by rw [← hlen]; exact hi.1)]; exact hi.2⟩
    obtain ⟨hl, -, hsb⟩ := hgrow.2.2 i hi0 hi.2
    exact ⟨(hd'.2 i hi0).1.trans hl, (hd'.2 i hi0).2.trans hsb⟩
  ·
    intro i hi
    have hi0 : i < st.nodes.length ∧ st.nodes[i]!.isSome = true :=
      ⟨by rw [← hlen]; exact hi.1, by
           rw [← hsome i (by rw [← hlen]; exact hi.1)]; exact hi.2⟩
    have hdec := hnodes.1 i hi0
    have hs' := hi.2
    show ∀ k : Nat, k < (st'.nodes[i]!.get hs').first.issued.length →
        (A.opcodec.dec (st'.nodes[i]!.get hs').first.issued[k]!).isSome = true
    clear hi
    by_cases hne : i = id
    · subst hne
      rw [hiss]
      split
      next op _ _ =>
        intro k hk
        simp only [List.length_append, List.length_singleton] at hk
        have hinv : A.opcodec.dec (A.opcodec.enc op) = some op := by
          have := h4 op
          simpa [Codec.invertibleFor] using this
        exact (decodeAll_append A.opcodec _ op hdec hinv).1 k
            (by simpa using hk)
      · exact hdec
    · rw [hsame i hi0 hs' hne]
      exact hdec
  ·
    intro j s' hs'
    show st'.extra.second.a.first.params.allotment =
        st'.extra.second.a.second.params.allotment ∧
      ∀ src, src < st'.nodes.length →
        s'.frontier src ≤ (st'.extra.second.a.first.done[src]!).length
    rw [hlen, hpc, hpv]
    by_cases hj : toM st id = some j
    · obtain ⟨s, -, hsi, -, -, -, -, hs'eq⟩ := hmem j hj
      obtain ⟨hal, hok⟩ := hnodes.2 j s hsi
      refine ⟨hal, fun src hsrc => ?_⟩
      have hext := (hdx src hsrc).1
      have hfr := hs'eq s' hs'
      generalize (lTr A pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩
        qy).base = b at hfr
      have hsrc' : src < (sSt st).extra.first.params.issuers := by rw [hI']; exact hsrc
      rcases b with g | ⟨d, c, ll⟩
      · rw [hfr]; exact (hok src hsrc).trans hext
      · cases ll with
        | timeout t => rw [hfr]; exact (hok src hsrc).trans hext
        | interrupt =>
          rw [hfr]
          exact (AbstractReplica.reachOf_le _ _ _ _ _ _ s src hsrc' (hok src hsrc)).trans
            hext
        | message cr sm m p =>
          rw [hfr]
          exact (AbstractReplica.reachOf_le _ _ _ _ _ _ s src hsrc' (hok src hsrc)).trans
            hext
    · obtain ⟨hal, hok⟩ := hnodes.2 j s' (hsother j s' hs' hj)
      exact ⟨hal, fun src hsrc => (hok src hsrc).trans (hdx src hsrc).1⟩

theorem invar_byzantine {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce) (qy : Option (Query A.Result))
    (h1 : ¬ (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False))
    (h2 : InvarHelper A st)
    (hva : VouchedAuthentic st)
    (hsub : ZeroExtensionRanks.Sub (rDir st) (nDir st)) :
    let st' := nextState A pcall0 cparams crypto codec st tr qy
    InvarHelper A st' ∧
    (∀ cv ∈ st'.extra.second.a.first.logReqs, AuthenticCV st cv) ∧
    DoneExtends st.nodes.length
      (AbstractReplica.LogState.logged (T := A.toServiceType) st.extra.second.a.first)
      (AbstractReplica.LogState.logged (T := A.toServiceType) st'.extra.second.a.first) ∧
    interpretParams st' = interpretParams st ∧
    st'.nodes = st.nodes ∧ VouchedAuthentic st' := by
  intro st'
  obtain ⟨hauth, hdone, hnodes⟩ := h2
  have key : (∀ cv ∈ st'.extra.second.a.first.logReqs,
        cv ∈ st.extra.second.a.first.logReqs ∨ AuthenticCV st cv) ∧
      (∃ ops : List ClientValueCodec.ClientValue,
        (∀ cv ∈ ops, cv ∈ st'.extra.second.a.first.logReqs) ∧
        AbstractReplica.LogState.logged (T := A.toServiceType) st'.extra.second.a.first =
          ops.foldl (ReplicaAPI.applyCV A st.extra.second.a.second.params.dir.dir (lsIssuers st))
            (AbstractReplica.LogState.logged (T := A.toServiceType)
              st.extra.second.a.first)) ∧
      st'.extra.second.a.first.params = st.extra.second.a.first.params ∧
      st'.extra.second.a.second.params = st.extra.second.a.second.params ∧
      st'.nodes = st.nodes ∧
      st'.extra.second.a.first.vouchedReqs ⊆
        st.extra.second.a.first.vouchedReqs := by
    rcases tr with ⟨base, abs⟩
    rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
    · obtain ⟨e1, e2, e4, e5, -, -, e8⟩ := child_step_global A pcall0
        cparams crypto codec st ⟨.global g, abs⟩ qy trivial
      simp only [Prod.mk.injEq] at e2
      obtain ⟨e2a, e2b, e2c⟩ := e2
      refine ⟨fun cv hcv => Or.inl ?_, ⟨[], fun _ h => (List.not_mem_nil h).elim, ?_⟩,
        e4, e5, e1, e8⟩
      · simp only [st'] at hcv; rw [e2c] at hcv; exact hcv
      · show AbstractReplica.LogState.logged (T := A.toServiceType)
          (nextState A pcall0 cparams crypto codec st ⟨.global g, abs⟩ qy).extra.second.a.first
          = _
        simp only [AbstractReplica.LogState.logged, e2a, e2b]
        rfl
    · obtain ⟨-, b2, b3, b5, b6, b7, b8, -, -⟩ := byzantine_local A pcall0
        cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy h1 hva hsub
      exact ⟨b2, b3, b5, b6, b7, b8⟩
  obtain ⟨hR2, hops, hpv, hpc, hn, hvv⟩ := key
  obtain ⟨ha', hd', hdx⟩ := stack_stepOk A st _ _ _ _ hR2 hops hauth hdone
  have hsn : (sSt st').nodes = (sSt st).nodes := by
    obtain ⟨-, -, hnd, hrd, -, -⟩ :=
      nextState_zdirs A pcall0 cparams crypto codec st tr qy
    rw [sSt_nodes, sSt_nodes, hnd, hrd, hn]
  have hgrow : IssuedGrows st st' := by
    refine ⟨by rw [hn], fun i _ => by rw [hn], fun i hi hi' => ?_⟩
    have e : st'.nodes[i]!.get hi' = st.nodes[i]!.get hi.2 :=
      option_get_congr (by rw [hn]) hi' hi.2
    rw [e]; simp
  refine ⟨⟨fun cv hcv => authenticCV_grows st st' _ hgrow (ha' cv hcv),
    ⟨by rw [hn]; exact hd'.1, fun i hi => ?_⟩, ?_, ?_⟩, ha', hdx,
    interpretParams_eq st st' (by rw [hn]) hpv hpc, hn,
    fun cv hcv => (authenticCV_nodes st st' _ hn).mpr (hva cv (hvv hcv))⟩
  · have hi0 : i < st.nodes.length ∧ st.nodes[i]!.isSome = true := by
      rw [← hn]; exact hi
    have e : st'.nodes[i]!.get hi.2 = st.nodes[i]!.get hi0.2 :=
      option_get_congr (by rw [hn]) hi.2 hi0.2
    rw [e]; exact hd'.2 i hi0
  · intro i hi
    have hi0 : i < st.nodes.length ∧
        st.nodes[i]!.isSome = true := by rw [← hn]; exact hi
    have hdec := hnodes.1 i hi0
    simp only [hn] at hdec ⊢
    exact hdec
  · intro j s hs
    rw [hsn] at hs
    obtain ⟨hal, hok⟩ := hnodes.2 j s hs
    show st'.extra.second.a.first.params.allotment =
        st'.extra.second.a.second.params.allotment ∧
      ∀ src, src < st'.nodes.length →
        s.frontier src ≤ (st'.extra.second.a.first.done[src]!).length
    rw [hn, hpc, hpv]
    exact ⟨hal, fun src hsrc => (hok src hsrc).trans (hdx src hsrc).1⟩

theorem nextState_params {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce) (qy : Option (Query A.Result)) :
    let st' := nextState A pcall0 cparams crypto codec st tr qy
    st'.extra.second.a.first.params = st.extra.second.a.first.params ∧
    st'.extra.second.a.second.params = st.extra.second.a.second.params ∧
    st'.nodes.length = st.nodes.length ∧
    (∀ i : Nat, i < st.nodes.length → st'.nodes[i]!.isSome =
        st.nodes[i]!.isSome) := by
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · obtain ⟨e1, -, e4, e5, -⟩ := child_step_global A pcall0 cparams
      crypto codec st ⟨.global g, abs⟩ qy trivial
    exact ⟨e4, e5, by rw [e1], fun i _ => by rw [e1]⟩
  · have hx := nextState_zextra_local A pcall0 cparams crypto codec st dest ctx l
      abs qy
    obtain ⟨hlen, hn⟩ := nextState_nodes A pcall0 cparams crypto codec st dest
      ctx l abs qy
    intro st'
    refine ⟨?_, ?_, hlen, fun i hi => by rw [hn i hi, Option.isSome_map]⟩
    · simp only [st']
      rw [hx]
      unfold ZeroExtensionSpec.extra'
      split <;> rfl
    · simp only [st']
      rw [hx]
      unfold ZeroExtensionSpec.extra'
      split <;> rfl

theorem paramsFit_nextState {LM P1 P3 P5 Nonce : Type}
    (A : ReplicationServiceAPI.App) (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (aparams : List (Option (RSMImplementation.ImplParameters A.Machine)))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce) (qy : Option (Query A.Result))
    (h : ParamsFit aparams st) :
    ParamsFit aparams (nextState A pcall0 cparams crypto codec st tr qy) := by
  obtain ⟨e1, e2, e3, e4⟩ :=
    nextState_params A pcall0 cparams crypto codec st tr qy
  obtain ⟨-, -, -, hr, -, -⟩ :=
    nextState_zdirs A pcall0 cparams crypto codec st tr qy
  generalize nextState A pcall0 cparams crypto codec st tr qy = st'
    at e1 e2 e3 e4 hr ⊢
  unfold ParamsFit
  rw [e1, e2, e3, hr]
  intro i n' hn'
  have hl : i < st.nodes.length := e3 ▸ hn'.lt
  have hs : st.nodes[i]!.isSome = true := by rw [← e4 i hl]; exact hn'.isSome
  exact h i _ (honestNode_of_guard ⟨hl, hs⟩)

theorem fe_unseal_kept {Private Nonce : Type}
    (pcall : AbstractFrontend.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : AbstractFrontend.State Private)
    (tr : AbstractFrontend.Transition Private Nonce)
    (p : ProtocolDefinitions.ViewProof)
    (h : (pcall.unseal_ st.extra.priv p).isSome = true) :
    pcall.unseal_ (AbstractFrontend.nextBase pcall crypto st tr).priv p =
      pcall.unseal_ st.extra.priv p := by
  unfold AbstractFrontend.nextBase
  split
  · rfl
  · split
    · rfl
    · dsimp only
      split
      · next hm => exact (hm p h).symm
      · rfl

theorem cCtx_checkRequest {LM P1 P3 P5 Nonce : Type} (A : ReplicationServiceAPI.App)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (id : NodeID) (ctx : ReplicationServiceAPI.Context A.Operation)
    (l : EnumeratedNetwork.LocalTransition Nonce) (abs : ExtraTransition P1 P3 P5)
    (q : Query A.Result) {q2 : ReplicaAPI.Query}
    (hq2 : q.second = some q2) :
    cCtx A.opcodec crypto codec ⟨.local_ id ctx l, abs⟩ q =
      RSMImplementation.contextHelperS A.opcodec codec
        (EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l))
        ⟨q.first, q2⟩ ctx := by
  show RSMImplementation.contextHelper A.opcodec codec _ q ctx = _
  unfold RSMImplementation.contextHelper
  rw [hq2]

theorem vouchedChecks_step {LM P1 P3 P5 Nonce : Type}
    (A : ReplicationServiceAPI.App) (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce) (qy : Option (Query A.Result))
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce) A).Qyp
        crypto codec pcall0) st tr.base qy)
    (hva : VouchedAuthentic st) (hvc : VouchedChecks pcall0 codec st)
    (hz : ZShape crypto st) :
    VouchedChecks pcall0 codec (nextState A pcall0 cparams crypto codec st tr qy)
    := by
  obtain ⟨hv1, hv2⟩ := hvc
  have hmono : ∀ (st' : State P1 P3 P5 A.Machine A.Result),
      (∀ p, ((fepCall pcall0 codec).unseal_ st.extra.first.priv p).isSome =
        true → (fepCall pcall0 codec).unseal_ st'.extra.first.priv p =
          (fepCall pcall0 codec).unseal_ st.extra.first.priv p) →
      (∀ p v, (p, v) ∈ st'.extra.second.a.first.vouched →
        (p, v) ∈ st.extra.second.a.first.vouched ∨
          (fepCall pcall0 codec).unseal_ st.extra.first.priv p = some v) →
      (∀ cv ∈ st'.extra.second.a.first.vouchedReqs,
        cv ∈ st.extra.second.a.first.vouchedReqs ∨ ∃ p,
          (fepCall pcall0 codec).unseal_ st.extra.first.priv p =
            some (ClientValueCodec.encode cv)) →
      VouchedChecks pcall0 codec st' := by
    intro st' hm h1 h2
    refine ⟨fun p v hpv => ?_, fun cv hcv => ?_⟩
    · have hu : (fepCall pcall0 codec).unseal_ st.extra.first.priv p = some v := by
        rcases h1 p v hpv with h | h
        · exact hv1 p v h
        · exact h
      rw [hm p (by rw [hu]; rfl), hu]
    · obtain ⟨p, hp⟩ : ∃ p, (fepCall pcall0 codec).unseal_ st.extra.first.priv p =
          some (ClientValueCodec.encode cv) := by
        rcases h2 cv hcv with h | h
        · exact hv2 cv h
        · exact h
      exact ⟨p, by rw [hm p (by rw [hp]; rfl), hp]⟩
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨id, ctx, l⟩
  · obtain ⟨-, -, -, -, e6, e7, e8⟩ := child_step_global A pcall0 cparams
      crypto codec st ⟨.global g, abs⟩ qy trivial
    apply hmono
    · intro p _; rw [e6]
    · intro p v hpv; exact Or.inl (e7 hpv)
    · intro cv hcv; exact Or.inl (e8 hcv)
  obtain ⟨hsub, -, hs⟩ := hz
  by_cases h1 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true
  · have hq : qy.isSome = true := h2.1.mp h1
    obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hq
    have hqv := h2.2 q rfl
    have hqf := query_parts_fe A pcall0 crypto codec st id
      (EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l)) q hqv h1
    have hchk : ∀ p, q.first.checkRequest p () =
        (fepCall pcall0 codec).unseal_ st.extra.first.priv p := hqf.2.2.1
    obtain ⟨-, -, -, hstk, -, -⟩ := child_step_local A pcall0 cparams
      crypto codec st ⟨.local_ id ctx l, abs⟩ (some q) trivial hsub
    simp only at hstk
    obtain ⟨hfe, -⟩ := child_step_local_fe A pcall0 cparams crypto codec st
      ⟨.local_ id ctx l, abs⟩ (some q) trivial
    have hkept : ∀ p, ((fepCall pcall0 codec).unseal_ st.extra.first.priv p).isSome =
        true → (fepCall pcall0 codec).unseal_
          (nextState A pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩
            (some q)).extra.first.priv p =
          (fepCall pcall0 codec).unseal_ st.extra.first.priv p := by
      intro p hp
      rw [hfe]
      exact fe_unseal_kept _ _ _ _ p hp
    rcases hv : toM st id with _ | i
    ·
      obtain ⟨hse, -⟩ := hstk.2 hv
      have hse' : (nextState A pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩ (some q)).extra.second.a = st.extra.second.a := hse
      apply hmono _ hkept
      · intro p v hpv
        left
        rw [hse'] at hpv; exact hpv
      · intro cv hcv
        left
        rw [hse'] at hcv; exact hcv
    · obtain ⟨q2, s, hq2, -, hsi, -⟩ := query_parts A pcall0 cparams crypto
        codec st id (EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l)) q
        hqv hs (honestNode_of_guard h1) hv
      obtain ⟨hv1, -⟩ := hstk.1 i hv
      have hv1' : (nextState A pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩ (some q)).extra.second.a = _ := hv1
      have hlab := child_labels A pcall0 cparams crypto codec st
        ⟨.local_ id ctx l, abs⟩ (some q) trivial h1 rfl hs
      simp only at hlab
      have hltr := hlab.1 i hv s hsi
      have hCtx := cCtx_checkRequest A crypto codec id ctx l abs q hq2
      have hlh : ∃ node, HonestNode (lSt st).nodes i node :=
        ⟨AbstractReplica.toLS s, (nodes_honest st).2.1 i s hsi⟩
      apply hmono _ hkept
      · intro p v hpv
        have hpv' : (p, v) ∈ AbstractReplicatedLogService.nextVouched (lSt st)
            (lTr A pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩ (some q)) := by
          rw [hv1'] at hpv
          exact (congrArg ((p, v) ∈ ·) (AbstractReplica.nextVouched_eq
            (AbstractProtocol2Sum.codec2 codec) (sSt st)
            (pTr A pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩ (some q)))).mp hpv
        rcases nextVouched_sub _ _ _ hpv' with h | h
        · exact Or.inl h
        · right
          simp only [AbstractReplicatedLogService.checkedAt, hltr, hlh,
            ↓reduceIte, Set.mem_ofPred_eq] at h
          rw [hCtx] at h
          rw [← hchk]; exact h
      · intro cv hcv
        have hcv' : cv ∈ AbstractReplica.nextVouchedReqs
            (AbstractProtocol2OptionalBroadcast.codec2 codec) (sSt st)
            (pTr A pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩ (some q)) := by
          rw [hv1'] at hcv; exact hcv
        rcases AbstractReplica.nextVouchedReqs_sub _ _ _ _ hcv' with h | h
        · exact Or.inl h
        · right
          have h' : cv ∈ AbstractReplica.checkedReqsAt (lSt st)
              (lTr A pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩ (some q)) := h
          simp only [AbstractReplica.checkedReqsAt, hltr, hlh,
            ↓reduceIte, Set.mem_ofPred_eq] at h'
          rw [hCtx] at h'
          obtain ⟨p, hp⟩ := h'
          exact ⟨p, by rw [← hchk]; exact hp⟩
  · obtain ⟨-, -, -, -, -, -, hvv, hvd, hpriv⟩ := byzantine_local A pcall0
      cparams crypto codec st ⟨.local_ id ctx l, abs⟩ qy h1 hva hsub
    apply hmono
    · intro p _
      exact congrArg (fun x => (fepCall pcall0 codec).unseal_ x p) hpriv
    · intro p v hpv; exact Or.inl (hvd hpv)
    · intro cv hcv; exact Or.inl (hvv hcv)

theorem fe_params_step {LM P1 P3 P5 Nonce : Type}
    (A : ReplicationServiceAPI.App) (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce) (qy : Option (Query A.Result)) :
    (nextState A pcall0 cparams crypto codec st tr qy).extra.first.params =
      st.extra.first.params := by
  rcases tr with ⟨⟨g⟩ | ⟨dest, ctx, l⟩, abs⟩
  · rw [(child_step_global A pcall0 cparams crypto codec st ⟨.global g, abs⟩ qy
      trivial).2.2.2.2.1]
  · rw [(child_step_local_fe A pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ qy trivial).1]
    unfold AbstractFrontend.nextBase
    split
    · rfl
    · split <;> rfl

theorem sSt_isSome_next {LM P1 P3 P5 Nonce : Type}
    (A : ReplicationServiceAPI.App) (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce) (qy : Option (Query A.Result)) :
    (sSt (nextState A pcall0 cparams crypto codec st tr qy)).nodes.map
        Option.isSome = (sSt st).nodes.map Option.isSome := by
  obtain ⟨-, -, hn, hr, -, -⟩ :=
    nextState_zdirs A pcall0 cparams crypto codec st tr qy
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_map, List.getElem?_map, sSt_nodes, sSt_nodes,
    ZeroExtensionSpec.projSeats_getElem?, ZeroExtensionSpec.projSeats_getElem?,
    hn, hr]
  split_ifs with hj
  · rcases tr with ⟨base, abs⟩
    rcases base with g | ⟨dest, ctx, l⟩
    · have e : (nextState A pcall0 cparams crypto codec st ⟨.global g, abs⟩
          qy).nodes = st.nodes := by
        simp only [nextState, ProofBuilder.next]
        split_ifs
        · rfl
        · rcases g <;> simp [rTr, ProofBuilder.restrictTransition]
      rw [e]
    · rw [nextState_seats_local]
      rcases (AbstractProtocol2OptionalBroadcast.nodes2 st.nodes)[
          ZeroExtensionRanks.toFull (nDir st) (rDir st) j]? with _ | _ | s0
      · rfl
      · rfl
      · rcases s0 with n | _
        · simp only [Option.map_some]
          obtain ⟨n', hn'⟩ : ∃ n', ZeroExtensionSpec.node'
              (stackSpec (LM := LM) (P1 := P1) (P3 := P3) (Nonce := Nonce) A) crypto
              (AbstractProtocol2OptionalBroadcast.codec2 codec) pcall0.second
              (AbstractProtocol2OptionalBroadcast.state2 st)
              (zTr A pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy)
              (ZeroExtensionRanks.toFull (nDir st) (rDir st) j) (.member n) =
              .member n' := by
            simp only [ZeroExtensionSpec.node']
            split
            · exact ⟨_, rfl⟩
            · split <;> exact ⟨_, rfl⟩
          rw [hn']
          rfl
        · rfl
  · rfl

theorem honestSuper_step {LM P1 P3 P5 Nonce : Type}
    (A : ReplicationServiceAPI.App) (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce) (qy : Option (Query A.Result))
    (h : HonestSuper st) :
    HonestSuper (nextState A pcall0 cparams crypto codec st tr qy) := by
  have hm := sSt_isSome_next A pcall0 cparams crypto codec st tr qy
  obtain ⟨-, -, hlen, -⟩ :=
    nextState_params A pcall0 cparams crypto codec st tr qy
  obtain ⟨-, -, -, hr, htm, -⟩ :=
    nextState_zdirs A pcall0 cparams crypto codec st tr qy
  unfold HonestSuper
  rw [hm, hr, hlen, htm]
  refine ⟨h.1, ?_⟩
  unfold repsOf
  rw [fe_params_step A pcall0 cparams crypto codec st tr qy]
  exact h.2

theorem ls_context_step {LM P1 P3 P5 Nonce : Type}
    (A : ReplicationServiceAPI.App) (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce) (qy : Option (Query A.Result))
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce) A).Qyp
        crypto codec pcall0) st tr.base qy)
    (hvc : VouchedChecks pcall0 codec st) (hs : Seated st) :
    AbstractReplicatedLogService.ContextStep (lSt st)
      (lTr A pcall0 cparams crypto codec st tr qy) := by
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨id, ctx, l⟩
  · simp only [AbstractReplicatedLogService.ContextStep, lTr,
      AbstractReplica.lsTr, AbstractReplica.lsBase, pTr,
      ZeroExtensionSpec.projAtr, ZeroExtensionSpec.projBase, zTr, rTr,
      ProofBuilder.restrictTransition,
      AbstractProtocol2OptionalBroadcast.transition2,
      AbstractProtocol2OptionalBroadcast.wrapTransition,
      AbstractProtocol2OptionalBroadcast.lockstep2]
  rcases hv : toM st id with _ | i
  · simp only [AbstractReplicatedLogService.ContextStep,
      (child_dest_nonmember A pcall0 cparams crypto codec st id ctx l abs qy hv)]
  by_cases h1 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true
  · have hq : qy.isSome = true := h2.1.mp h1
    obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hq
    have hqv := h2.2 q rfl
    have hqf := query_parts_fe A pcall0 crypto codec st id
      (EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l)) q hqv h1
    obtain ⟨-, hIV, hchk, ⟨hR1, hR2⟩, hUA, hRK, -⟩ := hqf
    obtain ⟨q2, s, hq2, -, hsi, -⟩ := query_parts A pcall0 cparams crypto codec
      st id (EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l)) q hqv hs
      (honestNode_of_guard h1) hv
    have hlab := child_labels A pcall0 cparams crypto codec st
      ⟨.local_ id ctx l, abs⟩ (some q) trivial h1 rfl hs
    simp only at hlab
    have hltr := hlab.1 i hv s hsi
    rw [hltr]
    simp only [AbstractReplicatedLogService.ContextStep]
    rw [cCtx_checkRequest A crypto codec id ctx l abs q hq2]
    simp only [RSMImplementation.contextHelperS, AbstractReplica.lsCtxOf]
    intro _
    refine ⟨⟨fun p v hpv => ?_, fun x hx => ?_, fun p c hc => ?_,
      fun p v hpv => ?_, fun c hc hok => ?_, fun p v hpv => ?_⟩, ?_⟩
    · rw [hchk]; exact hvc.1 p v hpv
    · exact absurd hx (Set.notMem_empty x)
    · obtain ⟨a, b, c'⟩ := hR1 p c hc
      exact ⟨a, b, by rw [hchk]; exact c'⟩
    · rw [hchk] at hpv; exact hR2 p v hpv
    · cases l with
      | message created src msg presigs =>
        have hreq := hIV.2.1 c hc hok
        have hk := hRK id _ _ (by rw [hreq]; rfl)
        rw [hreq] at hk
        simp only [Option.get!_some] at hk
        exact ⟨by rw [hchk]; exact hk.2.2, hk.1⟩
      | interrupt =>
        have : q.first.ingress () = none := hIV
        rw [this] at hc; cases hc
      | timeout t =>
        have : q.first.ingress () = none := hIV
        rw [this] at hc; cases hc
    · rw [hchk] at hpv; exact (hUA p v hpv).1
    · cases l with
      | message created src msg presigs =>
        simp only [ZeroExtensionSpec.projLocal]
        by_cases hm : IsLSMsg codec msg
        · rw [relabel_keep _ _ hm]
          simp only
          rcases hc : q.first.ingress () with _ | c
          · rfl
          · exfalso
            have hd := hIV.1 c hc
            simp only [IsLSMsg] at hm
            simp only [feCodec, AbstractProtocol2OptionalBroadcast.codec1,
              AbstractProtocol2OptionalBroadcast.decode1, SumCodec2.decode1] at hd
            revert hm hd
            rcases codec.dec msg with _ | (y | (y | y)) <;> simp
        · rw [relabel_drop _ _ _ _ _ hm]; trivial
      | interrupt =>
        simp only [ZeroExtensionSpec.projLocal]; rw [relabel_interrupt]; trivial
      | timeout t =>
        simp only [ZeroExtensionSpec.projLocal]; rw [relabel_timeout]; trivial
  · obtain ⟨C, L, hb⟩ := child_dest_member A pcall0 cparams crypto codec st
      id ctx l abs qy hv
    simp only [AbstractReplicatedLogService.ContextStep, hb]
    intro hh
    exfalso
    rw [honestNode_iff_guard] at hh
    exact lSt_not_honest st hv h1 hh

theorem reqs_context_step {LM P1 P3 P5 Nonce : Type}
    (A : ReplicationServiceAPI.App) (pcall0 : PrePrivateCall LM P1 P5)
    (cparams : List (Option (Parameters2 A.Machine)))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 P5 A.Machine A.Result)
    (tr : Transition P1 P3 P5 A.Operation Nonce) (qy : Option (Query A.Result))
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (LM := LM) (P1 := P1) (P3 := P3) (P5 := P5) (Nonce := Nonce) A).Qyp
        crypto codec pcall0) st tr.base qy)
    (hvc : VouchedChecks pcall0 codec st) (hs : Seated st) :
    AbstractReplica.ReqsContext (lSt st) (lTr A pcall0 cparams crypto codec st tr qy)
      (sSt st).extra.first.vouchedReqs := by
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨id, ctx, l⟩
  · simp only [AbstractReplica.ReqsContext, lTr,
      AbstractReplica.lsTr, AbstractReplica.lsBase, pTr,
      ZeroExtensionSpec.projAtr, ZeroExtensionSpec.projBase, zTr, rTr,
      ProofBuilder.restrictTransition,
      AbstractProtocol2OptionalBroadcast.transition2,
      AbstractProtocol2OptionalBroadcast.wrapTransition,
      AbstractProtocol2OptionalBroadcast.lockstep2]
  rcases hv : toM st id with _ | i
  · simp only [AbstractReplica.ReqsContext,
      (child_dest_nonmember A pcall0 cparams crypto codec st id ctx l abs qy hv)]
  by_cases h1 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true
  · have hq : qy.isSome = true := h2.1.mp h1
    obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hq
    have hqv := h2.2 q rfl
    have hqf := query_parts_fe A pcall0 crypto codec st id
      (EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l)) q hqv h1
    obtain ⟨-, -, hchk, -, hUA, -⟩ := hqf
    obtain ⟨q2, s, hq2, -, hsi, -⟩ := query_parts A pcall0 cparams crypto codec
      st id (EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l)) q hqv hs
      (honestNode_of_guard h1) hv
    have hlab := child_labels A pcall0 cparams crypto codec st
      ⟨.local_ id ctx l, abs⟩ (some q) trivial h1 rfl hs
    simp only at hlab
    have hltr := hlab.1 i hv s hsi
    rw [hltr]
    simp only [AbstractReplica.ReqsContext]
    rw [cCtx_checkRequest A crypto codec id ctx l abs q hq2]
    simp only [RSMImplementation.contextHelperS, AbstractReplica.lsCtxOf]
    intro _
    refine ⟨fun cv hcv => ?_, fun p v hpv => ?_⟩
    · obtain ⟨p, hp⟩ := hvc.2 cv hcv
      exact ⟨p, by rw [hchk]; exact hp⟩
    · rw [hchk] at hpv; exact (hUA p v hpv).2.1
  · obtain ⟨C, L, hb⟩ := child_dest_member A pcall0 cparams crypto codec st
      id ctx l abs qy hv
    simp only [AbstractReplica.ReqsContext, hb]
    intro hh
    exfalso
    rw [honestNode_iff_guard] at hh
    exact lSt_not_honest st hv h1 hh

end ReplicationServiceRestriction
