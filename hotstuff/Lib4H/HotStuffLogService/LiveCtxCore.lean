import Lib4H.HotStuffLogService.LivePreX

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace LiveCtxCore

open LiveClosedLS

variable {M CS P1 P2 Nonce : Type}

def CurEntered (st : State P1 P2) : Prop := LiveGap.CurEnteredFrom st 0

def AnyEntered (st : State P1 P2) : Prop :=
  ∃ u, AbstractChain.SomeEntered (chainSt st).nodes u

def LockLearned (st : State P1 P2) : Prop :=
  ∀ id node, HonestNode st.nodes id node → ∀ l, node.first.second.lockedQC = some l →
    ((node.first.first.views l.1.view).locked).isSome = true ∨
    ((node.first.first.views l.1.view).commit).isSome = true

def LockSomeEntered (st : State P1 P2) : Prop :=
  ∀ id (node : AbstractChain.Node) v, HonestNode (chainSt st).nodes id node →
    (((node.views v).locked).isSome = true ∨ ((node.views v).commit).isSome = true) →
    AbstractChain.SomeEntered (chainSt st).nodes v

def SendCoversLock (st : State P1 P2) : Prop :=
  ∀ u v pf p, (∀ u', u < u' → ¬ AbstractChain.SomeEntered (chainSt st).nodes u') →
    (chainSt st).extra.send u = some (v, some pf) →
    HotStuffBlock.decodeProposal pf = some p →
    ∀ id (node : AbstractChain.Node) w, HonestNode (chainSt st).nodes id node → w < u →
    (((node.views w).locked).isSome = true ∨ ((node.views w).commit).isSome = true) →
    ∃ h, p.highQC = some h ∧ w ≤ h.view

theorem ctx_reads (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (hq : LiveRef.StepQueryValid pcall0 crypto codec st tr qy)
    {d : NodeID} {c : ChainAPI.Context} {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : (JoinStep.chainTr wf crypto codec st tr qy).base = .local_ d c l)
    {node : AbstractChain.Node} (hn : HonestNode (chainSt st).nodes d node) :
    ∃ N, HonestNode st.nodes d N ∧ N.first.first = node ∧
      c.failures () = N.first.second.curView - N.first.second.commitEntries ∧
      c.curView () = N.first.second.curView ∧
      c.lockedQC () = N.first.second.lockedQC.map (·.1) := by
  obtain ⟨N1, hN1, rfl⟩ := honest_of_nodes1 hn
  obtain ⟨N, hN, rfl⟩ := honest_of_nodes1 hN1
  obtain ⟨q, trctx, l0, rfl, htb, hc, -, hch, -⟩ :=
    JoinStep.chainCtx_at wf pcall0 crypto codec st tr qy hq.1 hb hN
  subst hc
  refine ⟨N, hN, rfl, ?_, ?_, ?_⟩
  · exact hch.2.2.2.2.2.2.2.2.2
  · exact hch.1
  · exact hch.2.2.2.1

theorem failures_le_cur (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (hq : LiveRef.StepQueryValid pcall0 crypto codec st tr qy)
    {d : NodeID} {c : ChainAPI.Context} {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : (JoinStep.chainTr wf crypto codec st tr qy).base = .local_ d c l)
    {node : AbstractChain.Node} (hn : HonestNode (chainSt st).nodes d node) :
    c.failures () ≤ c.curView () := by
  obtain ⟨N, -, -, hf, hc, -⟩ := ctx_reads wf pcall0 crypto codec st tr qy hq hb hn
  rw [hf, hc]
  exact Nat.sub_le _ _

theorem curReached_of (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (hq : LiveRef.StepQueryValid pcall0 crypto codec st tr qy)
    (hce : CurEntered st) (hany : AnyEntered st)
    {d : NodeID} {c : ChainAPI.Context} {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : (JoinStep.chainTr wf crypto codec st tr qy).base = .local_ d c l)
    {node : AbstractChain.Node} (hn : HonestNode (chainSt st).nodes d node) :
    AbstractChain.CurReached (chainSt st) c.toReads := by
  obtain ⟨N, hN, -, -, hc, -⟩ := ctx_reads wf pcall0 crypto codec st tr qy hq hb hn
  show ∃ u, c.curView () ≤ u ∧ _
  rw [hc]
  rcases Nat.eq_zero_or_pos N.first.second.curView with h0 | hpos
  · obtain ⟨u, hu⟩ := hany
    exact ⟨u, by rw [h0]; exact Nat.zero_le u, hu⟩
  · obtain ⟨u', hu, he⟩ := hce d N hN hpos
    exact ⟨u', hu, d, N.first.first, honest_nodes1 (honest_nodes1 hN), he⟩

theorem lockReal_of (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (hq : LiveRef.StepQueryValid pcall0 crypto codec st tr qy)
    (hL : LockLearned st)
    {d : NodeID} {c : ChainAPI.Context} {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : (JoinStep.chainTr wf crypto codec st tr qy).base = .local_ d c l)
    {node : AbstractChain.Node} (hn : HonestNode (chainSt st).nodes d node) :
    AbstractChain.LockReal node c.toReads := by
  obtain ⟨N, hN, rfl, -, -, hl⟩ := ctx_reads wf pcall0 crypto codec st tr qy hq hb hn
  intro lv hlv
  have h1 : c.lockedQC () = some lv := hlv
  rw [hl] at h1
  obtain ⟨lq, hlq, rfl⟩ := Option.map_eq_some_iff.mp h1
  exact hL d N hN lq hlq

theorem mayVoteSend_of (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (hq : LiveRef.StepQueryValid pcall0 crypto codec st tr qy)
    (hL : LockLearned st) (hE : LockSomeEntered st) (hS : SendCoversLock st)
    {d : NodeID} {c : ChainAPI.Context} {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : (JoinStep.chainTr wf crypto codec st tr qy).base = .local_ d c l)
    {node : AbstractChain.Node} (hn : HonestNode (chainSt st).nodes d node) :
    AbstractChain.MayVoteSend (chainSt st) node c.toReads := by
  obtain ⟨N, hN, rfl, -, -, hl⟩ := ctx_reads wf pcall0 crypto codec st tr qy hq hb hn
  intro u v pf p _hcu habove hsend hdec _hvot hlk hcm
  have hl' : c.toReads.lockedQC () = N.first.second.lockedQC.map (·.1) := hl
  rw [hl']
  cases hq' : N.first.second.lockedQC with
  | none => rfl
  | some lq =>
    have hlc := hL d N hN lq hq'
    rcases Nat.lt_trichotomy lq.1.view u with hlt | heq | hgt
    · obtain ⟨h, hh, hle⟩ := hS u v pf p habove hsend hdec d _ _ hn hlt hlc
      rw [hh]
      exact decide_eq_true hle
    · exfalso
      rw [heq] at hlc
      rcases hlc with h | h
      · rw [Option.isNone_iff_eq_none.mp hlk] at h
        exact absurd h (by decide)
      · rw [Option.isNone_iff_eq_none.mp hcm] at h
        exact absurd h (by decide)
    · exact absurd (hE d _ _ hn hlc) (habove _ hgt)

theorem liveStepCore_holds (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (hq : LiveRef.StepQueryValid pcall0 crypto codec st tr qy)
    (hce : CurEntered st) (hany : AnyEntered st) (hL : LockLearned st)
    (hE : LockSomeEntered st) (hS : SendCoversLock st) :
    LiveStepCore (chainSt st) (JoinStep.chainTr wf crypto codec st tr qy) := by
  unfold LiveStepCore
  cases hbase : (JoinStep.chainTr wf crypto codec st tr qy).base with
  | global _ => trivial
  | local_ d c l =>
    intro node hn
    exact ⟨failures_le_cur wf pcall0 crypto codec st tr qy hq hbase hn,
      curReached_of wf pcall0 crypto codec st tr qy hq hce hany hbase hn,
      lockReal_of wf pcall0 crypto codec st tr qy hq hL hbase hn,
      mayVoteSend_of wf pcall0 crypto codec st tr qy hq hL hE hS hbase hn⟩

theorem liveStepCore_of_vpre (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (h src : NodeID) (hp : VPreX wf pcall0 crypto codec st tr qy h src)
    (hce : CurEntered st) (hany : AnyEntered st) (hL : LockLearned st)
    (hE : LockSomeEntered st) (hS : SendCoversLock st) :
    LiveStepCore (chainSt st) (JoinStep.chainTr wf crypto codec st tr qy) :=
  liveStepCore_holds wf pcall0 crypto codec st tr qy hp.2.1 hce hany hL hE hS

theorem curEntered_init {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) : CurEntered st := by
  intro id n hn hlt
  rw [(node_init hi hn).2.1] at hlt
  exact absurd hlt (by simp [AbstractChainState.initNode])

theorem lockLearned_init {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) : LockLearned st := by
  intro id n hn l hl
  rw [(node_init hi hn).2.1] at hl
  simp [AbstractChainState.initNode] at hl

def CurEnteredStep (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) : Prop :=
  ∀ (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) id (node : Node),
    LiveRef.InvarLive wf pcall0 crypto codec st → LiveRef.StepQueryValid pcall0 crypto codec st tr qy →
    HonestNode st.nodes id node →
    (0 < node.first.second.curView → ∃ u', node.first.second.curView ≤ u' ∧
      ((node.first.first.views u').entry).isSome = true) →
    0 < (AbstractChainState.nextNode (csPC pcall0 codec) crypto (csSt st)
      (InvarCover.csTr wf crypto codec st tr qy) id node.first.second).curView →
    ∃ u', (AbstractChainState.nextNode (csPC pcall0 codec) crypto (csSt st)
      (InvarCover.csTr wf crypto codec st tr qy) id node.first.second).curView ≤ u' ∧
      (((AbstractChain.nextNode (chainPC pcall0 codec) crypto (chainSt st)
        (InvarCover.chainTr wf crypto codec st tr qy) id node.first.first).views u').entry).isSome
        = true

def LockLearnedStep (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) : Prop :=
  ∀ (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) id (node : Node),
    LiveRef.InvarLive wf pcall0 crypto codec st → LiveRef.StepQueryValid pcall0 crypto codec st tr qy →
    HonestNode st.nodes id node →
    (∀ l, node.first.second.lockedQC = some l →
      ((node.first.first.views l.1.view).locked).isSome = true ∨
      ((node.first.first.views l.1.view).commit).isSome = true) →
    ∀ l, (AbstractChainState.nextNode (csPC pcall0 codec) crypto (csSt st)
      (InvarCover.csTr wf crypto codec st tr qy) id node.first.second).lockedQC = some l →
    let n' := AbstractChain.nextNode (chainPC pcall0 codec) crypto (chainSt st)
      (InvarCover.chainTr wf crypto codec st tr qy) id node.first.first
    ((n'.views l.1.view).locked).isSome = true ∨ ((n'.views l.1.view).commit).isSome = true

theorem curEntered_next (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (hstep : CurEnteredStep wf pcall0 crypto codec)
    (hI : LiveRef.InvarLive wf pcall0 crypto codec st) (hq : LiveRef.StepQueryValid pcall0 crypto codec st tr qy)
    (h : CurEntered st) : CurEntered (nextState wf pcall0 crypto codec st tr qy) := by
  intro id node' hn' hpos
  obtain ⟨node, hn, e | ⟨e1, e2⟩⟩ :=
    InvarCover.nextState_honest wf pcall0 crypto codec st tr qy hn'
  · subst e; exact h id _ hn hpos
  · rw [e2] at hpos ⊢
    rw [e1]
    exact hstep st tr qy id node hI hq hn (h id node hn) hpos

theorem lockLearned_next (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (hstep : LockLearnedStep wf pcall0 crypto codec)
    (hI : LiveRef.InvarLive wf pcall0 crypto codec st) (hq : LiveRef.StepQueryValid pcall0 crypto codec st tr qy)
    (h : LockLearned st) : LockLearned (nextState wf pcall0 crypto codec st tr qy) := by
  intro id node' hn' l hl
  obtain ⟨node, hn, e | ⟨e1, e2⟩⟩ :=
    InvarCover.nextState_honest wf pcall0 crypto codec st tr qy hn'
  · subst e; exact h id _ hn l hl
  · rw [e2] at hl
    rw [e1]
    exact hstep st tr qy id node hI hq hn (h id node hn) l hl

end LiveCtxCore

end HotStuffLogServiceRestriction
