import Lib4H.HotStuffLogService.LiveCtxLinks
import Lib4H.HotStuffLogService.VotedStored

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace LiveCtxInv

open LiveClosedLS LiveCtxCore LiveCtxStep LiveCtxLinks VotedStored

variable {Nonce : Type}

def VNInv (vn : AbstractChain.ViewNode) : Prop :=
  (vn.accepted.isSome = true → vn.entry.isSome = true) ∧
  (vn.voted = true → vn.accepted.isSome = true)

section chain

variable {Pr : Type} (pcall : AbstractChain.PrivateCall Pr) (crypto : Cryptosystem Nonce)
  (S : AbstractChain.State Pr) (T : AbstractChain.Transition Pr Nonce)

theorem nvn_voted (time : Runtime.Time) (w : View) (vn : AbstractChain.ViewNode)
    (hV : vn.voted = true → vn.accepted.isSome = true) :
    (AbstractChain.nextViewNode pcall crypto S time T w vn).voted = true →
    (AbstractChain.nextViewNode pcall crypto S time T w vn).accepted.isSome = true := by
  rcases T with ⟨base, abs⟩
  rcases base with g | ⟨id, ctx, l⟩
  · exact hV
  · simp only [AbstractChain.nextViewNode]
    intro hv
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hv
    rcases hv with hv | ⟨-, hacc, -⟩
    · simp [hV hv]
    · exact hacc

theorem bind_pb (o : Option ViewProof) :
    (o.bind AbstractChain.proposalBlock).isSome =
      (o.bind fun p => (HotStuffBlock.decodeProposal p).map (·.entry)).isSome := by
  cases o <;> simp [AbstractChain.proposalBlock]

theorem accept_not_sees (priv : Pr) (id : NodeID) (ctx : ChainAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (w : View)
    (h : ((AbstractChain.acceptPay pcall priv ctx.toReads id
      (EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l)) w).bind
        fun p => (HotStuffBlock.decodeProposal p).map (·.entry)).isSome = true) :
    ¬ AbstractChain.SeesInterrupt pcall ctx l w := by
  cases l with
  | interrupt => simp [AbstractChain.acceptPay, EnumeratedNetwork.transitionEvent] at h
  | timeout t => simp [AbstractChain.acceptPay, EnumeratedNetwork.transitionEvent] at h
  | message c src msg ps =>
    by_cases hm : pcall.msgView msg = some w
    · simp [AbstractChain.SeesInterrupt, hm]
    · simp [AbstractChain.acceptPay, EnumeratedNetwork.transitionEvent, hm] at h

theorem nvn_accepted (time : Runtime.Time) (w : View) (vn : AbstractChain.ViewNode)
    (hA : vn.accepted.isSome = true → vn.entry.isSome = true) :
    (AbstractChain.nextViewNode pcall crypto S time T w vn).accepted.isSome = true →
    (AbstractChain.nextViewNode pcall crypto S time T w vn).entry.isSome = true := by
  intro hacc
  by_cases he : vn.entry.isSome = true
  · exact LiveCtxStep.nvn_entry_keep pcall crypto S T time w vn he
  have he' : vn.entry = none := by simpa using he
  have ha : vn.accepted = none := by
    cases h : vn.accepted with
    | none => rfl
    | some _ => exact absurd (hA (by simp [h])) he
  rcases T with ⟨base, abs⟩
  rcases base with g | ⟨id, ctx, l⟩
  · simp [AbstractChain.nextViewNode, ha] at hacc
  · have hns := accept_not_sees pcall crypto S.extra.priv id ctx l w
    simp only [AbstractChain.nextViewNode, AbstractChain.ownProposal, ha, he',
      Option.isSome_none] at hacc ⊢
    cases hi : ctx.interrupt () <;> simp only [hi, AbstractChain.interruptEntry] at hacc ⊢ <;>
      split_ifs at hacc ⊢ <;> simp_all [AbstractChain.EntryVoteStep, AbstractChain.ProposeSeen, bind_pb]
    all_goals
      rcases hp : AbstractChain.acceptPay pcall S.extra.priv ctx.toReads id
        (EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l)) w with _ | a <;>
        simp_all [AbstractChain.proposalBlock]

theorem nvn_lockcommit (time : Runtime.Time) (w : View) (vn : AbstractChain.ViewNode)
    (h : (AbstractChain.nextViewNode pcall crypto S time T w vn).locked.isSome = true ∨
      (AbstractChain.nextViewNode pcall crypto S time T w vn).commit.isSome = true) :
    (vn.locked.isSome = true ∨ vn.commit.isSome = true) ∨
      (S.extra.certified w).isSome = true ∨ S.extra.precommitted w = true := by
  rcases T with ⟨base, abs⟩
  rcases base with g | ⟨id, ctx, l⟩
  · exact Or.inl h
  · simp only [AbstractChain.nextViewNode] at h
    by_cases hp : AbstractChain.PrecommitStep pcall S.extra ctx.toReads vn id
        (EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l)) w
    · unfold AbstractChain.PrecommitStep at hp; exact Or.inr (Or.inr hp.2.2.2.1)
    by_cases hc : AbstractChain.CommitStep pcall S.extra ctx.toReads vn id
        (EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l)) w
    · unfold AbstractChain.CommitStep at hc
      obtain ⟨-, -, ⟨qc, -, hb, hs⟩, -⟩ := hc
      exact Or.inr (Or.inl (hb ▸ hs))
    · left; simpa [hp, hc] using h

theorem node_vninv (id : NodeID) (nd : AbstractChain.Node) (w : View) (h : VNInv (nd.views w)) :
    VNInv ((AbstractChain.nextNode pcall crypto S T id nd).views w) := by
  rcases LiveCtxStep.chain_view_cases pcall crypto S T id nd w with e | e <;> rw [e]
  · exact h
  · exact ⟨nvn_accepted pcall crypto S T _ w _ h.1, nvn_voted pcall crypto S T _ w _ h.2⟩

theorem node_lockcommit (id : NodeID) (nd : AbstractChain.Node) (w : View)
    (h : ((AbstractChain.nextNode pcall crypto S T id nd).views w).locked.isSome = true ∨
      ((AbstractChain.nextNode pcall crypto S T id nd).views w).commit.isSome = true) :
    ((nd.views w).locked.isSome = true ∨ (nd.views w).commit.isSome = true) ∨
      (S.extra.certified w).isSome = true ∨ S.extra.precommitted w = true := by
  rcases LiveCtxStep.chain_view_cases pcall crypto S T id nd w with e | e <;> rw [e] at h
  · exact Or.inl h
  · exact nvn_lockcommit pcall crypto S T _ w _ h

theorem nextBase_cert_keep (u : View) (b : AbstractChain.Block)
    (h : S.extra.certified u = some b) :
    (AbstractChain.nextBase pcall crypto S T).certified u = some b := by
  unfold AbstractChain.nextBase
  split
  · exact h
  · unfold ifHonest
    split
    · exact AbstractChain.nextExtra_certified_keep pcall crypto S T u b h
    · exact h

end chain

variable {M CS P1 P2 : Type}

def AccVoted (st : State P1 P2) : Prop :=
  ∀ id (node : AbstractChain.Node) v, HonestNode (chainSt st).nodes id node → VNInv (node.views v)

theorem votedEntered_of {st : State P1 P2} (h : AccVoted st) : VotedEntered st :=
  fun id node v hn hv => (h id node v hn).1 ((h id node v hn).2 hv)

theorem accVoted_init {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) : AccVoted st := by
  obtain ⟨⟨hnodes, _⟩, _, _⟩ := hi
  intro id node v hn
  rw [hnodes id node hn]
  simp [VNInv, AbstractChain.initNode, AbstractChain.initViewNode]

theorem accVoted_next (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (h : AccVoted st) :
    AccVoted (nextState wf pcall0 crypto codec st tr qy) := by
  intro id x' v hn
  obtain ⟨x, hx, rfl⟩ := honest_chain_bwd wf pcall0 crypto codec st tr qy hn
  exact node_vninv _ crypto _ _ id x v (h id x v hx)

theorem cert_grow (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (v : View) (h : ((chainSt st).extra.certified v).isSome = true) :
    ((chainSt (nextState wf pcall0 crypto codec st tr qy)).extra.certified v).isSome = true := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h
  rcases JoinStep.nextState_extra_cases wf pcall0 crypto codec st tr qy with e | ⟨e, -, -⟩
  · have : (chainSt (nextState wf pcall0 crypto codec st tr qy)).extra = (chainSt st).extra := by
      show (nextState wf pcall0 crypto codec st tr qy).extra.first.first = st.extra.first.first
      rw [e]
    rw [this]; exact h
  · have : (chainSt (nextState wf pcall0 crypto codec st tr qy)).extra.certified v = some b := by
      show (nextState wf pcall0 crypto codec st tr qy).extra.first.first.certified v = some b
      rw [e]
      exact nextBase_cert_keep _ crypto _ _ v b hb
    simp [this]

theorem lockCertified_init {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) : LockCertified st := by
  obtain ⟨⟨hnodes, _⟩, _, _⟩ := hi
  intro id node v hn hl
  rw [hnodes id node hn] at hl
  simp [AbstractChain.initNode, AbstractChain.initViewNode] at hl

theorem lockCertified_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (hI : LiveRef.InvarLive wf pcall0 crypto codec st) (h : LockCertified st) :
    LockCertified (nextState wf pcall0 crypto codec st tr qy) := by
  have hmc : AbstractChain.MajoritiesCertified (chainSt st).extra.certified
      (chainSt st).extra.precommitted (chainSt st).extra.committed := hI.1.1.1.2.2
  intro id x' v hn hl
  obtain ⟨x, hx, rfl⟩ := honest_chain_bwd wf pcall0 crypto codec st tr qy hn
  apply cert_grow wf pcall0 crypto codec st tr qy v
  rcases node_lockcommit _ crypto _ _ id x v hl with h1 | h1 | h1
  · exact h id x v hx h1
  · exact h1
  · exact hmc v (Or.inl h1)

def CtxInvX (st : State P1 P2) : Prop := CtxInv st ∧ AccVoted st ∧ LockCertified st

theorem ctxInvX_init {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) : CtxInvX st :=
  ⟨ctxInv_init hi, accVoted_init hi, lockCertified_init hi⟩

theorem ctxInvX_next (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query)
    (hI : LiveRef.InvarLive wf pcall0 crypto codec st) (hq : LiveRef.StepQueryValid pcall0 crypto codec st tr qy)
    (h : CtxInvX st) : CtxInvX (nextState wf pcall0 crypto codec st tr qy) :=
  ⟨ctxInv_next_holds wf pcall0 crypto codec st tr qy hI hq h.1,
    accVoted_next wf pcall0 crypto codec st tr qy h.2.1,
    lockCertified_next wf pcall0 crypto codec st tr qy hI h.2.2⟩

theorem liveStepCore_inv (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (h src : NodeID) (hp : VPreX wf pcall0 crypto codec st tr qy h src)
    (hent : ∃ w, MeasureV2.EnteredJ st w) (hci : CtxInvX st)
    (hC : VotedStored.CertVotedLS st) (hS : SendCoversLock st) :
    LiveStepCore (chainSt st) (JoinStep.chainTr wf crypto codec st tr qy) :=
  liveStepCore_final wf pcall0 crypto codec st tr qy h src hp hent hci.1 hC
    (votedEntered_of hci.2.1) hci.2.2 hS

end LiveCtxInv

end HotStuffLogServiceRestriction
