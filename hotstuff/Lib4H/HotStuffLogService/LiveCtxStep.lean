import Lib4H.HotStuffLogService.LiveCtxCore
import Lib4H.HotStuffLogService.InvarAuth

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace LiveCtxStep

open LiveClosedLS LiveCtxCore

variable {M CS P1 P2 Nonce : Type}

theorem anyEntered_of {st : State P1 P2} (h : ∃ w, MeasureV2.EnteredJ st w) :
    AnyEntered st := by
  obtain ⟨w, id, n, hn, he⟩ := h
  exact ⟨w, id, n.first.first, PhaseViews.honest_chainSt hn, he⟩

theorem liveStepCore_of_vpreE (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (h src : NodeID) (hp : VPreX wf pcall0 crypto codec st tr qy h src)
    (hent : ∃ w, MeasureV2.EnteredJ st w)
    (hce : CurEntered st) (hL : LockLearned st)
    (hE : LockSomeEntered st) (hS : SendCoversLock st) :
    LiveStepCore (chainSt st) (JoinStep.chainTr wf crypto codec st tr qy) :=
  liveStepCore_of_vpre wf pcall0 crypto codec st tr qy h src hp hce (anyEntered_of hent) hL hE hS

section Keep

variable {Pr : Type} (pcall : AbstractChain.PrivateCall Pr) (crypto : Cryptosystem Nonce)
  (S : AbstractChain.State Pr) (T : AbstractChain.Transition Pr Nonce)

theorem chain_view_cases (id : NodeID) (nd : AbstractChain.Node) (w : View) :
    (AbstractChain.nextNode pcall crypto S T id nd).views w = nd.views w ∨
    (AbstractChain.nextNode pcall crypto S T id nd).views w =
      AbstractChain.nextViewNode pcall crypto S nd.time T w (nd.views w) := by
  rcases T with ⟨base, abs⟩
  rcases base with g | ⟨dest, ctx, l⟩
  · left; rfl
  · by_cases h : id = dest ∧ id < S.nodes.length
    · right
      simp only [AbstractChain.nextNode, if_pos h, AbstractChain.nextNodeLocal]
    · left
      simp only [AbstractChain.nextNode, if_neg h]

theorem nvn_entry_keep (time : Runtime.Time) (w : View) (vn : AbstractChain.ViewNode)
    (h : vn.entry.isSome = true) :
    (AbstractChain.nextViewNode pcall crypto S time T w vn).entry.isSome = true := by
  unfold AbstractChain.nextViewNode
  split
  · exact h
  · simp [h]

theorem nvn_locked_keep (time : Runtime.Time) (w : View) (vn : AbstractChain.ViewNode)
    (h : vn.locked.isSome = true) :
    (AbstractChain.nextViewNode pcall crypto S time T w vn).locked.isSome = true := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
  unfold AbstractChain.nextViewNode
  split
  · exact h
  · simp [AbstractChain.PrecommitStep, hx]

theorem nvn_commit_keep (time : Runtime.Time) (w : View) (vn : AbstractChain.ViewNode)
    (h : vn.commit.isSome = true) :
    (AbstractChain.nextViewNode pcall crypto S time T w vn).commit.isSome = true := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
  unfold AbstractChain.nextViewNode
  split
  · exact h
  · simp [AbstractChain.CommitStep, hx]

theorem chain_entry_keep (id : NodeID) (nd : AbstractChain.Node) (w : View)
    (h : (nd.views w).entry.isSome = true) :
    ((AbstractChain.nextNode pcall crypto S T id nd).views w).entry.isSome = true := by
  rcases chain_view_cases pcall crypto S T id nd w with e | e <;> rw [e]
  · exact h
  · exact nvn_entry_keep pcall crypto S T _ w _ h

theorem chain_lockcommit_keep (id : NodeID) (nd : AbstractChain.Node) (w : View)
    (h : (nd.views w).locked.isSome = true ∨ (nd.views w).commit.isSome = true) :
    ((AbstractChain.nextNode pcall crypto S T id nd).views w).locked.isSome = true ∨
      ((AbstractChain.nextNode pcall crypto S T id nd).views w).commit.isSome = true := by
  rcases chain_view_cases pcall crypto S T id nd w with e | e <;> rw [e]
  · exact h
  · rcases h with h | h
    · exact Or.inl (nvn_locked_keep pcall crypto S T _ w _ h)
    · exact Or.inr (nvn_commit_keep pcall crypto S T _ w _ h)

end Keep

def EnteredStored (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) : Prop :=
  ∀ (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) id (node : Node) (ctx : ChainStateAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (w : View) (p : ViewProof),
    LiveRef.InvarLive wf pcall0 crypto codec st → LiveRef.StepQueryValid pcall0 crypto codec st tr qy →
    HonestNode st.nodes id node →
    (InvarCover.csTr wf crypto codec st tr qy).base = .local_ id ctx l →
    ctx.entered () = some (w, p) → node.first.second.curView < w →
    (((AbstractChain.nextNode (chainPC pcall0 codec) crypto (chainSt st)
      (InvarCover.chainTr wf crypto codec st tr qy) id node.first.first).views w).entry).isSome
      = true

theorem curEnteredStep_of (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (h : EnteredStored wf pcall0 crypto codec) : CurEnteredStep wf pcall0 crypto codec := by
  intro st tr qy id node hI hq hn hpre hpos
  have hc := csNextNode_entry (csPC pcall0 codec) crypto (csSt st)
    (InvarCover.csTr wf crypto codec st tr qy) id node.first.second
  simp only at hc
  rcases hc with ⟨e1, -⟩ | ⟨ctx, l, hb, he, hlt⟩
  · rw [e1] at hpos ⊢
    obtain ⟨u', hle, hu⟩ := hpre hpos
    exact ⟨u', hle, chain_entry_keep _ crypto _ _ id _ u' hu⟩
  · exact ⟨_, Nat.le_refl _, h st tr qy id node ctx l _ _ hI hq hn hb he hlt⟩

theorem raiseOpt_src {old : Option AbstractChainState.QC}
    {o : Option (View × AbstractChainState.QC)} {l : AbstractChainState.QC}
    (h : (match o with
      | none => old
      | some x => AbstractChainState.raise old x.2) = some l) :
    old = some l ∨ ∃ x, o = some x ∧ x.2 = l := by
  cases o with
  | none => exact Or.inl h
  | some x =>
    rcases (AbstractChainState.raise_spec old x.2).1 with e | e
    · exact Or.inl ((show _ = _ from e.symm).trans h)
    · exact Or.inr ⟨x, rfl, Option.some.inj (e.symm.trans h)⟩

theorem learnQC_lockedQC' (m : AbstractChainState.Node) (cv : AbstractChainState.QC) :
    (AbstractChainState.learnQC m cv).lockedQC = m.lockedQC := by
  rw [AbstractChainState.learnQC_eq]; cases HotStuffBlock.blockOfValue cv.2 <;> rfl

theorem aoLearnQC_lockedQC (m : AbstractChainState.Node) (o : Option AbstractChainState.QC) :
    (AbstractChainState.applyOpt AbstractChainState.learnQC m o).lockedQC = m.lockedQC := by
  cases o with
  | none => rfl
  | some cv => exact learnQC_lockedQC' m cv

theorem aoPrepared_lockedQC (m : AbstractChainState.Node)
    (o : Option (View × AbstractChainState.QC)) :
    (AbstractChainState.applyOpt AbstractChainState.applyPrepared m o).lockedQC =
      m.lockedQC := by
  cases o with
  | none => rfl
  | some c => exact learnQC_lockedQC' m c.2

theorem aoPrecommitted_lockedQC (m : AbstractChainState.Node)
    (o : Option (View × AbstractChainState.QC)) :
    (AbstractChainState.applyOpt AbstractChainState.applyPrecommitted m o).lockedQC =
      (match o with
       | none => m.lockedQC
       | some x => AbstractChainState.raise m.lockedQC x.2) := by
  cases o with
  | none => rfl
  | some c =>
    show (AbstractChainState.applyPrecommitted m c).lockedQC = _
    unfold AbstractChainState.applyPrecommitted
    rw [AbstractChainState.learnLock_eq]
    show AbstractChainState.raise (AbstractChainState.learnQC m c.2).lockedQC c.2 = _
    rw [learnQC_lockedQC']

theorem aoCommitted_lockedQC (m : AbstractChainState.Node)
    (o : Option (View × AbstractChainState.QC)) :
    (AbstractChainState.applyOpt AbstractChainState.applyCommitted m o).lockedQC =
      (match o with
       | none => m.lockedQC
       | some x => AbstractChainState.raise m.lockedQC x.2) := by
  cases o with
  | none => rfl
  | some c =>
    show (AbstractChainState.applyCommitted m c).lockedQC = _
    unfold AbstractChainState.applyCommitted
    rw [AbstractChainState.learnCommit_eq, AbstractChainState.learnLock_eq]
    show AbstractChainState.raise (AbstractChainState.learnQC m c.2).lockedQC c.2 = _
    rw [learnQC_lockedQC']

theorem aoEnter_lockedQC (m : AbstractChainState.Node) (o : Option (View × ViewProof)) :
    (AbstractChainState.applyOpt AbstractChainState.enter m o).lockedQC = m.lockedQC := by
  cases o with
  | none => rfl
  | some wp =>
    show (AbstractChainState.enter m wp).lockedQC = m.lockedQC
    unfold AbstractChainState.enter; split_ifs <;> rfl

theorem applyContext_lockedQC_src (n : AbstractChainState.Node) (ctx : ChainStateAPI.Context)
    {l : AbstractChainState.QC} (h : (AbstractChainState.applyContext n ctx).lockedQC = some l) :
    n.lockedQC = some l ∨ (∃ x, ctx.precommitted () = some x ∧ x.2 = l) ∨
      (∃ x, ctx.committed () = some x ∧ x.2 = l) := by
  unfold AbstractChainState.applyContext at h
  dsimp only at h
  rw [aoEnter_lockedQC, aoLearnQC_lockedQC, aoCommitted_lockedQC] at h
  rcases raiseOpt_src h with h1 | ⟨x, hx, hxl⟩
  · rw [aoPrecommitted_lockedQC] at h1
    rcases raiseOpt_src h1 with h2 | ⟨x, hx, hxl⟩
    · rw [aoPrepared_lockedQC, aoLearnQC_lockedQC] at h2
      exact Or.inl h2
    · exact Or.inr (Or.inl ⟨x, hx, hxl⟩)
  · exact Or.inr (Or.inr ⟨x, hx, hxl⟩)

theorem cs_nextNode_lockedQC_src {P2 Nonce : Type} (pcall : AbstractChainState.PrivateCall)
    (crypto : Cryptosystem Nonce) (S : AbstractChainState.State P2)
    (T : AbstractChainState.Transition P2 Nonce) (id : NodeID)
    (nd : AbstractChainState.Node) {l : AbstractChainState.QC}
    (h : (AbstractChainState.nextNode pcall crypto S T id nd).lockedQC = some l)
    (hne : nd.lockedQC ≠ some l) :
    ∃ ctx lt, T.base = .local_ id ctx lt ∧
      ((∃ x, ctx.precommitted () = some x ∧ x.2 = l) ∨
       (∃ x, ctx.committed () = some x ∧ x.2 = l)) := by
  rcases T with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨d, c, lt⟩
  · exact absurd h hne
  · by_cases hid : id = d
    · subst hid
      refine ⟨c, lt, rfl, ?_⟩
      have e : AbstractChainState.nextNode pcall crypto S ⟨.local_ id c lt, abs⟩ id nd =
          AbstractChainState.nextNodeLocal pcall crypto S ⟨.local_ id c lt, abs⟩ nd := by
        simp [AbstractChainState.nextNode]
      rw [e] at h
      have hc : (AbstractChainState.applyContext nd c).lockedQC = some l := by
        unfold AbstractChainState.nextNodeLocal at h
        cases lt with
        | timeout t =>
          dsimp only at h
          split_ifs at h
          all_goals first
            | exact absurd h hne
            | (revert h
               split <;> intro h <;>
                 simpa only [InvarChain.fetchedNode_lockedQC, AbstractChainState.timeoutNode,
                   InvarChain.retarget_lockedQC] using h)
        | interrupt =>
          dsimp only at h
          simp only [← apply_ite AbstractChainState.retarget, InvarChain.retarget_lockedQC,
            InvarChain.enteredStage_lockedQC, InvarChain.applyOptLearned_lockedQC,
            aoLearnQC_lockedQC] at h
          exact h
        | message cr src msg presigs =>
          dsimp only at h
          simp only [← apply_ite AbstractChainState.retarget, InvarChain.retarget_lockedQC,
            InvarChain.enteredStage_lockedQC, InvarChain.applyOptLearned_lockedQC,
            aoLearnQC_lockedQC] at h
          exact h
      rcases applyContext_lockedQC_src nd c hc with h0 | h0
      · exact absurd h0 hne
      · exact h0
    · have e : AbstractChainState.nextNode pcall crypto S ⟨.local_ d c lt, abs⟩ id nd = nd := by
        simp [AbstractChainState.nextNode, hid]
      rw [e] at h
      exact absurd h hne

def LockSourceHeld (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) : Prop :=
  ∀ (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) id (node : Node),
    LiveRef.InvarLive wf pcall0 crypto codec st → LiveRef.StepQueryValid pcall0 crypto codec st tr qy →
    HonestNode st.nodes id node →
    ∀ l, (AbstractChainState.nextNode (csPC pcall0 codec) crypto (csSt st)
      (InvarCover.csTr wf crypto codec st tr qy) id node.first.second).lockedQC = some l →
    node.first.second.lockedQC ≠ some l →
    let n' := AbstractChain.nextNode (chainPC pcall0 codec) crypto (chainSt st)
      (InvarCover.chainTr wf crypto codec st tr qy) id node.first.first
    ((n'.views l.1.view).locked).isSome = true ∨ ((n'.views l.1.view).commit).isSome = true

theorem lockLearnedStep_of (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (h : LockSourceHeld wf pcall0 crypto codec) : LockLearnedStep wf pcall0 crypto codec := by
  intro st tr qy id node hI hq hn hpre l hl
  by_cases e : node.first.second.lockedQC = some l
  · exact chain_lockcommit_keep _ crypto _ _ id _ _ (hpre l e)
  · exact h st tr qy id node hI hq hn l hl e

def ReportHeld (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) : Prop :=
  ∀ (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) id (node : Node),
    LiveRef.InvarLive wf pcall0 crypto codec st → LiveRef.StepQueryValid pcall0 crypto codec st tr qy →
    HonestNode st.nodes id node →
    ∀ ctx lt, (InvarCover.csTr wf crypto codec st tr qy).base = .local_ id ctx lt →
    ∀ x, (ctx.precommitted () = some x ∨ ctx.committed () = some x) →
    let n' := AbstractChain.nextNode (chainPC pcall0 codec) crypto (chainSt st)
      (InvarCover.chainTr wf crypto codec st tr qy) id node.first.first
    ((n'.views x.2.1.view).locked).isSome = true ∨ ((n'.views x.2.1.view).commit).isSome = true

theorem lockSourceHeld_of (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (h : ReportHeld wf pcall0 crypto codec) : LockSourceHeld wf pcall0 crypto codec := by
  intro st tr qy id node hI hq hn l hl hne
  obtain ⟨ctx, lt, hb, hx⟩ := cs_nextNode_lockedQC_src _ _ _ _ _ _ hl hne
  rcases hx with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · exact h st tr qy id node hI hq hn ctx lt hb x (Or.inl hx)
  · exact h st tr qy id node hI hq hn ctx lt hb x (Or.inr hx)

def CtxInv (st : State P1 P2) : Prop := CurEntered st ∧ LockLearned st

theorem ctxInv_init {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) : CtxInv st :=
  ⟨curEntered_init hi, lockLearned_init hi⟩

theorem ctxInv_next (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (hE : EnteredStored wf pcall0 crypto codec)
    (hS : LockSourceHeld wf pcall0 crypto codec)
    (hI : LiveRef.InvarLive wf pcall0 crypto codec st) (hq : LiveRef.StepQueryValid pcall0 crypto codec st tr qy)
    (h : CtxInv st) : CtxInv (nextState wf pcall0 crypto codec st tr qy) :=
  ⟨curEntered_next wf pcall0 crypto codec st tr qy (curEnteredStep_of wf pcall0 crypto codec hE)
      hI hq h.1,
    lockLearned_next wf pcall0 crypto codec st tr qy (lockLearnedStep_of wf pcall0 crypto codec hS)
      hI hq h.2⟩

end LiveCtxStep

end HotStuffLogServiceRestriction
