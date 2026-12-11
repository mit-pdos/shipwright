import Lib4H.HotStuffLogService.PhaseCover
import Lib4H.HotStuffLogService.IndepFacts

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace CoverFacts

open LiveRef LiveGlue LiveTaskLS Measure MeasureV3 PhaseCover IndepFacts
open PhaseRunsFetch PhaseRunsFetch2 JoinFacts StoreFacts LiveCommitHit

variable {M CS P1 P2 Nonce : Type}

theorem pb_next_delay_time {E T N C Nonce : Type}
    (tickOk : ProofBuilder.AbstractState E N → Prop)
    (ne : ProofBuilder.AbstractState E N →
      AbstractNetwork.Transition C Nonce T → E)
    (nn : ProofBuilder.AbstractState E N →
      AbstractNetwork.Transition C Nonce T → NodeID → N → N)
    (st : ProofBuilder.AbstractState E N)
    (tr : AbstractNetwork.Transition C Nonce T) :
    (ProofBuilder.next tickOk ne nn st tr).delay = st.delay ∧
      st.time ≤ (ProofBuilder.next tickOk ne nn st tr).time := by
  unfold ProofBuilder.next
  split_ifs with ht
  · exact ⟨rfl, le_refl _⟩
  · rcases tr with ⟨base, abs⟩
    rcases base with ⟨g⟩ | ⟨d, c, l⟩
    · cases g <;> simp
    · simp

theorem delayKept_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) :
    (csSt (nextState wf pcall0 crypto codec st tr qy)).delay = (csSt st).delay ∧
      (csSt st).time ≤ (csSt (nextState wf pcall0 crypto codec st tr qy)).time :=
  pb_next_delay_time _ _ _ st _

theorem coverKept_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hI : InvarLive wf pcall0 crypto codec st)
    (hq : StepQueryValid pcall0 crypto codec st tr qy) (h : Nat) (n : NodeID)
    (hc : CoverHolds st h n) :
    CoverHolds (nextState wf pcall0 crypto codec st tr qy) h n := by
  obtain ⟨x, hx, hcov⟩ := hc
  obtain ⟨node, hn, rfl⟩ := honest_cs_back hx
  obtain ⟨node', hn', hcov'⟩ :=
    commitKept_of wf pcall0 crypto codec st tr qy n hI hq node h hn hcov
  refine ⟨node'.first.second, ?_, hcov'⟩
  apply honestNode_iff_getElem!.2
  show (AbstractProtocol2Sum.nodes2 (AbstractProtocol2Sum.nodes1
    (nextState wf pcall0 crypto codec st tr qy).nodes))[n]! = _
  rw [AbstractProtocol2Sum.nodes2_getElem!, AbstractProtocol2Sum.nodes1_getElem!,
    honestNode_iff_getElem!.1 hn']
  rfl

theorem commitHeight_mono_at {ex : AbstractChain.ExtraState P1} (hs : ChainSafe ex)
    {v u : View} {b b' : HotStuffBlock.Block} (hc : ex.committed v = true)
    (hb : ex.certified v = some b) (hb' : ex.certified u = some b') (hle : v ≤ u) :
    b.height ≤ b'.height :=
  LogFacts.extends_height hs.1 (hs.2.1 v u b' hc hle hb') hb' b hb

def CommitBound (st : State P1 P2) : Prop :=
  ∀ k t, (csSt st).extra.commitreach k = some t → t ≤ (csSt st).time + (csSt st).delay

theorem commitBound_init {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) : CommitBound st := by
  intro k t h
  rw [hi.2.1.2.2.2.2] at h
  cases h

theorem witnessed_le {K : Type} (w : K → Option Time) (k : K) (time delay t : Time)
    (h : AbstractChainState.witnessed w k time delay = some t) : t ≤ time + delay := by
  unfold AbstractChainState.witnessed at h
  cases hw : w k with
  | none => rw [hw] at h; cases h
  | some t0 =>
    rw [hw] at h
    simp only at h
    split_ifs at h with hc
    cases h; exact hc.2

theorem rearm_le (prev : Option Time) (T : Time) : AbstractChainState.rearm prev T ≤ T := by
  unfold AbstractChainState.rearm
  split
  · split_ifs with hlt
    · exact Nat.le_of_lt hlt
    · exact Nat.le_refl _
  · exact Nat.le_refl _

theorem ite3_reach {p q r : Prop} [Decidable p] [Decidable q] [Decidable r]
    {w prev : Option Time} {T t : Time} (hw : ∀ t, w = some t → t ≤ T)
    (h : (if p then none else if q then w else
      if r then some (AbstractChainState.rearm prev T) else prev) = some t) :
    prev = some t ∨ t ≤ T := by
  by_cases hp : p
  · rw [if_pos hp] at h; cases h
  · rw [if_neg hp] at h
    by_cases hq : q
    · rw [if_pos hq] at h; exact Or.inr (hw t h)
    · rw [if_neg hq] at h
      by_cases hr : r
      · rw [if_pos hr] at h
        cases h
        exact Or.inr (rearm_le prev T)
      · rw [if_neg hr] at h; exact Or.inl h

theorem nextBase_commitreach (pcall : AbstractChainState.PrivateCall)
    (crypto : Cryptosystem Nonce) (S : AbstractChainState.State P2)
    (tr : AbstractChainState.Transition P2 Nonce) (k : NodeID × ValueCertificate) (t : Time)
    (hk : (AbstractChainState.nextBase pcall crypto S tr).commitreach k = some t) :
    S.extra.commitreach k = some t ∨ t ≤ S.time + S.delay := by
  have hc : (AbstractChainState.nextBase pcall crypto S tr).commitreach = S.extra.commitreach ∨
      (AbstractChainState.nextBase pcall crypto S tr).commitreach =
        AbstractChainState.commitreachAt pcall crypto S tr := by
    unfold AbstractChainState.nextBase
    split
    · exact Or.inl rfl
    · split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl
  rcases hc with e | e
  · rw [e] at hk; exact Or.inl hk
  · rw [e] at hk
    unfold AbstractChainState.commitreachAt at hk
    exact ite3_reach (fun t h => witnessed_le _ _ _ _ t h) hk

theorem commitBound_next (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) (h : CommitBound st) :
    CommitBound (nextState wf pcall0 crypto codec st tr qy) := by
  obtain ⟨hd, ht⟩ := delayKept_next wf pcall0 crypto codec st tr qy
  intro k t hk
  have key : (csSt st).extra.commitreach k = some t ∨
      t ≤ (csSt st).time + (csSt st).delay := by
    rcases JoinStep.cs_extra_cases wf pcall0 crypto codec st tr qy with e | e
    · have e' : (csSt (nextState wf pcall0 crypto codec st tr qy)).extra = (csSt st).extra := e
      rw [e'] at hk; exact Or.inl hk
    · have e' : (csSt (nextState wf pcall0 crypto codec st tr qy)).extra =
          AbstractChainState.nextBase (csPC pcall0 codec) crypto (csSt st)
            (JoinStep.csTr wf crypto codec st tr qy) := e
      rw [e'] at hk
      exact nextBase_commitreach _ _ _ _ k t hk
  rw [hd]
  have hle : (csSt st).time + (csSt st).delay ≤
      (csSt (nextState wf pcall0 crypto codec st tr qy)).time + (csSt st).delay :=
    Nat.add_le_add_right ht _
  rcases key with h1 | h1
  · exact Nat.le_trans (h k t h1) hle
  · exact Nat.le_trans h1 hle

theorem deadlineBound_field (P : LsParams P1 P2) (PC : AbstractChainState.QC → Prop)
    (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL))
    (hCB : ∀ st tr qy h src cnt, CoverCtx P wf pcall0 crypto codec st tr qy h src cnt →
      CommitBound st) :
    ∀ st tr qy h src cnt t, CoverCtx P wf pcall0 crypto codec st tr qy h src cnt →
      PendingCover PC (P.h0 reqValue)
        (nextState wf pcall0 crypto codec st tr qy) h src t →
      t ≤ (csSt (nextState wf pcall0 crypto codec st tr qy)).time +
        (csSt (nextState wf pcall0 crypto codec st tr qy)).delay := by
  intro st tr qy h src cnt t hc hp
  obtain ⟨c, hcr, -⟩ := hp
  exact commitBound_next wf pcall0 crypto codec st tr qy (hCB st tr qy h src cnt hc) _ _ hcr

theorem honest_cs_fwd {st : State P1 P2} {id : NodeID} {n : Node}
    (hn : HonestNode st.nodes id n) : HonestNode (csSt st).nodes id n.first.second := by
  apply honestNode_iff_getElem!.2
  show (AbstractProtocol2Sum.nodes2 (AbstractProtocol2Sum.nodes1 st.nodes))[id]! = _
  rw [AbstractProtocol2Sum.nodes2_getElem!, AbstractProtocol2Sum.nodes1_getElem!,
    honestNode_iff_getElem!.1 hn]
  rfl

def HonestCommitLearned (st : State P1 P2) : Prop :=
  ∀ id n u, HonestNode st.nodes id n → ((n.first.first.views u).commit).isSome = true →
    ∃ cv, n.first.second.commitQC = some cv ∧ u ≤ cv.1.view

theorem honestCommitLearned_init {pcall0 : PrePrivateCall M CS CL P1 P2}
    {st : State P1 P2} (hi : ChildInit pcall0 st) : HonestCommitLearned st := by
  intro id node u hn hc
  rw [(node_init hi hn).1] at hc
  simp [AbstractChain.initNode, AbstractChain.initViewNode] at hc

end CoverFacts

end HotStuffLogServiceRestriction
