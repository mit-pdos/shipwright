import Lib4H.HotStuffLogService.PendingKept

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace PendingAcc

open LiveRef LiveGlue LiveViews LiveTaskLS PhaseCover CoverFacts MeasureV3 Measure InvarChain

variable {M CS P1 P2 Nonce : Type}

theorem reach_origin {P2 : Type} (pc : AbstractChainState.PrivateCall) (crypto : Cryptosystem Nonce)
    (S : AbstractChainState.State P2) (T : AbstractChainState.Transition P2 Nonce)
    (k : NodeID × ValueCertificate) {t : Time}
    (h : (AbstractChainState.nextBase pc crypto S T).commitreach k = some t) :
    (∃ t0, S.extra.commitreach k = some t0) ∨ AbstractChainState.SendsCommit S T k := by
  rcases T with ⟨base, abs⟩
  unfold AbstractChainState.nextBase at h
  cases base with
  | global g => exact Or.inl ⟨t, h⟩
  | local_ d ctx l =>
    dsimp only at h
    split_ifs at h with hd
    swap
    · exact Or.inl ⟨t, h⟩
    · replace h : AbstractChainState.commitreachAt pc crypto S ⟨.local_ d ctx l, abs⟩ k = some t := h
      unfold AbstractChainState.commitreachAt at h
      dsimp only at h
      split_ifs at h
      all_goals first
        | exact Or.inl ⟨t, h⟩
        | exact Or.inr (‹S.stable = true ∧ AbstractChainState.SendsCommit S _ k›).2
        | exact Or.inl (Option.isSome_iff_exists.1 (‹_ ∧ _ ∧ (S.extra.commitreach k).isSome = true›).2.2)

theorem pushDue_some {dur time : Time} {node : AbstractChainState.Node} {c : ValueCertificate}
    (h : AbstractChainState.pushDue dur node time = some c) :
    ∃ v, node.commitQC = some (c, v) := by
  unfold AbstractChainState.pushDue at h
  cases hq : node.commitQC with
  | none => rw [hq] at h; cases h
  | some cv =>
    rw [hq] at h
    obtain ⟨c', v⟩ := cv
    refine ⟨v, ?_⟩
    have : c' = c := by
      revert h; simp only; split_ifs <;> simp
    rw [this]

theorem sends_commitQC {P2 : Type} (pc : AbstractChainState.PrivateCall)
    (crypto : Cryptosystem Nonce) (S : AbstractChainState.State P2)
    (T : AbstractChainState.Transition P2 Nonce) (k : NodeID × ValueCertificate)
    {d : NodeID} {ctx : ChainStateAPI.Context} {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : T.base = .local_ d ctx l) (nd : AbstractChainState.Node) (hnd : S.nodes[d]! = some nd)
    (hs : AbstractChainState.SendsCommit S T k) :
    ∃ v, (AbstractChainState.nextNode pc crypto S T d nd).commitQC = some (k.2, v) := by
  rcases T with ⟨base, abs⟩
  simp only at hb
  subst hb
  have e : AbstractChainState.nextNode pc crypto S ⟨.local_ d ctx l, abs⟩ d nd =
      AbstractChainState.nextNodeLocal pc crypto S ⟨.local_ d ctx l, abs⟩ nd := by
    simp [AbstractChainState.nextNode]
  rw [e]
  unfold AbstractChainState.SendsCommit at hs
  cases l with
  | timeout t0 =>
    simp only [hnd, Option.get!_some] at hs
    obtain ⟨-, -, hlt, hni, hdue⟩ := hs
    obtain ⟨v, hv⟩ := pushDue_some hdue
    refine ⟨v, ?_⟩
    unfold AbstractChainState.nextNodeLocal
    dsimp only
    rw [if_neg (not_or.2 ⟨Nat.not_lt.2 hlt, hni⟩), hdue]
    exact hv
  | message cr src msg presigs => simp at hs
  | interrupt => simp at hs

def PendingAccInv (pcall0 : PrePrivateCall M CS CL P1 P2) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2) : Prop :=
  ∀ src, PendingKept.PendingAcc pcall0 codec st src

theorem pendingAccInv_init {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) (codec : Codec.Bytes (Message M CS CL)) :
    PendingAccInv pcall0 codec st := by
  intro src c t h
  rw [hi.2.1.2.2.2.2] at h
  cases h

theorem pendingAccInv_next (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (hI : InvarLive wf pcall0 crypto codec st)
    (hq : StepQueryValid pcall0 crypto codec st tr qy)
    (hA : CoverFacts4.AccInv (chainPC pcall0 codec) st) (h : PendingAccInv pcall0 codec st) :
    PendingAccInv pcall0 codec (nextState wf pcall0 crypto codec st tr qy) := by
  intro src c t hr
  rw [LearnArms.cs_extra_eq wf pcall0 crypto codec st tr qy] at hr
  rcases reach_origin _ _ _ _ _ hr with ⟨t0, h0⟩ | hs
  · obtain ⟨v, hv⟩ := h src c t0 h0
    exact ⟨v, CoverFacts4.pca_next wf pcall0 crypto codec st tr qy hv⟩
  · obtain ⟨d, ctx, l, x, hb, hx⟩ := LearnArms2.sendsHonest_of wf crypto codec st tr qy _ hs
    obtain ⟨n, hn, rfl⟩ := IndepFacts.honest_cs_back hx
    obtain ⟨n', hn'⟩ := IndepFacts.honest_next wf pcall0 crypto codec st tr qy hn
    have e2 := (JoinFacts.node_join wf pcall0 crypto codec st tr qy hn hn').1
    obtain ⟨v, hv⟩ := sends_commitQC (csPC pcall0 codec) crypto (csSt st)
      (JoinStep.csTr wf crypto codec st tr qy) (src, c) hb n.first.second
      (honestNode_iff_getElem!.1 (CoverFacts.honest_cs_fwd hn)) hs
    rw [← e2] at hv
    exact ⟨v, CoverFacts4.honestCommitPCa_of
      (LiveRef.invarLive_next wf pcall0 crypto codec st tr qy hI hq)
      (CoverFacts4.accInv_next wf pcall0 crypto codec st tr qy hq hA) d _ _
      (CoverFacts.honest_cs_fwd hn') hv⟩

end PendingAcc

end HotStuffLogServiceRestriction
