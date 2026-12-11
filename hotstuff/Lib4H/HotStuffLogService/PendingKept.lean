import Lib4H.HotStuffLogService.CoverFacts4
import Lib4H.HotStuffLogService.JoinFacts

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace PendingKept

open LiveRef LiveGlue LiveViews LiveTaskLS PhaseCover CoverFacts MeasureV3 Measure InvarChain

variable {M CS P1 P2 Nonce : Type}

theorem reach_step {P2 : Type} (pc : AbstractChainState.PrivateCall) (crypto : Cryptosystem Nonce)
    (S : AbstractChainState.State P2) (T : AbstractChainState.Transition P2 Nonce)
    (src : NodeID) (c : ValueCertificate) (hsrc : ∃ n, HonestNode S.nodes src n) {t : Time}
    (hr : S.extra.commitreach (src, c) = some t) :
    (∃ t', t' ≤ t ∧ (AbstractChainState.nextBase pc crypto S T).commitreach (src, c) = some t') ∨
    ∃ ctx l msg x, T.base = .local_ src ctx l ∧
      EnumeratedNetwork.transitionEvent crypto T.base = .message msg x ∧
      pc.commitCert msg = some c := by
  rcases T with ⟨base, abs⟩
  unfold AbstractChainState.nextBase
  cases base with
  | global g => exact Or.inl ⟨t, Nat.le_refl _, hr⟩
  | local_ d ctx l =>
    dsimp only
    by_cases hd : ∃ node, HonestNode S.nodes d node
    · rw [if_neg (not_not.2 hd)]
      dsimp only
      unfold AbstractChainState.commitreachAt
      rw [if_neg (not_not.2 hsrc)]
      split_ifs with h1 h2
      · right
        obtain ⟨hdst, hev, -⟩ := h1
        simp only at hdst
        subst hdst
        generalize hE : EnumeratedNetwork.transitionEvent crypto (.local_ d ctx l) = evt at hev
        cases evt
        all_goals first | exact hev.elim | skip
        exact ⟨ctx, l, _, _, rfl, rfl, hev⟩
      · left
        refine ⟨AbstractChainState.rearm (some t) (S.time + S.delay), ?_, by rw [hr]⟩
        show (if t < S.time + S.delay then t else S.time + S.delay) ≤ t
        split_ifs with h
        · exact le_refl _
        · exact Nat.ge_of_not_lt h
      · exact Or.inl ⟨t, Nat.le_refl _, hr⟩
    · rw [if_pos hd]
      exact Or.inl ⟨t, Nat.le_refl _, hr⟩

theorem pushed_node (pc : AbstractChainState.PrivateCall) (ctx : ChainStateAPI.Context)
    (m : AbstractChainState.Node) (blk : Option AbstractChainState.QC) (evt : Event)
    {msg x} (he : evt = .message msg x) {c : ValueCertificate} (hc : pc.commitCert msg = some c)
    {val : ViewValue} (hck : ctx.checkCommit c () = some val) :
    ∃ cv, (AbstractChainState.applyOpt AbstractChainState.applyLearned
      (AbstractChainState.applyOpt AbstractChainState.learnQC m blk)
      (AbstractChainState.acceptCommit pc ctx m evt)).commitQC = some cv ∧
      c.view ≤ cv.1.view := by
  subst he
  unfold AbstractChainState.acceptCommit
  simp only [hc, hck]
  cases hab : AbstractChainState.commitAbove m c with
  | true =>
    simp only [ite_true]
    show ∃ cv, (AbstractChainState.applyLearned _ (c.view, c, val)).commitQC = some cv ∧ _
    unfold AbstractChainState.applyLearned
    rw [AbstractChainState.learnCommit_eq]
    exact (AbstractChainState.raise_spec _ _).2.2 (c, val) rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    have hq0 : (AbstractChainState.applyOpt AbstractChainState.learnQC m blk).commitQC =
        m.commitQC := by
      cases blk with
      | none => rfl
      | some q =>
        show (AbstractChainState.learnQC m q).commitQC = _
        unfold AbstractChainState.learnQC
        dsimp only
        split <;> rfl
    show ∃ cv, (AbstractChainState.applyOpt AbstractChainState.learnQC m blk).commitQC = some cv ∧ _
    rw [hq0]
    unfold AbstractChainState.commitAbove at hab
    cases hq : m.commitQC with
    | none => rw [hq] at hab; cases hab
    | some y =>
      rw [hq] at hab
      simp only [decide_eq_false_iff_not, Nat.not_lt] at hab
      exact ⟨y, rfl, hab⟩

theorem cs_pushed_commitQC {P2 : Type} (pc : AbstractChainState.PrivateCall)
    (crypto : Cryptosystem Nonce) (S : AbstractChainState.State P2)
    (T : AbstractChainState.Transition P2 Nonce) (id : NodeID)
    (nd : AbstractChainState.Node) {ctx : ChainStateAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce} (hb : T.base = .local_ id ctx l) {msg x}
    (he : EnumeratedNetwork.transitionEvent crypto T.base = .message msg x)
    {c : ValueCertificate} (hc : pc.commitCert msg = some c)
    {val : ViewValue} (hck : ctx.checkCommit c () = some val) :
    ∃ cv, (AbstractChainState.nextNode pc crypto S T id nd).commitQC = some cv ∧
      c.view ≤ cv.1.view := by
  rcases T with ⟨base, abs⟩
  simp only at hb
  subst hb
  have e : AbstractChainState.nextNode pc crypto S ⟨.local_ id ctx l, abs⟩ id nd =
      AbstractChainState.nextNodeLocal pc crypto S ⟨.local_ id ctx l, abs⟩ nd := by
    simp [AbstractChainState.nextNode]
  rw [e]
  unfold AbstractChainState.nextNodeLocal
  cases l with
  | timeout t => simp [EnumeratedNetwork.transitionEvent] at he
  | interrupt => simp [EnumeratedNetwork.transitionEvent] at he
  | message cr src0 msg0 presigs =>
    dsimp only
    have hown : AbstractChainState.ownMessage pc
        (EnumeratedNetwork.transitionEvent crypto (.local_ id ctx (.message cr src0 msg0 presigs))) = true := by
      simp only at he
      rw [he]; simp [AbstractChainState.ownMessage, hc]
    rw [if_pos hown]
    simp only [AbstractChainState.retargetF_pushed, AbstractChainState.retargetF_commitQC,
      AbstractChainState.retargetF_certs, AbstractChainState.retargetF_store]
    exact pushed_node pc ctx _ _ _ he hc hck

def PendingAcc (pcall0 : PrePrivateCall M CS CL P1 P2) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2) (src : NodeID) : Prop :=
  ∀ c t, (csSt st).extra.commitreach (src, c) = some t →
    ∃ v, CoverFacts4.PCa (chainPC pcall0 codec) st (c, v)

theorem pendingKept_of (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (h0 : State P1 P2 → NodeID → NodeID → Nat) (h src : NodeID) {t : Time}
    (hI : InvarLive wf pcall0 crypto codec st) (hq : StepQueryValid pcall0 crypto codec st tr qy)
    {cnt : ProtocolDefinitions.Counter} (hpos : 0 < Task.aComp st h src cnt)
    (hnc' : ¬ CoveredAt h0 (nextState wf pcall0 crypto codec st tr qy) h src)
    (hh0 : h0 (nextState wf pcall0 crypto codec st tr qy) h src = h0 st h src)
    (hacc : PendingAcc pcall0 codec st h)
    (hp : PendingCover (CoverFacts4.PCa (chainPC pcall0 codec) st) h0 st h src t) :
    ∃ t', t' ≤ t ∧ PendingCover (CoverFacts4.PCa (chainPC pcall0 codec) st) h0 (nextState wf pcall0 crypto codec st tr qy) h src t' := by
  have hsrc : ∃ n, HonestNode st.nodes h n := LiveGlue.honest_of_aComp_pos hpos
  obtain ⟨c, hr, hcov⟩ := hp
  obtain ⟨n, hn⟩ := hsrc
  rcases reach_step (csPC pcall0 codec) crypto (csSt st) (JoinStep.csTr wf crypto codec st tr qy)
      h c ⟨_, CoverFacts.honest_cs_fwd hn⟩ hr with ⟨t', hle, hr'⟩ | ⟨ctx, l, msg, x, hb, he, hc⟩
  · refine ⟨t', hle, c, ?_, ?_⟩
    · rw [LearnArms.cs_extra_eq wf pcall0 crypto codec st tr qy]; exact hr'
    · rw [hh0]
      exact hcov
  · exfalso
    apply hnc'
    obtain ⟨v, hpca⟩ := hacc c t hr
    have hck := CoverFacts4.commitCheckComplete_pca wf pcall0 crypto codec st tr qy hq hn hb c v hpca
    obtain ⟨n', hn'⟩ := IndepFacts.honest_next wf pcall0 crypto codec st tr qy hn
    have e2 := (JoinFacts.node_join wf pcall0 crypto codec st tr qy hn hn').1
    obtain ⟨cv', hcv', hle⟩ := cs_pushed_commitQC (csPC pcall0 codec) crypto (csSt st)
      (JoinStep.csTr wf crypto codec st tr qy) h n.first.second hb he hc hck
    rw [← e2] at hcv'
    have hI' := LiveRef.invarLive_next wf pcall0 crypto codec st tr qy hI hq
    have hP' := LearnArms2.honestCommitPCs_of hI' h _ cv' (CoverFacts.honest_cs_fwd hn') hcv'
    obtain ⟨cv, hcv, hv, b, hb0, hle0⟩ := hcov
    have hP := CoverFacts3.pcs_next wf pcall0 crypto codec st tr qy hcv.1
    obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 hP'.1
    refine ⟨n', hn', b'.height, ?_, ?_⟩
    · show (n'.first.second.commitQC.bind fun q => (HotStuffBlock.blockOfValue q.2).map (·.height)) = _
      rw [hcv']
      show (HotStuffBlock.blockOfValue cv'.2).map (·.height) = _
      rw [show HotStuffBlock.blockOfValue cv'.2 = some b' from hb']
      rfl
    · rw [hh0]
      exact Nat.le_trans hle0 (commitHeight_mono_at hI'.1.1.1 hP.2.2 (hP.2.1.trans hb0)
        (hP'.2.1.trans hb') (Nat.le_trans hv hle))

end PendingKept

end HotStuffLogServiceRestriction
