import Lib4H.HotStuffLogService.CoverFacts3

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace LearnArms

open LiveRef LiveGlue LiveViews LiveTaskLS PhaseCover CoverFacts MeasureV3 Measure

variable {M CS P1 P2 Nonce : Type}

def HonestCommitMono (st : State P1 P2) : Prop :=
  ∀ id id' n n' cv cv' b, HonestNode (csSt st).nodes id n → HonestNode (csSt st).nodes id' n' →
    n.commitQC = some cv → n'.commitQC = some cv' → cv.1.view ≤ cv'.1.view →
    HotStuffBlock.blockOfValue cv.2 = some b →
    ∃ b', HotStuffBlock.blockOfValue cv'.2 = some b' ∧ b.height ≤ b'.height

def HonestCommitPCs (st : State P1 P2) : Prop :=
  ∀ id n cv, HonestNode (csSt st).nodes id n → n.commitQC = some cv → CoverFacts3.PCs st cv

def SendsHonest (wf : Runtime.Message → Bool) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) : Prop :=
  ∀ k, AbstractChainState.SendsCommit (csSt st) (JoinStep.csTr wf crypto codec st tr qy) k →
    ∃ d ctx l n, (JoinStep.csTr wf crypto codec st tr qy).base = .local_ d ctx l ∧
      HonestNode (csSt st).nodes d n

section Step

variable (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
  (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
  (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
  (qy : Option Query)

theorem cs_extra_eq :
    (csSt (nextState wf pcall0 crypto codec st tr qy)).extra =
      AbstractChainState.nextBase (csPC pcall0 codec) crypto (csSt st)
        (JoinStep.csTr wf crypto codec st tr qy) := by
  rcases JoinStep.next_extra_cases' _ _ _ st (rTr wf crypto codec tr qy) with ⟨e, g, hg⟩ | e
  · have e' : (nextState wf pcall0 crypto codec st tr qy).extra = st.extra := e
    show (nextState wf pcall0 crypto codec st tr qy).extra.first.second = _
    rw [e']
    have h1 := (JoinStep.global_components wf crypto codec st tr qy g hg).2.1
    simp only [AbstractChainState.nextBase, h1]
    rfl
  · have e' : (nextState wf pcall0 crypto codec st tr qy).extra = _ := e
    show (nextState wf pcall0 crypto codec st tr qy).extra.first.second = _
    rw [e', JoinStep.childExtra_eq]

end Step

theorem arms_of_sends (pcall : _) (crypto : Cryptosystem Nonce)
    (st : AbstractChainState.State P2) (tr : AbstractChainState.Transition P2 Nonce)
    (src : NodeID) (c : ValueCertificate) (hsrc : ∃ n, HonestNode st.nodes src n)
    (hd : ∃ d ctx l n, tr.base = .local_ d ctx l ∧ HonestNode st.nodes d n)
    (hs : st.stable = true) (hsc : AbstractChainState.SendsCommit st tr (src, c)) :
    ∃ t, (AbstractChainState.nextBase pcall crypto st tr).commitreach (src, c) = some t := by
  obtain ⟨d, ctx, l, n, hb, hn⟩ := hd
  have hl : ∃ t0, l = .timeout t0 := by
    revert hsc; unfold AbstractChainState.SendsCommit; rw [hb]; cases l <;> simp
  obtain ⟨t0, rfl⟩ := hl
  have hnb : (AbstractChainState.nextBase pcall crypto st tr).commitreach =
      AbstractChainState.commitreachAt pcall crypto st tr := by
    unfold AbstractChainState.nextBase
    simp only [hb]
    rw [if_neg (not_not.2 ⟨n, hn⟩)]
  refine ⟨AbstractChainState.rearm (st.extra.commitreach (src, c)) (st.time + st.delay), ?_⟩
  rw [hnb]
  unfold AbstractChainState.commitreachAt
  rw [if_neg (not_not.2 hsrc), if_neg, if_pos ⟨hs, hsc⟩]
  simp [hb, EnumeratedNetwork.transitionEvent]

theorem learnEnabled_cover (h0 : State P1 P2 → NodeID → NodeID → Nat) (st : State P1 P2)
    (tr' : AbstractChainState.Transition P2 Nonce) (h src : NodeID)
    (hsrc : ∃ n, HonestNode st.nodes h n) (hnc : ¬ CoveredAt h0 st h src)
    (hh : ∃ n, CoverHolds st (h0 st h src) n) (hmono : HonestCommitMono st)
    (hs : st.stable = true) :
    ∃ hnode cv, HonestNode (csSt st).nodes (holderCover h0 st h src) hnode ∧
      hnode.commitQC = some cv ∧
      (∃ b, HotStuffBlock.blockOfValue cv.2 = some b ∧ h0 st h src ≤ b.height) ∧
      AbstractChainState.LearnEnabled (csSt st) tr' h (holderCover h0 st h src) cv := by
  obtain ⟨hnode, hH, ch, hch, hle⟩ := holderCover_spec hh
  cases hq : hnode.commitQC with
  | none => simp [commitHeight, hq] at hch
  | some cv =>
    obtain ⟨b, hb, hbh⟩ : ∃ b, HotStuffBlock.blockOfValue cv.2 = some b ∧ b.height = ch := by
      simpa [commitHeight, hq] using hch
    subst hbh
    obtain ⟨n, hn⟩ := hsrc
    have hn' := CoverFacts.honest_cs_fwd hn
    exact ⟨hnode, cv, hH, hq, ⟨b, hb, hle⟩, n.first.second, hnode, hn', hH, hq, hs⟩

theorem learnArms_of (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (h0 : State P1 P2 → NodeID → NodeID → Nat) (h src : NodeID)
    (cnt : ProtocolDefinitions.Counter)
    (hpos : 0 < Task.aComp st h src cnt) (hnc : ¬ CoveredAt h0 st h src) (hs : st.stable = true)
    (hh : ∃ n, CoverHolds st (h0 st h src) n)
    (hh0 : h0 (nextState wf pcall0 crypto codec st tr qy) h src = h0 st h src)
    (hmono : HonestCommitMono st) {PC : AbstractChainState.QC → Prop}
    (hpcs : ∀ id n cv, HonestNode (csSt st).nodes id n → n.commitQC = some cv → PC cv)
    (hsh : SendsHonest wf crypto codec st tr qy)
    (hf : ChildFair wf pcall0 crypto codec st tr qy (.extraF (.first (.second
      (AbstractChainState.Task.learnF h (holderCover h0 st h src)))))) :
    ∃ t, PendingCover PC h0 (nextState wf pcall0 crypto codec st tr qy) h src t := by
  have hsrc : ∃ n, HonestNode st.nodes h n := LiveGlue.honest_of_aComp_pos hpos
  obtain ⟨hnode, cv, hH, hq, ⟨b, hb, hle⟩, hLE⟩ :=
    learnEnabled_cover h0 st (JoinStep.csTr wf crypto codec st tr qy) h src hsrc hnc hh hmono hs
  obtain ⟨c, hsc, hge⟩ := ((childFair_cs wf pcall0 crypto codec st tr qy _).1 hf) cv hLE
  obtain ⟨n, hn⟩ := hsrc
  obtain ⟨t, ht⟩ := arms_of_sends (csPC pcall0 codec) crypto (csSt st) _ h c
    ⟨_, CoverFacts.honest_cs_fwd hn⟩ (hsh _ hsc) hs hsc
  refine ⟨t, c, ?_, ?_⟩
  · rw [cs_extra_eq]; exact ht
  · rw [hh0]; exact ⟨cv, hpcs _ _ _ hH hq, hge, b, hb, hle⟩

end LearnArms

end HotStuffLogServiceRestriction
