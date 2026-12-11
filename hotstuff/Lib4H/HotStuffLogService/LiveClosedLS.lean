import Lib4H.HotStuffLogService.StoredInv

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace LiveClosedLS

open LiveRef LiveGlue LiveViews LiveTaskLS
open Measure MeasureV2 MeasureV3 AheadCount LiveCommitSend LiveCommitted LiveCommitHit
open PhaseRunsFetch PhaseRunsFetch2 JoinFacts StoreFacts
open ViewsHyps (K0Proposable)
open LiveGap (ChainNoGapFrom)

variable {M CS P1 P2 Nonce : Type}

def StoresView (st : State P1 P2) (holder : NodeID) (v : View) : Prop :=
  ∃ hnode b cv, HonestNode (csSt st).nodes holder hnode ∧
    hnode.store.get? v = some b ∧ hnode.certs.get? v = some cv ∧
    HotStuffBlock.blockOfValue cv.2 = some b

noncomputable def holderC (st : State P1 P2) (src : NodeID) (v : View) : NodeID :=
  if h : ∃ holder, StoresView st holder v then Nat.find h else src

theorem holderC_spec {st : State P1 P2} {src : NodeID} {v : View}
    (h : ∃ holder, StoresView st holder v) : StoresView st (holderC st src v) v := by
  unfold holderC; rw [dif_pos h]; exact Nat.find_spec h

noncomputable def holderRankC (st : State P1 P2) (_src : NodeID) (v : View) : Nat × Nat :=
  if h : ∃ holder, StoresView st holder v then (0, Nat.find h) else (1, 0)

theorem holderKept_C {st st' : State P1 P2} {src : NodeID} {v : View}
    (hk : ∀ h, StoresView st h v → StoresView st' h v) :
    (holderRankC st' src v).1 < (holderRankC st src v).1 ∨
    ((holderRankC st' src v).1 = (holderRankC st src v).1 ∧
      (holderRankC st' src v).2 < (holderRankC st src v).2) ∨
    (holderRankC st' src v = holderRankC st src v ∧ holderC st' src v = holderC st src v) := by
  unfold holderRankC holderC
  by_cases h : ∃ holder, StoresView st holder v
  · have h' : ∃ holder, StoresView st' holder v := let ⟨x, hx⟩ := h; ⟨x, hk x hx⟩
    simp only [dif_pos h, dif_pos h']
    have hle : Nat.find h' ≤ Nat.find h := Nat.find_min' h' (hk _ (Nat.find_spec h))
    rcases Nat.lt_or_eq_of_le hle with hl | he
    · simp [hl]
    · exact Or.inr (Or.inr ⟨by rw [he], he⟩)
  · simp only [dif_neg h]
    by_cases h' : ∃ holder, StoresView st' holder v
    · simp only [dif_pos h']; exact Or.inl (by simp)
    · simp only [dif_neg h']; simp

theorem chainStable_C (st : State P1 P2) : st.stable = true → (chainSt st).stable = true :=
  fun h => h

def DecidedDownClosed (ex : AbstractChain.ExtraState P1) : Prop :=
  ∀ n b m, DecidedBlock ex n b → m ≤ n → ∃ b', DecidedBlock ex m b'

theorem anc_at_height {c : View → Option HotStuffBlock.Block}
    (hwf : AbstractChain.ChainWellFormed c) :
    ∀ k u b, c u = some b → HotStuffBlock.Block.height b = k → ∀ m, m ≤ k →
      ∃ y b', c y = some b' ∧ HotStuffBlock.Block.height b' = m ∧
        AbstractChain.Extends c u b y := by
  intro k
  induction k with
  | zero =>
    intro u b hu hk m hm
    exact ⟨u, b, hu, by omega, .refl _ _⟩
  | succ k ih =>
    intro u b hu hk m hm
    by_cases he : m = k + 1
    · exact ⟨u, b, hu, by omega, .refl _ _⟩
    · have hp := hwf u b hu
      unfold AbstractChain.ParentOk at hp
      cases hpv : b.parentView with
      | none => simp only [hpv] at hp; omega
      | some p =>
        simp only [hpv] at hp
        obtain ⟨-, pb, hpb, hh⟩ := hp
        obtain ⟨y, b', hy, hy', hext⟩ := ih p pb hpb (by omega) m (by omega)
        exact ⟨y, b', hy, hy', .parent u b p pb y hpv hpb hext⟩

theorem decidedDownClosed_of {wf : Runtime.Message → Bool} {pcall0 : PrePrivateCall M CS CL P1 P2}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (Message M CS CL)} {st : State P1 P2}
    (hinv : InvarLive wf pcall0 crypto codec st) : DecidedDownClosed st.extra.first.first := by
  have hwf : AbstractChain.ChainWellFormed st.extra.first.first.certified := hinv.1.1.1.1
  rintro n b m ⟨w, bw, u, hc, hbw, hu, hext, hn⟩ hm
  obtain ⟨y, b', hy, hy', hext'⟩ := anc_at_height hwf n u b hu hn m hm
  exact ⟨b', w, bw, y, hc, hbw, hy, LogFacts.extends_trans hext b y hbw hu hext', hy'⟩

theorem decided_stab (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) :
    ∀ m b, DecidedBlock st.extra.first.first m b →
      DecidedBlock (nextState wf pcall0 crypto codec st tr qy).extra.first.first m b := by
  rw [JoinStep.chain_extra_eq]
  obtain ⟨hc, hm⟩ := nextBase_grows (chainPC pcall0 codec) crypto
    (chainSt st) (JoinStep.chainTr wf crypto codec st tr qy)
  exact fun m b h => decidedBlock_mono hc hm h

theorem fetchEnabled_of_stored (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (src : NodeID) (hI : InvarLive wf pcall0 crypto codec st)
    (hq : StepQueryValid pcall0 crypto codec st tr qy) {node : Node}
    (hn : HonestNode st.nodes src node) (v : View)
    (hv : AbstractChainState.missing node.first.second = some v) (hs : st.stable = true)
    (hex : ∃ holder, StoresView st holder v) :
    AbstractChainState.FetchEnabled (csSt st) (JoinStep.csTr wf crypto codec st tr qy)
      src (holderC st src v) v := by
  obtain ⟨hnode, b, cv, hh, hb, hc, hbv⟩ := holderC_spec (src := src) hex
  obtain ⟨n, hnn, rfl⟩ := IndepFacts.honest_cs_back hh
  have hP := (hI.1.1.2.2.2 _ n hnn).1.2.certs v cv hc
  refine ⟨node.first.second, n.first.second, b, cv, honest_nodes2 (honest_nodes1 hn), hh, hv,
    hb, hc, hbv, ?_, hs⟩
  generalize hbase : (JoinStep.csTr wf crypto codec st tr qy).base = bs
  cases bs with
  | global _ => trivial
  | local_ d c l =>
    intro hd
    subst hd
    obtain ⟨q, trctx, l0, -, -, rfl, hqv, -⟩ := JoinStep.csCtx_at wf pcall0 crypto codec st tr qy hq.1 hbase
      hn
    refine ⟨cv.2, ?_, hbv⟩
    exact (hqv.2.1 cv.1).trans hP.1

end LiveClosedLS

end HotStuffLogServiceRestriction
