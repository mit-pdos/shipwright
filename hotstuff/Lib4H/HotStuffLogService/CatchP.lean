import Lib4H.HotStuffLogService.LiveClosedL

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace CatchP

open LiveRef LiveGlue LiveTaskLS LiveClosedLS PhaseViewsL Measure MeasureV3 MeasureV6 LearnTargets
  PhaseCover PhaseLearnDecide

variable {M CS P1 P2 Nonce : Type}

noncomputable def tAt (wf : Runtime.Message → Bool) (st : State P1 P2) (h src : NodeID) : Nat :=
  execHeight reqValue wf (lenC st) (Ex st) (nextKey st h src)

theorem execKey_tAt {wf : Runtime.Message → Bool} {st : State P1 P2} {h src m : NodeID}
    {nm : Node} (hc : ExecKey.ExpectedCanon reqValue wf (lenC st) st)
    (hm : HonestNode st.nodes m nm) (hlt : expectedAt st h src < expectedAt st m src) :
    ExecKey.ExecKey reqValue wf (lenC st) (Ex st) (nextKey st h src) ∧
      tAt wf st h src < nm.second.ledger.exec := by
  have he : expectedAt st h src <
      ExecKey.canonRun wf (lenC st) (ExecKey.decLog reqValue (Ex st)) nm.second.ledger.exec src :=
    lt_of_lt_of_le hlt (Nat.le_of_eq (ExecKey.expected_eq_canon reqValue wf (lenC st) hc hm))
  obtain ⟨j, -, hj, hx⟩ := MeasureV4.canon_passes wf (lenC st) (ExecKey.decLog reqValue (Ex st))
    src (expectedAt st h src) 0 nm.second.ledger.exec (Nat.zero_le _)
    (by simp only [ExecKey.canonRun]; exact Nat.zero_le _) he
  have hk : ExecKey.ExecKey reqValue wf (lenC st) (Ex st) (nextKey st h src) := ⟨j, hx⟩
  refine ⟨hk, ?_⟩
  unfold tAt execHeight
  rw [dif_pos hk]
  exact Nat.lt_of_le_of_lt (Nat.find_min' hk hx) hj

theorem holder_at {wf : Runtime.Message → Bool} {pcall0 : PrePrivateCall M CS CL P1 P2}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (Message M CS CL)} {st : State P1 P2}
    (hinv : InvarLive wf pcall0 crypto codec st) (hEL : QcLedger.ExecLeFrontier st)
    (hFL : QcLedger.FrontierLeCommit pcall0 codec st) {m : NodeID} {nm : Node} {t : Nat}
    (hm : HonestNode st.nodes m nm) (ht : t < nm.second.ledger.exec) : CoverHolds st t m :=
  ⟨nm.first.second, CoverFacts.honest_cs_fwd hm, PhaseViewsLag.covered_of_qcNext
    (Nat.lt_of_lt_of_le ht (Nat.le_trans (hEL m nm hm)
      (QcLedger.frontier_le_commitNext hinv.1.1 hFL hm)))⟩

section Steps

variable (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
  (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
  (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
  (qy : Option Query)

theorem tAt_next (h src : NodeID) (hinv : InvarLive wf pcall0 crypto codec st)
    (hx : ExecKey.ExecKey reqValue wf (lenC st) (Ex st) (nextKey st h src))
    (hk : nextKey (nextState wf pcall0 crypto codec st tr qy) h src = nextKey st h src) :
    tAt wf (nextState wf pcall0 crypto codec st tr qy) h src = tAt wf st h src := by
  unfold tAt
  rw [hk, lenC_next wf pcall0 crypto codec st tr qy]
  exact execHeight_stable (LiveClosedLS.decided_stab wf pcall0 crypto codec st tr qy)
    (LogFacts.decided_unique hinv.1.1.1)
    (InvarAuthStep.decidedUnique_next wf pcall0 crypto codec st tr qy hinv.1.1).2
    (LiveClosedLS.decidedDownClosed_of hinv) hx

theorem doneAt_absurd (h src : NodeID) (hinv : InvarLive wf pcall0 crypto codec st)
    (hq : StepQueryValid pcall0 crypto codec st tr qy)
    (hc : ExecKey.ExpectedCanon reqValue wf (lenC st) st)
    (hx : ExecKey.ExecKey reqValue wf (lenC st) (Ex st) (nextKey st h src))
    (hD : DoneAt (nextState wf pcall0 crypto codec st tr qy) h (tAt wf st h src)) :
    expectedAt st h src < expectedAt (nextState wf pcall0 crypto codec st tr qy) h src := by
  obtain ⟨n', hn', hlt⟩ := hD
  have hc' := ExecKey.expectedCanon_next wf (lenC st) pcall0 crypto codec st tr qy hinv.1.1
    hq.1 rfl hc
  have hxt : ExecKey.ExecAt wf (lenC st) (ExecKey.decLog reqValue (Ex st)) (tAt wf st h src)
      (nextKey st h src) := by
    unfold tAt execHeight
    rw [dif_pos hx]
    exact Nat.find_spec hx
  have hxt' : ExecKey.ExecAt wf (lenC st)
      (ExecKey.decLog reqValue (Ex (nextState wf pcall0 crypto codec st tr qy)))
      (tAt wf st h src) (nextKey st h src) := by
    obtain ⟨w, hw, -⟩ := ExecKey.execAt_some wf (lenC st) hxt
    obtain ⟨b, hb, -⟩ := ExecKey.decLog_decided reqValue hw
    refine ExecKey.execAt_congr wf (lenC st) (fun k hk => ?_) hxt
    obtain ⟨b', hb'⟩ := LiveClosedLS.decidedDownClosed_of hinv _ b k hb hk
    exact ExecKey.decLog_stable reqValue (LiveClosedLS.decided_stab wf pcall0 crypto codec st tr qy)
      (LogFacts.decided_unique hinv.1.1.1)
      (InvarAuthStep.decidedUnique_next wf pcall0 crypto codec st tr qy hinv.1.1).2 hb'
  have h1 := (ExecKey.execAt_counter wf (lenC st) hxt').2
  have h2 := ExecKey.canonRun_mono wf (lenC st)
    (ExecKey.decLog reqValue (Ex (nextState wf pcall0 crypto codec st tr qy))) src
    (Nat.succ_le_of_lt hlt)
  have h3 := ExecKey.expected_eq_canon reqValue wf (lenC st) hc' (src := src) hn'
  exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 (Nat.le_of_eq h3.symm))

theorem step_catch (h src m : NodeID) {nh nm : Node}
    (hinv : InvarLive wf pcall0 crypto codec st)
    (hq : StepQueryValid pcall0 crypto codec st tr qy) (hs : st.stable = true)
    (hX : ExtraLL wf pcall0 codec st)
    (hh : HonestNode st.nodes h nh) (hm : HonestNode st.nodes m nm)
    (hlt : expectedAt st h src < expectedAt st m src)
    (hk : nextKey (nextState wf pcall0 crypto codec st tr qy) h src = nextKey st h src) :
    Lt5 (lagSlots pcall0 codec holderRankC (nextState wf pcall0 crypto codec st tr qy) h
        (tAt wf (nextState wf pcall0 crypto codec st tr qy) h src))
      (lagSlots pcall0 codec holderRankC st h (tAt wf st h src)) ∨
    (lagSlots pcall0 codec holderRankC (nextState wf pcall0 crypto codec st tr qy) h
        (tAt wf (nextState wf pcall0 crypto codec st tr qy) h src) =
        lagSlots pcall0 codec holderRankC st h (tAt wf st h src) ∧
      lagTask pcall0 codec holderC .tickF (nextState wf pcall0 crypto codec st tr qy) h
        (tAt wf (nextState wf pcall0 crypto codec st tr qy) h src) =
        lagTask pcall0 codec holderC .tickF st h (tAt wf st h src) ∧
      ¬ ChildFair wf pcall0 crypto codec st tr qy
        (lagTask pcall0 codec holderC .tickF st h (tAt wf st h src))) := by
  obtain ⟨hx, hcb, -, hacc, hpa, hR, hEG, hDC, -, hxL, -⟩ := hX
  have hc : ExecKey.ExpectedCanon reqValue wf (lenC st) st := hx.1
  obtain ⟨hxk, ht⟩ := execKey_tAt hc hm hlt
  rw [tAt_next wf pcall0 crypto codec st tr qy h src hinv hxk hk]
  have hex : ∃ n, CoverHolds st (tAt wf st h src) n :=
    ⟨m, holder_at hinv (ExtraLFacts.execLeInv_of hxL).1 (ExtraLFacts.frontierLeCommit_of hxL) hm
      ht⟩
  rcases PhaseViewsLag.lagPipe_core wf pcall0 crypto codec st tr qy holderRankC holderC .tickF h
      (tAt wf st h src) hinv hq hs hcb hacc hpa hx.2.2.1 hEG hh hex
      (LearnOpenOf.fetchOpenL_of wf pcall0 crypto codec st tr qy h hinv hq hx.2.2.2.2.2.2.1
        hx.2.2.2.2.2.2.2.1 hR)
      (fun hf => LearnOpenOf.decideOpenL_of wf pcall0 crypto codec st tr qy h _ hinv hq hDC hf)
    with hD | h5 | h3
  · exfalso
    have hlt' := doneAt_absurd wf pcall0 crypto codec st tr qy h src hinv hq hc hxk hD
    have he : expectedAt (nextState wf pcall0 crypto codec st tr qy) h src =
        expectedAt st h src := congrArg Prod.snd hk
    omega
  · exact Or.inl h5
  · exact Or.inr h3

end Steps

end CatchP

end HotStuffLogServiceRestriction
