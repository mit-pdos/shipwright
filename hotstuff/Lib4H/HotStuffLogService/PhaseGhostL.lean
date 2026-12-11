import Lib4H.HotStuffLogService.PhaseGhostP
import Lib4H.HotStuffLogService.LiveViews
import Lib4H.HotStuffLogService.StoreFacts
import Lib4H.HotStuffLogService.SrcPick

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace PhaseGhostL

open LiveRef LiveGlue LiveTaskLS
open Measure MeasureV2 MeasureV3 LiveCommitHit LiveGap PhaseViews ViewsHyps LiveViews
open PhaseCover CoverFacts IndepFacts
open PhaseViewsX MeasureV5 TimelyBase PhaseGhost PhaseViewsP PhaseGhostP

variable {M CS P1 P2 Nonce : Type}

section SrcProposes

open LiveClosedLS SrcPick

theorem notDecided_ghost {value : ViewProof → ProtocolDefinitions.Value}
    {wf : Runtime.Message → Bool} {size : NodeID} {st : State P1 P2}
    (hkey : DecRecKey value st) (hcov : DecRecCover st)
    (hda : ClientsMarks.DecidedAboveExec st) (hdke : DecidedKeyExec value wf size st)
    (hc : ExecKey.ExpectedCanon value wf size st) {p src : NodeID} {h0 : Nat}
    (hat : ExecKey.ExecAt wf size (ExecKey.decLog value (Ex st)) h0 (nextKey st p src))
    (hmin : ∀ s, s < h0 →
      ¬ ExecKey.ExecAt wf size (ExecKey.decLog value (Ex st)) s (nextKey st p src))
    (hnc : ¬ ∃ n, PhaseCover.CoverHolds st h0 n) (hsz : src < size)
    {N : Node} (hN : HonestNode st.nodes p N) :
    N.second.decided.contains (nextKey st p src) = false := by
  cases hcon : N.second.decided.contains (nextKey st p src) with
  | false => rfl
  | true =>
    exfalso
    unfold Dafny.Map.contains at hcon
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hcon
    by_cases hs0 : h0 ≤ s
    · obtain ⟨ch, hch, hle'⟩ := hcov p N hN _ s hs
      exact hnc ⟨p, N.first.second, CoverFacts.honest_cs_fwd hN, ch, hch, Nat.le_trans hs0 hle'⟩
    have hlt : s < h0 := Nat.lt_of_not_le hs0
    obtain ⟨b, hb, hbk⟩ := hkey p N hN _ s hs
    have hle : N.second.ledger.exec ≤ s := hda p N hN _ s hs
    have he : (nextKey st p src).2 =
        ExecKey.canonExpected value wf size (Ex st) N.second.ledger.exec src :=
      ExecKey.expected_eq_canon value wf size hc hN
    have hce : ExecKey.canonExpected value wf size (Ex st) s (nextKey st p src).1 =
        (nextKey st p src).2 := by
      apply Nat.le_antisymm
      · have h1 := (ExecKey.execAt_counter wf size hat).1
        have h2 := ExecKey.canonRun_mono wf size (ExecKey.decLog value (Ex st)) src
          (Nat.le_of_lt hlt)
        exact Nat.le_trans h2 h1
      · rw [he]
        exact ExecKey.canonRun_mono wf size (ExecKey.decLog value (Ex st)) src hle
    exact hmin s hlt (hdke s b _ hb hbk hsz hce)

theorem ghostSrcProposesL (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (h src : NodeID)
    (hg : GPreX wf pcall0 crypto codec st tr qy h src)
    (hall : AllHold st (nextKey st h src))
    (hL : SrcLinks st) (hHS : ViewsHyps.HeldSub st)
    (hkey : DecRecKey reqValue st) (hcov : DecRecCover st)
    (hda : ClientsMarks.DecidedAboveExec st)
    (hdke : DecidedKeyExec reqValue wf (lenC st) st)
    (hsz : src < lenC st)
    (hE : SrcPickExp (M := M) (CS := CS) h src wf crypto codec st tr qy) :
    ProposalGuardAt h wf pcall0 crypto codec st tr qy := by
  obtain ⟨_, hq, hx, _, hd0, hnc⟩ := hg
  have hd : ∃ m, ExecKey.ExecAt wf (lenC st) (ExecKey.decLog reqValue (Ex st)) m
      (nextKey st h src) := hd0
  have hat : ExecKey.ExecAt wf (lenC st) (ExecKey.decLog reqValue (Ex st))
      (h0X wf reqValue st h src) (nextKey st h src) := by
    unfold h0X; rw [dif_pos hd]; exact Nat.find_spec hd
  have hmin : ∀ s, s < h0X wf reqValue st h src →
      ¬ ExecKey.ExecAt wf (lenC st) (ExecKey.decLog reqValue (Ex st)) s
        (nextKey st h src) := by
    intro s hs hx'
    unfold h0X at hs; rw [dif_pos hd] at hs
    exact Nat.find_min hd hs hx'
  have hP : SrcPickRest (M := M) (CS := CS) h src wf crypto codec st tr qy := by
    unfold SrcPickRest
    unfold SrcPickExp at hE
    cases hb : (JoinStep.chainTr wf crypto codec st tr qy).base with
    | global g => trivial
    | local_ dest ctx l =>
      rw [hb] at hE
      intro hds node hnode u hl hs htop q trctx hqq hctx r hpv N hN hNn
      obtain ⟨he, hgd⟩ := hE hds node hnode u hl hs htop q trctx hqq hctx hpv N hN hNn
      subst hds
      exact ⟨⟨notDecided_ghost hkey hcov hda hdke hx.1 hat hmin hnc hsz hN, he⟩, hgd⟩
  exact proposalGuardAt_of h wf pcall0 crypto codec st tr qy
    (srcStepView_of h wf pcall0 crypto codec st tr qy hq.1
      (srcStepViewMsg_holds h wf pcall0 crypto codec st tr qy hq.1))
    (srcGuardRest_of h src wf pcall0 crypto codec st tr qy hq.1 hL hall hHS hP)

end SrcProposes

end PhaseGhostL

end HotStuffLogServiceRestriction
