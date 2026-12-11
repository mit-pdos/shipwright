import Lib4H.HotStuffLogService.CoverFacts
import Lib4H.HotStuffLogService.PhaseViewsX

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace PhaseGhost

open LiveRef LiveGlue LiveTaskLS
open Measure MeasureV2 MeasureV3 LiveCommitHit LiveGap PhaseViews ViewsHyps LiveViews
open PhaseCover CoverFacts IndepFacts

variable {M CS P1 P2 Nonce : Type}

def VgOk (st : State P1 P2) (h : Nat) (v : View) : Prop :=
  (Ex st).committed v = true ∧ ∃ b, (Ex st).certified v = some b ∧ h ≤ b.height

noncomputable def vgOf (st : State P1 P2) (h : Nat) : View :=
  if hx : ∃ v, VgOk st h v then Nat.find hx else 0

theorem vgOf_spec {st : State P1 P2} {h : Nat} (hx : ∃ v, VgOk st h v) :
    VgOk st h (vgOf st h) := by
  rw [vgOf, dif_pos hx]; exact Nat.find_spec hx

theorem vgOf_le {st : State P1 P2} {h : Nat} {v : View} (hv : VgOk st h v) :
    vgOf st h ≤ v := by
  have hx : ∃ v, VgOk st h v := ⟨v, hv⟩
  rw [vgOf, dif_pos hx]; exact Nat.find_min' hx hv

def HonestEntryLearned (st : State P1 P2) : Prop :=
  ∀ id n u p, HonestNode st.nodes id n → (n.first.first.views (u + 1)).entry = some p →
    AbstractChain.CommitEntry p u →
    ∃ cv, n.first.second.commitQC = some cv ∧ u ≤ cv.1.view

noncomputable def keyGhost (h0 : State P1 P2 → NodeID → NodeID → Nat) (st : State P1 P2)
    (h src : NodeID) (cnt : ProtocolDefinitions.Counter) : LsPrefix :=
  mk8 (Task.aComp st h src cnt) 3 (vgOf st (h0 st h src) - baseC st) (flagC st) (gapC st) 0 0 0

noncomputable def ctaskGhost (st : State P1 P2) : ProofBuilder.AbstractTask Task :=
  chainTask (awaitedV3 st)

theorem coverHolds_of_hit {wf : Runtime.Message → Bool} {pcall0 : PrePrivateCall M CS CL P1 P2}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (Message M CS CL)}
    {st : State P1 P2} (hI : InvarLive wf pcall0 crypto codec st)
    (hL : HonestCommitLearned st) (hE : HonestEntryLearned st)
    {h : Nat} {v u : View} (hv : VgOk st h v) (hvu : v ≤ u) (hit : CommitHit st u) :
    ∃ n, CoverHolds st h n := by
  obtain ⟨hcom, bg, hbg, hh⟩ := hv
  obtain ⟨id, n, hn, hc⟩ := hit
  obtain ⟨cv, hcv, hle⟩ : ∃ cv, n.first.second.commitQC = some cv ∧ u ≤ cv.1.view := by
    rcases hc with hc | ⟨p, hp, hce⟩
    · exact hL id n u hn hc
    · exact hE id n u p hn hp hce
  have hinv := hI.1.1
  obtain ⟨hP, -, -⟩ := (hinv.2.2.2 id n hn).1.2.commitQC cv hcv
  obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 hP.2.1
  have hcert : (Ex st).certified cv.1.view = some b' := hP.2.2.trans hb'
  have hmono := commitHeight_mono_at hinv.1 hcom hbg hcert (Nat.le_trans hvu hle)
  refine ⟨id, n.first.second, honest_cs_fwd hn, b'.height, ?_, Nat.le_trans hh hmono⟩
  unfold commitHeight
  rw [hcv]
  simp only [Option.bind_some]
  rw [show HotStuffBlock.blockOfValue cv.2 = some b' from hb']
  rfl

section Steps

variable (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
  (params : List (Option ImplParameters)) (crypto : Cryptosystem Nonce)
  (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
  (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
  (qy : Option Query)

theorem vgOk_next {h : Nat} {v : View} (hv : VgOk st h v) :
    VgOk (nextState wf pcall0 crypto codec st tr qy) h v := by
  have hg := InvarChain.chainGrows_next wf pcall0 crypto codec st tr qy
  obtain ⟨hc, b, hb, hh⟩ := hv
  exact ⟨hg.2.2.2 v hc, b, hg.2.1 v b hb, hh⟩

end Steps

end PhaseGhost

end HotStuffLogServiceRestriction
