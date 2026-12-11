import Lib4H.Chain.LiveTask
import Lib4H.Chain.LiveOpenA
import Lib4H.Chain.LiveOpenB
import Lib4H.Chain.LiveOpenC
import Lib4H.Chain.LiveOpenD
import Lib4H.Chain.LiveOpenE
import Lib4H.Chain.LiveOpenF
import Lib4H.Chain.LiveOpenG
import Lib4H.Chain.LiveOpenH
import Lib4H.Chain.LiveOpenI
import Lib4H.Chain.StaticLaws
import Lib4H.Chain.LiveOpenJ
import Lib4H.Chain.LiveOpenK
import Lib4H.Chain.LiveOpenL
import Lib4H.Chain.LiveOpenM
import Lib4H.Chain.LiveOpenN
import Lib4H.Chain.LiveOpenO
import Lib4H.Chain.LiveOpenP
import Lib4H.Chain.LiveOpenQ
import Lib4H.Chain.LiveOpenS
import Lib4H.Chain.LiveOpenT

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace LiveOpenU

variable {M P Nonce : Type}

open LiveRegion LivePending LiveOpenA LiveOpenE

theorem notDelivered_of_noGap (codec : Codec.Bytes (View × M)) (st : State P)
    (hF : FrontierBounded st) (hng : AbstractChain.NoGapFrom (istate codec st).nodes (frontier st))
    (u : View) (hu : frontier st ≤ u) (hh : ∃ i ni, HonestNode st.nodes i ni) :
    ¬ AbstractHotStuffView.AllNewViewDelivered (viewNodes st.nodes u) := by
  obtain ⟨k, nk, hk⟩ := hh
  intro hall
  have := hall k (viewNode nk u) (by
    unfold viewNodes viewNode
    exact (honestNode_map).2 ⟨nk, hk, rfl⟩)
  rw [LiveOpenO.no_nvrecv_of_noGap codec st hF hng u hu k nk hk] at this
  cases this

def DeadlineStepG (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ st tr q, RefAssemble.StepPremise pcall0 params crypto codec st tr q →
    st.stable = true → SyncOk st → FrontierBounded st →
    AbstractChain.NoGapFrom (istate codec st).nodes (frontier st) →
    FrontierBounded (nextState pcall0 crypto codec st tr q) →
    ∀ u, frontier st ≤ u → frontier (nextState pcall0 crypto codec st tr q) = u →
    VStable st u →
    (Quiet st u ∨ (AbstractHotStuffView.MajoritySent (viewNodes st.nodes u) →
      ∃ T, (st.extra u).bind (·.vdeadline) = some T ∧ StartBound st (u + 1) T)) →
    AbstractHotStuffView.MajoritySent
        (viewNodes (nextState pcall0 crypto codec st tr q).nodes u) →
    ¬ AbstractHotStuffView.AllNewViewDelivered
        (viewNodes (nextState pcall0 crypto codec st tr q).nodes u) →
      ∃ T, ((nextState pcall0 crypto codec st tr q).extra u).bind (·.vdeadline) = some T ∧
        StartBound (nextState pcall0 crypto codec st tr q) (u + 1) T

theorem acquireG (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P) tr q (hP : RefAssemble.StepPremise pcall0 params crypto codec st tr q)
    (hs : st.stable = true) (hsy : SyncOk st) (hF : FrontierBounded st)
    (u : View) (hu : frontier st ≤ u) (hvs : VStable st u)
    (hms : ¬ AbstractHotStuffView.MajoritySent (viewNodes st.nodes u))
    (hms' : AbstractHotStuffView.MajoritySent
        (viewNodes (nextState pcall0 crypto codec st tr q).nodes u))
    (hnd : ¬ AbstractHotStuffView.AllNewViewDelivered
        (viewNodes (nextState pcall0 crypto codec st tr q).nodes u)) :
    ∃ T, ((nextState pcall0 crypto codec st tr q).extra u).bind (·.vdeadline) = some T ∧
      StartBound (nextState pcall0 crypto codec st tr q) (u + 1) T := by
  have hI : ChainEdgeInvar pcall0 codec st := hP.1
  have hlive : LiveViews st := hI.2.2.2.1
  obtain ⟨ex, hex, hvx⟩ := hvs
  rcases LiveOpenO.next_join_or_same pcall0 crypto codec st tr q hlive with he | ⟨ctr, hx, hn⟩
  · rw [he] at hms'; exact absurd hms' hms
  rw [hn] at hms' hnd
  by_cases hloc : ∃ d c l node, (KeptInvar.vtrK crypto codec st ctr u).base = .local_ d c l ∧
      HonestNode (stAt st u ex).nodes d node
  swap
  · exact absurd (LiveOpenQ.majority_old pcall0 crypto codec st hlive ctr u ex hex
      (fun d c l node hb h => hloc ⟨d, c, l, node, hb, h⟩) hms') hms
  obtain ⟨d, c, l, node, hb, hnd'⟩ := hloc
  have hj := LiveOpenQ.joinExtra_local pcall0 crypto codec st ctr u ex hex d c l node hb hnd'
  rw [KeptInvar.nextNodes_join pcall0 crypto codec st hlive ctr u ex hex d c l node hb hnd']
    at hj
  have hpm : (AbstractHotStuffView.proxy (stAt st u ex) node).xz.msent = false := by
    have hms0 : ¬ AbstractHotStuffView.MajoritySent (stAt st u ex).nodes := by
      show ¬ AbstractHotStuffView.MajoritySent (ProofBuilder.nodesOverNat st.nodes u)
      rw [← viewNodes_eq_nodesOverNat st.nodes u (hlive u).2]
      exact hms
    simp only [AbstractHotStuffView.proxy, AbstractHotStuffView.summarize]
    exact decide_eq_false hms0
  have hp : decide (AbstractHotStuffView.NextViewProtocolStable
      (AbstractHotStuffView.proxy (stAt st u ex) node) (KeptInvar.vtrK crypto codec st ctr u))
      = true := decide_eq_true (by
    unfold AbstractHotStuffView.NextViewProtocolStable
    exact Or.inl ⟨hvx, Or.inl hs⟩)
  obtain ⟨T, hT1, hT2⟩ := LiveOpenQ.acquire_le (AbstractHotStuffView.proxy (stAt st u ex) node)
    (AbstractHotStuffView.summarize st.time st.delay
      (viewNodes (joinNodes pcall0 crypto codec st ctr) u))
    (KeptInvar.vtrK crypto codec st ctr u) _
    (by simp [AbstractHotStuffView.summarize, hnd]) hs hp hpm
    (by simp [AbstractHotStuffView.summarize, hms'])
  refine ⟨T, ?_, LiveOpenH.startBound_step pcall0 crypto codec st tr q hlive (u + 1) T
    (LiveOpenQ.startBound_acquire pcall0 codec st hI hs hsy hF u hu T hT2)⟩
  rw [hx, hj]
  simp only [Option.bind_some, AbstractHotStuffView.nextExtra, hb]
  exact hT1

theorem deadlineStepG_holds (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M)) :
    DeadlineStepG pcall0 params crypto codec := by
  intro st tr q hP hs hsy hF _hng _hF' u hu _e hvs hpre hms' hnd
  by_cases hms : AbstractHotStuffView.MajoritySent (viewNodes st.nodes u)
  swap
  · exact acquireG pcall0 params crypto codec st tr q hP hs hsy hF u hu hvs hms hms' hnd
  have hI : ChainEdgeInvar pcall0 codec st := hP.1
  have hlive : LiveViews st := hI.2.2.2.1
  obtain ⟨T, hT, hSB⟩ : ∃ T, (st.extra u).bind (·.vdeadline) = some T ∧
      StartBound st (u + 1) T := by
    rcases hpre with hq | h
    · exact absurd (LiveOpenO.existsSent_of_majority _ hms) hq
    · exact h hms
  obtain ⟨ex, hex, hvx⟩ := hvs
  rw [hex] at hT
  have hT' : ex.vdeadline = some T := by simpa using hT
  have hSB' := LiveOpenH.startBound_step pcall0 crypto codec st tr q hlive (u + 1) T hSB
  rcases LiveOpenO.next_join_or_same pcall0 crypto codec st tr q hlive with he | ⟨ctr, hx, hn⟩
  · refine ⟨T, ?_, hSB'⟩
    rw [he, hex]; exact hT
  · rw [hn] at hnd
    obtain ⟨e', T', h1, h2, h3⟩ :=
      LiveOpenO.deadline_keep_join pcall0 crypto codec st hI hs ctr u ex hex hvx T hT' hnd
    refine ⟨T', ?_, LiveOpenE.startBound_mono _ _ h3 hSB'⟩
    rw [hx, h1]; simp [h2]

end LiveOpenU

end ChainRestriction
