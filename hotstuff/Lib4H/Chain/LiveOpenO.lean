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

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace LiveOpenO

variable {M P Nonce : Type}

open LiveRegion LivePending LiveOpenA LiveOpenE

def SendNoneByzInvar (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (View × M)) :
    Prop :=
  ∀ st : State P, ChainEdgeInvar pcall0 codec st →
    ∀ w e v, st.extra w = some e → e.send = some (v, none) → ¬ honestLeader st w

theorem sendNoneByzInvar_holds (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) : SendNoneByzInvar pcall0 codec :=
  fun st hI w e v he hs => hI.2.2.2.2.sendNoneByz w e v he hs

theorem commitHonestSend_holds (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) :
    LiveOpenM.CommitHonestSend pcall0 params crypto codec := by
  intro st hI u hl hc
  have hI' : ChainEdgeInvar pcall0 codec st := hI
  obtain ⟨id, n, hn, hlk⟩ := committed_locked pcall0 codec st hI' u (by simpa
    [interpretExtra, interpretCommitted] using hc)
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (hI'.2.2.2.1 u).1
  have hs := hI'.2.2.2.2.lockSent id n u hn hlk e he
  obtain ⟨⟨v, opf⟩, hse⟩ := Option.isSome_iff_exists.mp hs
  cases opf with
  | none => exact absurd hl (sendNoneByzInvar_holds pcall0 codec st hI' u e v he hse)
  | some pf =>
    refine ⟨v, pf, ?_⟩
    simp [interpretExtra, he, hse]

theorem honest_other_kept (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (q : Option Query) (hlive : ∀ w, (st.extra w).isSome = true)
    (k : NodeID) (nk : Node) (hk : HonestNode st.nodes k nk)
    (hd : ∀ d c l, tr.base = .local_ d c l → k ≠ d) :
    HonestNode (nextState pcall0 crypto codec st tr q).nodes k nk := by
  cases hb : tr.base with
  | global g =>
    rw [Bridge.nextState_nodes_global pcall0 crypto codec st q hb]; exact hk
  | local_ d c l =>
    rw [Bridge.nextState_nodes_local pcall0 crypto codec st q hb]
    have hkd := hd d c l hb
    obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hk
    unfold HonestNode
    rw [List.getElem?_eq_getElem (by rw [joinNodes_length]; exact hlt),
      RefExtraFull.joinNodes_getElem_some pcall0 crypto codec st _ k hlt nk hget]
    congr 2
    apply RefStep.joinNode_eq_of_not_dest pcall0 crypto codec st _ k nk hlive
    intro d' c' l' h'
    cases q with
    | none =>
      rw [Bridge.rTr_base_local_none crypto codec hb] at h'
      cases h'; exact hkd
    | some q =>
      rw [Bridge.rTr_base_local crypto codec q hb] at h'
      cases h'; exact hkd

theorem no_nvrecv_of_noGap (codec : Codec.Bytes (View × M)) (st : State P)
    (hF : FrontierBounded st) (hng : AbstractChain.NoGapFrom (istate codec st).nodes (frontier st))
    (u : View) (hu : frontier st ≤ u) :
    ∀ id n, HonestNode st.nodes id n → (viewNode n u).nvrecv = false := by
  intro id n hn
  cases hc : (viewNode n u).nvrecv with
  | false => rfl
  | true =>
    exfalso
    have hh : HonestNode (istate codec st).nodes id (interpretNode n) := by
      rw [istate_nodes]; exact (honestNode_map).2 ⟨n, hn, rfl⟩
    obtain ⟨u', hlt, he⟩ := hng id (interpretNode n) u hh hu
      (Or.inr (by simp [interpretNode, interpretViewNode, hc]))
    have := frontier_greatest st hF u' ⟨id, n, hn, by
      simpa [interpretNode, interpretViewNode] using he⟩
    exact absurd (Nat.lt_of_le_of_lt hu hlt) (Nat.not_lt.mpr this)

theorem existsSent_of_majority (nodes : List (Option AbstractHotStuffView.Node))
    (h : AbstractHotStuffView.MajoritySent nodes) : AbstractHotStuffView.ExistsSent nodes := by
  unfold AbstractHotStuffView.MajoritySent Quorum.majority at h
  unfold AbstractHotStuffView.ExistsSent
  simp only [decide_eq_true_eq] at h
  omega

theorem nvd_keep {Nonce' : Type}
    (sp : AbstractHotStuffView.StateProxy P) (xz' : AbstractHotStuffView.Summary)
    (tr : AbstractHotStuffView.Transition P Nonce') (p : Bool)
    (hnv : xz'.nvdelivered = false) (hs : sp.stable = true) (hp : p = true)
    (hm : sp.xz.msent = true) (T : Runtime.Time) (hT : sp.extra.vdeadline = some T) :
    ∃ T', AbstractHotStuffView.nextViewDeadline sp xz' tr p = some T' ∧ T' ≤ T := by
  unfold AbstractHotStuffView.nextViewDeadline
  rw [if_neg (by simp [hnv]), if_pos ⟨hs, hp, hm, by simp [hT]⟩]
  simp only [hT, Option.get!_some]
  split
  · rename_i h; exact ⟨_, rfl, h.2.2⟩
  · exact ⟨T, rfl, le_rfl⟩

theorem next_join_or_same (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hlive : LiveViews st) :
    nextState pcall0 crypto codec st tr qy = st ∨ ∃ ctr : RefStep.ChildTr M P Nonce,
      (nextState pcall0 crypto codec st tr qy).extra = joinExtra pcall0 crypto codec st ctr ∧
      (nextState pcall0 crypto codec st tr qy).nodes = joinNodes pcall0 crypto codec st ctr := by
  cases hb : tr.base with
  | local_ d ctx l =>
    exact .inr ⟨_, Bridge.nextState_extra_local pcall0 crypto codec st qy hb,
      Bridge.nextState_nodes_local pcall0 crypto codec st qy hb⟩
  | global g =>
    by_cases hmove : g ≠ .noop ∧
        (g = .tick → (childSpec (M := M) (P := P) (Nonce := Nonce)).vx.Tickp st)
    · have hrb := Bridge.rTr_base_global (M := M) (P := P) crypto codec qy hb
      have hjn := EdgeStepAll.joinNodes_global pcall0 crypto codec st
        (rTr crypto codec tr qy) hlive g hrb
      refine .inr ⟨_, Bridge.nextState_extra_global pcall0 crypto codec st qy hb
        hmove.1 hmove.2, ?_⟩
      rw [Bridge.nextState_nodes_global pcall0 crypto codec st qy hb]
      exact hjn.symm
    · left
      by_cases hn : g = .noop
      · subst hn; exact Bridge.nextState_noop pcall0 crypto codec st qy hb
      · have ht : g = .tick ∧
            ¬ (childSpec (M := M) (P := P) (Nonce := Nonce)).vx.Tickp st := by
          by_contra hc
          apply hmove
          refine ⟨hn, fun hg => ?_⟩
          by_contra ht
          exact hc ⟨hg, ht⟩
        obtain ⟨rfl, ht⟩ := ht
        exact KeptInvar.nextState_tick_refused pcall0 crypto codec st qy hb ht

theorem deadline_keep_join (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P) (hI : ChainEdgeInvar pcall0 codec st)
    (hs : st.stable = true) (ctr : RefStep.ChildTr M P Nonce) (u : View)
    (e : AbstractHotStuffView.ExtraState P) (he : st.extra u = some e)
    (hvs : e.vstable = true) (T : Nat) (hT : e.vdeadline = some T)
    (hnd : ¬ AbstractHotStuffView.AllNewViewDelivered
      (viewNodes (joinNodes pcall0 crypto codec st ctr) u)) :
    ∃ e' T', joinExtra pcall0 crypto codec st ctr u = some e' ∧ e'.vdeadline = some T' ∧
      T' ≤ T := by
  have hlive : LiveViews st := hI.2.2.2.1
  obtain ⟨e', he', hc⟩ := KeptInvar.joinExtra_at' pcall0 crypto codec st ctr u e he
  rcases hc with rfl | ⟨d, c, l, node, hb, hn, rfl⟩
  · exact ⟨_, T, he', hT, le_rfl⟩
  · have hnv : (AbstractHotStuffView.summarize st.time st.delay
        (viewNodes (joinNodes pcall0 crypto codec st ctr) u)).nvdelivered = false := by
      simp [AbstractHotStuffView.summarize, hnd]
    rw [← KeptInvar.nextNodes_join pcall0 crypto codec st hlive ctr u e he d c l node hb hn]
      at hnv
    have hm := LiveOpenK.proxy_msent pcall0 codec st hI u e he (by simp [hT]) node
    have hp : decide (AbstractHotStuffView.NextViewProtocolStable
        (AbstractHotStuffView.proxy (stAt st u e) node) (KeptInvar.vtrK crypto codec st ctr u))
        = true := decide_eq_true (by
      unfold AbstractHotStuffView.NextViewProtocolStable
      exact Or.inl ⟨hvs, Or.inl hs⟩)
    obtain ⟨T', h1, h2⟩ := nvd_keep (AbstractHotStuffView.proxy (stAt st u e) node) _
      (KeptInvar.vtrK crypto codec st ctr u) _ hnv hs hp hm T hT
    refine ⟨_, T', he', ?_, h2⟩
    simp only [AbstractHotStuffView.nextExtra, hb]
    exact h1

def DeadlineAcquire (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ st tr q, RefAssemble.StepPremise pcall0 params crypto codec st tr q →
    st.stable = true → SyncOk st → FrontierBounded st →
    AbstractChain.NoGapFrom (istate codec st).nodes (frontier st) →
    FrontierBounded (nextState pcall0 crypto codec st tr q) →
    ∀ u, frontier st ≤ u → frontier (nextState pcall0 crypto codec st tr q) = u →
    VStable st u →
    ¬ AbstractHotStuffView.MajoritySent (viewNodes st.nodes u) →
    AbstractHotStuffView.MajoritySent
        (viewNodes (nextState pcall0 crypto codec st tr q).nodes u) →
    ¬ AbstractHotStuffView.AllNewViewDelivered
        (viewNodes (nextState pcall0 crypto codec st tr q).nodes u) →
      ∃ T, ((nextState pcall0 crypto codec st tr q).extra u).bind (·.vdeadline) = some T ∧
        StartBound (nextState pcall0 crypto codec st tr q) (u + 1) T

theorem deadlineStep_of (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (hA : DeadlineAcquire pcall0 params crypto codec) :
    LiveOpenI.DeadlineStep pcall0 params crypto codec := by
  intro st tr q hP hs hsy hF hng hF' u hu e hvs hpre hms' hnd
  by_cases hms : AbstractHotStuffView.MajoritySent (viewNodes st.nodes u)
  swap
  · exact hA st tr q hP hs hsy hF hng hF' u hu e hvs hms hms' hnd
  have hI : ChainEdgeInvar pcall0 codec st := hP.1
  have hlive : LiveViews st := hI.2.2.2.1
  obtain ⟨T, hT, hSB⟩ : ∃ T, (st.extra u).bind (·.vdeadline) = some T ∧
      StartBound st (u + 1) T := by
    rcases hpre with hq | h
    · exact absurd (existsSent_of_majority _ hms) hq
    · exact h hms
  obtain ⟨ex, hex, hvx⟩ := hvs
  rw [hex] at hT
  have hT' : ex.vdeadline = some T := by simpa using hT
  have hSB' := LiveOpenH.startBound_step pcall0 crypto codec st tr q hlive (u + 1) T hSB
  rcases next_join_or_same pcall0 crypto codec st tr q hlive with he | ⟨ctr, hx, hn⟩
  · refine ⟨T, ?_, hSB'⟩
    rw [he, hex]; exact hT
  · rw [hn] at hnd
    obtain ⟨e', T', h1, h2, h3⟩ :=
      deadline_keep_join pcall0 crypto codec st hI hs ctr u ex hex hvx T hT' hnd
    refine ⟨T', ?_, LiveOpenE.startBound_mono _ _ h3 hSB'⟩
    rw [hx, h1]; simp [h2]

end LiveOpenO

end ChainRestriction
