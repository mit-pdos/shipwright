import Lib4H.Chain.LiveTask
import Lib4H.Chain.LiveOpenA
import Lib4H.Chain.LiveOpenB
import Lib4H.Chain.LiveOpenC
import Lib4H.Chain.LiveOpenE
import Lib4H.Chain.LiveOpenF
import Lib4H.Chain.LiveOpenD

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace LiveOpenI

variable {M P Nonce : Type}

open LiveRegion LivePending LiveOpenA

theorem quiet_beyond_frontier (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (hinv : ChainEdgeInvar pcall0 codec st) (hF : FrontierBounded st)
    (u : View) (hu : frontier st < u) : Quiet st u := by
  intro hE
  unfold AbstractHotStuffView.ExistsSent AbstractHotStuffView.nodesSent Partition.count at hE
  generalize hL' : Dafny.Seq.gen _ _ = L at hE
  have hpos := (List.count_pos_iff (a := true) (l := L)).mp hE
  rw [← hL'] at hpos
  simp only [Dafny.Seq.gen, List.mem_ofFn] at hpos
  obtain ⟨i, hi⟩ := hpos
  have hi' : i.1 < st.nodes.length := by simpa [viewNodes] using i.2
  have hget : (viewNodes st.nodes u)[i.1]'i.2 =
      (st.nodes[i.1]'hi').map (fun n => viewNode n u) := by
    simp [viewNodes, viewNode]
  have hi2 : (((viewNodes st.nodes u)[i.1]'i.2).isSome &&
      ((viewNodes st.nodes u)[i.1]'i.2).get!.vcsent) = true := hi
  rw [hget] at hi2
  cases hn : st.nodes[i.1]'hi' with
  | none => simp [hn] at hi2
  | some n =>
    simp only [hn, Option.map_some, Option.isSome_some, Option.get!_some,
      Bool.true_and] at hi2
    have hh : HonestNode st.nodes i.1 n := by
      simp [HonestNode, List.getElem?_eq_getElem hi', hn]
    have hve := (hinv.2.2.2.2.clauses i.1 n hh).2.2.2.2.2 u
    have he := hve.2.2 hi2
    rw [LiveInvar.nobody_beyond_frontier st hF i.1 n hh u hu] at he
    cases he

theorem vstable_next (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hs : st.stable = true) (u : View) (hv : VStable st u) :
    VStable (nextState pcall0 crypto codec st tr qy) u := by
  obtain ⟨ex, hex, hvs⟩ := hv
  unfold VStable
  cases hb : tr.base with
  | global g =>
    rw [KeptExtra.nextState_extra_global pcall0 crypto codec st qy hb]
    exact ⟨ex, hex, hvs⟩
  | local_ d ctx l =>
    rw [Bridge.nextState_extra_local pcall0 crypto codec st qy hb]
    obtain ⟨e', he', hcase⟩ :=
      LiveOpenD.joinExtra_at pcall0 crypto codec st (rTr crypto codec tr qy) u ex hex
    refine ⟨e', he', ?_⟩
    rcases hcase with rfl | ⟨d', c, l', node, xz, hvb, hn, rfl⟩
    · exact hvs
    · simp only [AbstractHotStuffView.nextExtra, hvb, decide_eq_true_eq]
      unfold AbstractHotStuffView.NextViewProtocolStable
      exact Or.inl ⟨hvs, Or.inl hs⟩

def BeyondClean (st : State P) : Prop :=
  ∀ u, frontier st < u → VStable st u ∧
    (honestLeader st u → ∀ ex, st.extra u = some ex → ex.cstable = true ∧ ex.send = none)

def BeyondCleanInvar (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (View × M)) :
    Prop :=
  ∀ st, ChainEdgeInvar pcall0 codec st → FrontierBounded st → BeyondClean st

def TwoHonest (st : State P) : Prop :=
  ∃ i j ni nj, i ≠ j ∧ HonestNode st.nodes i ni ∧ HonestNode st.nodes j nj

def TwoHonestInvar (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (View × M)) :
    Prop :=
  ∀ st : State P, ChainEdgeInvar pcall0 codec st → TwoHonest st

def DeadlineStep (pcall0 : PrePrivateCall M P)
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

abbrev PrimedKeptS (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M)) : Prop :=
  LiveStepInvar.PrimedKept pcall0 params crypto codec

theorem primedKeptS_holds (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (hIK : RefAssemble.InvarKept pcall0 params crypto codec)
    (hBC : BeyondCleanInvar pcall0 codec)
    (hDS : DeadlineStep pcall0 params crypto codec) :
    PrimedKeptS pcall0 params crypto codec := by
  intro st tr q hP hs hsy hF hng hF' e hpr
  obtain ⟨hg, hvs, -, -, hdl⟩ := hpr
  have hinv' := hIK st tr q hP
  have hg' := (good_iff_next pcall0 crypto codec st tr q hP.1.2.2.2.1 _).2 hg
  refine ⟨hg', vstable_next pcall0 crypto codec st tr q hs _ hvs, ?_, ?_, ?_⟩
  · exact (hBC _ hinv' hF' (frontier st + 1) (by rw [e]; exact Nat.lt_succ_self _)).2 hg'.2.2
  · exact quiet_beyond_frontier pcall0 codec _ hinv' hF' _ (by rw [e]; exact Nat.lt_succ_self _)
  · exact hDS st tr q hP hs hsy hF hng hF' (frontier st) (Nat.le_refl _) e hvs
      (Or.inr (LiveInvar.deadline_of_guarded codec st hF hng hP.1.2.2.2.2.consecutive _
        (Nat.le_refl _) hdl))

theorem fresh_primed_holds (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (hIK : RefAssemble.InvarKept pcall0 params crypto codec)
    (hBC : BeyondCleanInvar pcall0 codec)
    (hDS : DeadlineStep pcall0 params crypto codec) :
    ∀ atask (st : State P)
      (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
      (qy : Option Query),
      LiveRotate.Pre pcall0 params crypto codec st tr qy →
      ¬ LiveRotate.Fair2 pcall0 params crypto codec atask st tr qy →
      st.stable = true → SyncOk st → FrontierBounded st →
      ¬ RegionAt st (frontier st) → ¬ PendingR st (frontier st) →
      FrontierBounded (nextState pcall0 crypto codec st tr qy) →
      frontier (nextState pcall0 crypto codec st tr qy) = frontier st + 1 →
      Good st (frontier st + 2) →
      Primed (nextState pcall0 crypto codec st tr qy) (frontier st + 1) := by
  intro atask st tr qy hpre hf2 hs hsy hF _ _ hF' e hg
  have hP : RefAssemble.StepPremise pcall0 params crypto codec st tr qy := hpre
  have hinv' := hIK st tr qy hP
  have hng : AbstractChain.NoGapFrom (istate codec st).nodes (frontier st) := by
    have hap := LiveRegion.nf_premise _ _ _ _ hf2
    exact hap.noGap.mono (LiveRegion.w_le_frontier codec st hF hap.someEntered)
  have hg' := (good_iff_next pcall0 crypto codec st tr qy hP.1.2.2.2.1 _).2 hg
  have hvs1 := (hBC st hP.1 hF (frontier st + 1) (Nat.lt_succ_self _)).1
  refine ⟨hg', vstable_next pcall0 crypto codec st tr qy hs _ hvs1, ?_, ?_, ?_⟩
  · exact (hBC _ hinv' hF' (frontier st + 1 + 1) (by rw [e]; exact Nat.lt_succ_self _)).2 hg'.2.2
  · exact quiet_beyond_frontier pcall0 codec _ hinv' hF' _ (by rw [e]; exact Nat.lt_succ_self _)
  · exact hDS st tr qy hP hs hsy hF hng hF' (frontier st + 1) (Nat.le_succ _) e
      hvs1 (Or.inl (quiet_beyond_frontier pcall0 codec st hP.1 hF _ (Nat.lt_succ_self _)))

end LiveOpenI

end ChainRestriction
