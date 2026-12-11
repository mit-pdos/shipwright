import Lib4H.Chain.LivePending
import Lib4H.Chain.LiveRegion
import Lib4H.Chain.LiveRotate
import Lib4H.Chain.LiveStepInvar
import Lib4H.Chain.Final

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace LiveTask

variable {M P Nonce : Type}

structure RotateOpen (st st' : State P) (cfair : Prop) : Prop where
  good_iff : ∀ g, Good st' g ↔ Good st g
  fresh_primed : FrontierBounded st' → frontier st' = frontier st + 1 →
    Good st (frontier st + 2) → Primed st' (frontier st + 1)
  arrive_pending : FrontierBounded st' → frontier st' = frontier st + 1 →
    Primed st (frontier st) →
    RegionAt st' (frontier st + 1) ∨ PendingR st' (frontier st + 1)
  fair_delivers : cfair → FrontierBounded st' → frontier st' = frontier st →
    ¬ Lacks st' (frontier st) (lagger st (frontier st))
  togo_bound : ∃ d, 2 ≤ d ∧ d < togoBound st ∧ Good st (frontier st + d)

def NewTaskCond (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ (atask : AbstractChain.Task) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query), (∀ w, atask ≠ .decideF w) →
    ProofBuilder.TransparentSemiReducedConditionsTransitionTaskAt crypto
      codec (cVx M P Nonce).ctx0 ChainImplementation.context
      (refinement pcall0 params crypto).Invar
      (refinement pcall0 params crypto).Less
      (refinement pcall0 params crypto).refst
      (refinement pcall0 params crypto).refn
      (refinement pcall0 params crypto).reftr
      (refinement pcall0 params crypto).measure
      ((cVx M P Nonce).extra' crypto codec pcall0)
      ((cVx M P Nonce).node' crypto codec pcall0)
      (cVx M P Nonce).Tickp
      ((cVx M P Nonce).Qyp crypto codec pcall0)
      ((cVx M P Nonce).Fair crypto codec pcall0)
      ((aVx M P Nonce).Fair crypto codec (interpretPrivateCall pcall0))
      (aCond crypto codec pcall0) atask st tr qy

structure LiveOpen (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop where
  votesEntered : ∀ st, ChainEdgeInvar pcall0 codec st → LiveStepInvar.VotesEntered codec st
  primedKept : LiveStepInvar.PrimedKept pcall0 params crypto codec
  rotate : ∀ atask (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query),
    LiveRotate.Pre pcall0 params crypto codec st tr qy →
    ¬ LiveRotate.Fair2 pcall0 params crypto codec atask st tr qy →
    st.stable = true → SyncOk st → FrontierBounded st →
    ¬ RegionAt st (frontier st) → ¬ PendingR st (frontier st) →
    RotateOpen st (nextState pcall0 crypto codec st tr qy)
      (LiveRotate.ChildFair pcall0 crypto codec st tr qy
        (.extraF (frontier st, .terminateF (lagger st (frontier st)))))
  frontierStays : LiveRegion.FrontierStays pcall0 crypto codec
  regionExtraKept : LiveRegion.RegionExtraKept pcall0 crypto codec
  quietKept : LiveRegion.QuietKept pcall0 crypto codec
  tickpAt : LiveRegion.TickpAt M P Nonce
  timersKeptLocal : LiveRegion.TimersKeptLocal pcall0 crypto codec
  uncommittedKept : LiveRegion.UncommittedKept pcall0 crypto codec
  pendingRFrontierKept : LivePending.PendingRFrontierKept pcall0 params crypto codec
  pendingRExit : LivePending.PendingRExit pcall0 params crypto codec
  pendingRKept : LivePending.PendingRKept pcall0 params crypto codec
  pendingRUnfair : LivePending.PendingRUnfair pcall0 crypto codec
  leaderIdKept : LivePending.LeaderIdKept pcall0 crypto codec
  newTasks : NewTaskCond pcall0 params crypto codec
  precommitVoters : KeptExtra.PrecommitVotersKept pcall0 params crypto codec

theorem entriesBounded_of (st : State P) (h : FrontierBounded st) : EntriesBounded st := by
  obtain ⟨-, B, hB⟩ := h
  exact ⟨B, fun id n u hn he => hB u ⟨id, n, hn, he⟩⟩

theorem syncKept_of (pcall0 : PrePrivateCall M P) (params : List (Option ChainAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (htier : LiveRegion.RegionTier st)
    (hok : LiveRegion.StepOk pcall0 crypto codec st tr qy) :
    (nextState pcall0 crypto codec st tr qy).stable = true ∧
    SyncOk (nextState pcall0 crypto codec st tr qy) ∧
    FrontierBounded (nextState pcall0 crypto codec st tr qy) := by
  obtain ⟨hs, hy, hF, -⟩ := htier
  have hP : RefAssemble.StepPremise pcall0 params crypto codec st tr qy := hok
  have hI' := StaticLawsThms.invarKept_of_view pcall0 params crypto codec st tr qy hP
  refine ⟨LivePending.stable_nextState pcall0 crypto codec st tr qy hs,
    LivePending.syncOk_kept pcall0 crypto codec st tr qy hP.1.2.2.2.1 hs hy, ?_⟩
  exact (LiveInvar.frontier_mono_nextState pcall0 crypto codec st tr qy hP.1.2.2.2.1 hF
    hI'.2.2.2.2.entriesBounded).1

theorem syncKept (pcall0 : PrePrivateCall M P) (params : List (Option ChainAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M)) :
    LiveRegion.SyncKept pcall0 crypto codec := fun st tr qy _ hN =>
  syncKept_of pcall0 params crypto codec st tr qy hN.1 hN.2.1

theorem rotateFacts (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (h : LiveOpen pcall0 params crypto codec)
    (atask : AbstractChain.Task) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hs : st.stable = true) (hy : SyncOk st)
    (hF : FrontierBounded st)
    (hr : ¬ RegionAt st (frontier st)) (hp : ¬ PendingR st (frontier st))
    (hpre : LiveRotate.Pre pcall0 params crypto codec st tr qy)
    (hf2 : ¬ LiveRotate.Fair2 pcall0 params crypto codec atask st tr qy) :
    LiveRotate.RotateFacts st (nextState pcall0 crypto codec st tr qy)
      (LiveRotate.ChildFair pcall0 crypto codec st tr qy
        (.extraF (frontier st, .terminateF (lagger st (frontier st))))) := by
  have hP : RefAssemble.StepPremise pcall0 params crypto codec st tr qy := hpre
  have hO := h.rotate atask st tr qy hpre hf2 hs hy hF hr hp
  have hng : AbstractChain.NoGapFrom (st.nodes.map fun o => o.map interpretNode) (frontier st) := by
    have hap := LiveRegion.nf_premise _ _ _ _ hf2
    have h4 : AbstractChain.NoGapFrom (istate codec st).nodes (frontier st) :=
      hap.noGap.mono (LiveRegion.w_le_frontier codec st hF hap.someEntered)
    rwa [istate_nodes] at h4
  exact
    { stable' := LivePending.stable_nextState pcall0 crypto codec st tr qy hs
      syncOk_kept := LivePending.syncOk_kept pcall0 crypto codec st tr qy hP.1.2.2.2.1 hs hy
      nodesLen := LiveStepInvar.nodes_length pcall0 crypto codec st tr qy
      good_iff := hO.good_iff
      noGap := hng
      frontier_step := fun hF' => by
        obtain ⟨-, h1, h2⟩ := LiveStepInvar.frontier_step pcall0 params crypto codec st tr qy hP
          (h.votesEntered st hP.1) hF (entriesBounded_of _ hF')
        rcases Nat.eq_or_lt_of_le h1 with e | e
        · exact Or.inl e.symm
        · exact Or.inr (Nat.le_antisymm h2 e)
      lack_mono := fun id hl => by
        obtain ⟨n', hn', -⟩ := hl
        obtain ⟨n, hn⟩ := LiveStepInvar.honest_pre pcall0 crypto codec st tr qy id n' hn'
        exact LiveInvar.lacks_frontier st hF hng id n hn
      primed_kept := fun hF' e hpr => h.primedKept st tr qy hP hs hy hF
        (by rw [istate_nodes]; exact hng) hF' e hpr
      fresh_primed := hO.fresh_primed
      arrive_pending := hO.arrive_pending
      fair_delivers := hO.fair_delivers
      togo_bound := hO.togo_bound }

theorem task_at (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (h : LiveOpen pcall0 params crypto codec)
    (atask : AbstractChain.Task) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) :
    LivePending.TaskAt pcall0 params crypto codec atask st tr qy := by
  by_cases hs : st.stable = true
  swap
  · exact LivePending.unstable_ok pcall0 params crypto codec atask st tr qy hs
  by_cases hy : SyncOk st
  swap
  · exact LivePending.unsync_ok pcall0 params crypto codec atask st tr qy hs hy
  by_cases hF : FrontierBounded st
  swap
  · exact LivePending.unbounded_ok pcall0 params crypto codec atask st tr qy hF
  by_cases hR : RegionAt st (frontier st)
  · exact LiveRegion.region_ok_final pcall0 params crypto codec
      (syncKept pcall0 params crypto codec) h.frontierStays h.regionExtraKept h.quietKept
      h.tickpAt h.timersKeptLocal h.uncommittedKept atask st tr qy ⟨hs, hy, hF, hR⟩
  by_cases hPd : PendingR st (frontier st)
  · exact LivePending.pendingR_ok pcall0 params crypto codec atask st tr qy
      h.pendingRFrontierKept h.pendingRExit h.pendingRKept h.pendingRUnfair h.leaderIdKept
      hs hy hF hR hPd
  exact LiveRotate.rotate_ok pcall0 params crypto codec atask st tr qy hs hy hF hR hPd
    (fun hpre hf2 => rotateFacts pcall0 params crypto codec h atask st tr qy hs hy hF hR hPd
      hpre hf2)

theorem task_of_open (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (h : LiveOpen pcall0 params crypto codec) :
    ProofBuilder.TransparentSemiReducedConditionsTransitionTask crypto
      codec (cVx M P Nonce).ctx0 ChainImplementation.context
      (refinement pcall0 params crypto).Invar
      (refinement pcall0 params crypto).Less
      (refinement pcall0 params crypto).refst
      (refinement pcall0 params crypto).refn
      (refinement pcall0 params crypto).reftr
      (refinement pcall0 params crypto).measure
      ((cVx M P Nonce).extra' crypto codec pcall0)
      ((cVx M P Nonce).node' crypto codec pcall0)
      (cVx M P Nonce).Tickp
      ((cVx M P Nonce).Qyp crypto codec pcall0)
      ((cVx M P Nonce).Fair crypto codec pcall0)
      ((aVx M P Nonce).Fair crypto codec (interpretPrivateCall pcall0))
      (aCond crypto codec pcall0) :=
  fun atask st tr qy => by
    cases atask with
    | decideF w => exact task_at pcall0 params crypto codec h (.decideF w) st tr qy
    | decideP w p => exact h.newTasks _ st tr qy (fun _ he => by cases he)
    | advanceF w => exact h.newTasks _ st tr qy (fun _ he => by cases he)

theorem stillOpen_of (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (h : LiveOpen pcall0 params crypto codec) :
    Final.StillOpen pcall0 params crypto codec :=
  ⟨task_of_open pcall0 params crypto codec h, h.precommitVoters⟩

theorem proof_ok_live [DecidableEq M]
    (hopen : ∀ (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
      (addr : EnumeratedNetwork.Addresses crypto.members)
      (codec : Codec.Bytes (View × M))
      (params : List (Option ChainAPI.Parameters)),
      ChainFrom (crypto.directory addr) params →
      LiveOpen pcall0 params crypto codec) :
    ProofBuilder.EdgeOk (proof (M := M) (P := P) (Nonce := Nonce)) :=
  Final.proof_ok_final fun pcall0 crypto addr codec params hc =>
    stillOpen_of pcall0 params crypto codec (hopen pcall0 crypto addr codec params hc)

theorem proof_from_live [DecidableEq M]
    (hopen : ∀ (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
      (addr : EnumeratedNetwork.Addresses crypto.members)
      (codec : Codec.Bytes (View × M))
      (params : List (Option ChainAPI.Parameters)),
      ChainFrom (crypto.directory addr) params →
      LiveOpen pcall0 params crypto codec) :
    ProofBuilderImplementation.EdgeFrom ChainFrom ViewsJoinFrom
      (proof (M := M) (P := P) (Nonce := Nonce)) :=
  Final.proof_from_final fun pcall0 crypto addr codec params hc =>
    stillOpen_of pcall0 params crypto codec (hopen pcall0 crypto addr codec params hc)

end LiveTask

end ChainRestriction
