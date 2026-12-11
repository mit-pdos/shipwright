import Lib4H.Chain.LiveLink
import Lib4H.Chain.LiveInvar
import Lib4H.Chain.RefProof
import Lib4H.Chain.LiveRegion

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace LivePending

variable {M P Nonce : Type}

abbrev TaskAt (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (atask : AbstractChain.Task) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) : Prop :=
  ProofBuilder.TransparentSemiReducedConditionsTransitionTaskAt crypto
    codec (cVx M P Nonce).ctx0 ChainImplementation.context
    (refinement pcall0 params crypto).Invar
    (refinement pcall0 params crypto).Less
    (refinement pcall0 params crypto).refst
    (refinement pcall0 params crypto).refn
    (refinement pcall0 params crypto).reftr
    measureOld
    ((cVx M P Nonce).extra' crypto codec pcall0)
    ((cVx M P Nonce).node' crypto codec pcall0)
    (cVx M P Nonce).Tickp
    ((cVx M P Nonce).Qyp crypto codec pcall0)
    ((cVx M P Nonce).Fair crypto codec pcall0)
    (fun atask st tr => fairOldA (interpretPrivateCall pcall0 codec) crypto atask st tr)
    (aCond crypto codec pcall0) atask st tr qy

theorem unstable_ok (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (atask : AbstractChain.Task) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hs : ¬ st.stable = true) :
    TaskAt pcall0 params crypto codec atask st tr qy := by
  intro _
  exact Or.inl (LiveRegion.fair_of_imp fun hp => absurd hp.stable hs)

theorem unbounded_ok (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (atask : AbstractChain.Task) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hb : ¬ FrontierBounded st) :
    TaskAt pcall0 params crypto codec atask st tr qy := by
  intro hpre
  refine Or.inl (LiveRegion.fair_of_imp fun hp => ?_)
  have hinv : ChainEdgeInvar pcall0 codec st := hpre.1
  obtain ⟨B, hB⟩ := hinv.2.2.2.2.entriesBounded
  exact (hb ⟨⟨_, LiveLink.someEnteredAt_of_istate codec st hp.someEntered⟩,
    B, fun u ⟨id, n, hn, he⟩ => hB id n u hn he⟩).elim

def ValidTick (st : State P)
    (tr : AbstractNetwork.Transition Context Nonce (ExtraTransition P)) : Prop :=
  ProofBuilder.Fair (cVx M P Nonce).Tickp (fun (_ : Unit) _ _ => True) .tickF st tr

theorem stable_nextState (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hs : st.stable = true) :
    (nextState pcall0 crypto codec st tr qy).stable = true := by
  unfold nextState ProofBuilder.next
  dsimp only
  split_ifs
  · exact hs
  · rcases (rTr crypto codec tr qy).base with g | ⟨d, c, l⟩
    · cases g <;> first | rfl | exact hs
    · exact hs

theorem time_nextState (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) :
    (ValidTick (M := M) (Nonce := Nonce) st (rTr crypto codec tr qy) →
      (nextState pcall0 crypto codec st tr qy).time = st.time + 1) ∧
    (¬ ValidTick (M := M) (Nonce := Nonce) st (rTr crypto codec tr qy) →
      (nextState pcall0 crypto codec st tr qy).time = st.time) := by
  unfold nextState ProofBuilder.next ValidTick ProofBuilder.Fair
  dsimp only
  rcases (rTr crypto codec tr qy).base with g | ⟨d, c, l⟩
  · cases g <;> simp_all
  · simp

theorem measure_le_six (codec : Codec.Bytes (View × M)) (atask : AbstractChain.Task)
    (st : State P) (hs : st.stable = true) (hy : SyncOk st) :
    (measure codec atask st).1.1 ≤ 6 := by
  unfold measure
  simp only [hs, hy, not_true_eq_false, ↓reduceIte]
  split_ifs <;> simp

theorem stepClock_ge {C NN : Type} (b : EnumeratedNetwork.Transition C NN) (now : Runtime.Time)
    (id : NodeID) (t : Runtime.Time) : t ≤ stepClock b now id t := by
  unfold stepClock
  split
  · split_ifs <;> first | exact le_max_right _ _ | exact le_rfl
  · exact le_rfl

theorem nextState_shape (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) :
    (nextState pcall0 crypto codec st tr qy).delay = st.delay ∧
    ((nextState pcall0 crypto codec st tr qy).nodes = st.nodes ∨
      (nextState pcall0 crypto codec st tr qy).nodes =
        joinNodes pcall0 crypto codec st (rTr crypto codec tr qy)) := by
  unfold nextState ProofBuilder.next
  dsimp only
  split_ifs
  · exact ⟨rfl, .inl rfl⟩
  · rcases (rTr crypto codec tr qy).base with g | ⟨d, c, l⟩
    · cases g <;> exact ⟨rfl, .inl rfl⟩
    · exact ⟨rfl, .inr rfl⟩

theorem syncOk_tick (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hlive : LiveViews st) (hs : st.stable = true)
    (hvt : ValidTick (M := M) (Nonce := Nonce) st (rTr crypto codec tr qy)) :
    SyncOk (nextState pcall0 crypto codec st tr qy) := by
  obtain ⟨hm, htk⟩ := hvt
  have hb := ProofBuilderImplementation.eq_tick_of_match _ hm
  have heq : nextState pcall0 crypto codec st tr qy =
      { st with extra := joinExtra pcall0 crypto codec st (rTr crypto codec tr qy),
                time := st.time + 1 } := by
    unfold nextState ProofBuilder.next
    simp [hb, htk]
    rfl
  rw [heq]
  intro _ id n hn
  have h0 : Dafny.IMap.Mem st.extra 0 := by simpa [Dafny.IMap.Mem] using (hlive 0).1
  have hh : HonestNode (ProofBuilder.nodesOverNat st.nodes 0) id (viewNode n 0) := by
    rw [nodesOverNat_eq hlive]; exact honestNode_map.2 ⟨n, hn, rfl⟩
  have := ((htk 0 h0).2.1 hs id (viewNode n 0) hh).1
  change st.time ≤ (viewNode n 0).time + st.delay at this
  change st.time + 1 ≤ (viewNode n 0).time + st.delay + 1
  exact Nat.succ_le_succ this

theorem syncOk_kept (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hlive : LiveViews st) (hs : st.stable = true)
    (hy : SyncOk st) : SyncOk (nextState pcall0 crypto codec st tr qy) := by
  by_cases hvt : ValidTick (M := M) (Nonce := Nonce) st (rTr crypto codec tr qy)
  · exact syncOk_tick pcall0 crypto codec st tr qy hlive hs hvt
  · have ht := (time_nextState pcall0 crypto codec st tr qy).2 hvt
    obtain ⟨hd, hns⟩ := nextState_shape pcall0 crypto codec st tr qy
    intro _ id n' hn'
    rw [ht, hd]
    rcases hns with h | h
    · rw [h] at hn'; exact hy hs id n' hn'
    · rw [h] at hn'
      obtain ⟨n, hn, rfl⟩ := joinNodes_honest_pre pcall0 crypto codec st _ id n' hn'
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (EdgeStepAll.live_record hlive hn 0)
      have hid := (ProofStep.honest_present st.nodes id n hn).1
      rw [joinNode_time pcall0 crypto codec st _ id n 0 x (hlive 0).1 hx hid]
      have h1 := hy hs id n hn
      have h2 := stepClock_ge (rTr crypto codec tr qy).base st.time id x.time
      have h3 : (viewNode n 0).time = x.time := by simp [viewNode, hx]
      rw [h3] at h1
      exact Nat.le_trans h1 (Nat.add_le_add_right (Nat.add_le_add_right h2 _) _)

theorem unsync_ok (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (atask : AbstractChain.Task) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hs : st.stable = true) (hy : ¬ SyncOk st) :
    TaskAt pcall0 params crypto codec atask st tr qy := by
  intro hpre
  have hlive : LiveViews st := hpre.1.2.2.2.1
  have hm : measure codec atask st = ((8, 0), .tickF) := by
    simp [measure, hs, hy]
  have hs' := stable_nextState pcall0 crypto codec st tr qy hs
  show _ ∨ Orders.NatNat (measure codec atask (nextState pcall0 crypto codec st tr qy)).1
      (measure codec atask st).1 ∨
    (¬ ProofBuilder.Fair (cVx M P Nonce).Tickp ((cVx M P Nonce).Fair crypto codec pcall0)
        (measure codec atask st).2 st (rTr crypto codec tr qy) ∧
      (measure codec atask st).1 = (measure codec atask (nextState pcall0 crypto codec st tr qy)).1 ∧
      (measure codec atask st).2 = (measure codec atask (nextState pcall0 crypto codec st tr qy)).2)
  rw [hm]
  by_cases hy' : SyncOk (nextState pcall0 crypto codec st tr qy)
  · have := measure_le_six codec atask _ hs' hy'
    exact .inr (.inl (Or.inl (by simp only; omega)))
  · have hm' : measure codec atask (nextState pcall0 crypto codec st tr qy) =
        ((8, 0), .tickF) := by simp [measure, hs', hy']
    refine .inr (.inr ⟨fun hf => hy' (syncOk_tick pcall0 crypto codec st tr qy hlive hs hf),
      by rw [hm'], by rw [hm']⟩)

def TickBelowDeadline (M P Nonce : Type) : Prop :=
  ∀ (st : State P) (w : View), Pending st w → (cVx M P Nonce).Tickp st →
    st.time ≤ vdeadlineAt st (w - 1)

theorem tickBelowDeadline : TickBelowDeadline M P Nonce :=
  fun _ _ hP _ => hP.2.2.2.2.1

def LeaderHeard (st : State P) (w : View) : Prop :=
  ∀ id node, leaderAt st w = some id → HonestNode st.nodes id node →
    (viewNode node (w - 1)).nvrecv = true

def PendingFrontierKept (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query),
    RefAssemble.StepPremise pcall0 params crypto codec st tr qy →
    st.stable = true → SyncOk st →
    FrontierBounded st → Pending st (frontier st) →
    FrontierBounded (nextState pcall0 crypto codec st tr qy) ∧
      frontier (nextState pcall0 crypto codec st tr qy) = frontier st

def PendStep (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (w : View) : Prop :=
  RefAssemble.StepPremise pcall0 params crypto codec st tr qy ∧
  LiveRegion.APremise (interpretPrivateCall pcall0 codec) crypto w (istate codec st)
    (LiveRegion.aTr pcall0 crypto codec st tr qy)

def PendStepP (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (p : NodeID) (w : View) : Prop :=
  RefAssemble.StepPremise pcall0 params crypto codec st tr qy ∧
  LiveRegion.APremiseP (interpretPrivateCall pcall0 codec) crypto p w (istate codec st)
    (LiveRegion.aTr pcall0 crypto codec st tr qy)

theorem PendStep.toP {pcall0 : PrePrivateCall M P}
    {params : List (Option ChainAPI.Parameters)} {crypto : Cryptosystem Nonce}
    {codec : Codec.Bytes (View × M)} {st : State P}
    {tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P)}
    {qy : Option Query} {w : View} {p : NodeID} {node : Node}
    (hp : HonestNode st.nodes p node)
    (h : PendStep pcall0 params crypto codec st tr qy w) :
    PendStepP pcall0 params crypto codec st tr qy p w :=
  ⟨h.1, LiveRegion.APremise.toP ⟨_, LiveLink.honest_istate_of codec st hp⟩ h.2⟩

theorem PendStepP.core {pcall0 : PrePrivateCall M P}
    {params : List (Option ChainAPI.Parameters)} {crypto : Cryptosystem Nonce}
    {codec : Codec.Bytes (View × M)} {st : State P}
    {tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P)}
    {qy : Option Query} {w : View} {p : NodeID}
    (h : PendStepP pcall0 params crypto codec st tr qy p w) :
    AbstractChain.LiveStepCore (interpretPrivateCall pcall0 codec) crypto (istate codec st)
      (LiveRegion.aTr pcall0 crypto codec st tr qy) :=
  LiveRegion.liveStepP_toCore h.2.2.2.2.2.2.2.1

def LeaderProposesLatches (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (w : View),
    PendStep pcall0 params crypto codec st tr qy w → st.stable = true → SyncOk st →
    FrontierBounded st → Pending st (frontier st) →
    frontier (nextState pcall0 crypto codec st tr qy) = frontier st →
    LeaderHeard (nextState pcall0 crypto codec st tr qy) (frontier st) →
    RegionAt (nextState pcall0 crypto codec st tr qy) (frontier st)

def PendingKept (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (w : View),
    PendStep pcall0 params crypto codec st tr qy w → st.stable = true → SyncOk st →
    FrontierBounded st → Pending st (frontier st) →
    frontier (nextState pcall0 crypto codec st tr qy) = frontier st →
    ¬ LeaderHeard (nextState pcall0 crypto codec st tr qy) (frontier st) →
    ¬ (ValidTick (M := M) (Nonce := Nonce) st (rTr crypto codec tr qy) ∧
      st.time = vdeadlineAt st (frontier st - 1)) →
    Pending (nextState pcall0 crypto codec st tr qy) (frontier st) ∧
      vdeadlineAt (nextState pcall0 crypto codec st tr qy) (frontier st - 1) ≤
        vdeadlineAt st (frontier st - 1)

def PendingRFrontierKept (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query),
    RefAssemble.StepPremise pcall0 params crypto codec st tr qy →
    st.stable = true → SyncOk st →
    FrontierBounded st → PendingR st (frontier st) →
    FrontierBounded (nextState pcall0 crypto codec st tr qy) ∧
      frontier (nextState pcall0 crypto codec st tr qy) = frontier st

def PendingRExit (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (w : View),
    PendStep pcall0 params crypto codec st tr qy w → st.stable = true → SyncOk st →
    FrontierBounded st → PendingR st (frontier st) →
    frontier (nextState pcall0 crypto codec st tr qy) = frontier st →
    LeaderEntered (nextState pcall0 crypto codec st tr qy) (frontier st) →
    RegionAt (nextState pcall0 crypto codec st tr qy) (frontier st)

def PendingRKept (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (w : View),
    PendStep pcall0 params crypto codec st tr qy w → st.stable = true → SyncOk st →
    FrontierBounded st → PendingR st (frontier st) →
    frontier (nextState pcall0 crypto codec st tr qy) = frontier st →
    ¬ LeaderEntered (nextState pcall0 crypto codec st tr qy) (frontier st) →
    PendingR (nextState pcall0 crypto codec st tr qy) (frontier st)

def PendingRUnfair (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query), LiveViews st → st.stable = true →
    FrontierBounded st → PendingR st (frontier st) →
    ¬ LeaderEntered (nextState pcall0 crypto codec st tr qy) (frontier st) →
    ¬ ProofBuilder.Fair (cVx M P Nonce).Tickp
      ((cVx M P Nonce).Fair crypto codec pcall0)
      (.extraF (frontier st, .relayF (leaderId st (frontier st)))) st
      (rTr crypto codec tr qy)

def LeaderIdKept (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query), LiveViews st → ∀ w,
    leaderId (nextState pcall0 crypto codec st tr qy) w = leaderId st w

theorem pendingR_ok (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (atask : AbstractChain.Task) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query)
    (hFK : PendingRFrontierKept pcall0 params crypto codec)
    (hEx : PendingRExit pcall0 params crypto codec)
    (hK : PendingRKept pcall0 params crypto codec)
    (hU : PendingRUnfair pcall0 crypto codec)
    (hL : LeaderIdKept pcall0 crypto codec)
    (hs : st.stable = true) (hy : SyncOk st) (hF : FrontierBounded st)
    (hR : ¬ RegionAt st (frontier st)) (hP : PendingR st (frontier st)) :
    TaskAt pcall0 params crypto codec atask st tr qy := by
  intro hpre
  by_cases hap : LiveRegion.APremise (interpretPrivateCall pcall0 codec) crypto (LiveRegion.taskView atask)
      (istate codec st) (LiveRegion.aTr pcall0 crypto codec st tr qy)
  swap
  · exact Or.inl (LiveRegion.fair_of_imp fun h => absurd h hap)
  have hps : PendStep pcall0 params crypto codec st tr qy (LiveRegion.taskView atask) :=
    ⟨hpre, hap⟩
  have hlive : LiveViews st := hpre.1.2.2.2.1
  have hm : measure codec atask st =
      ((2, 0), .extraF (frontier st, .relayF (leaderId st (frontier st)))) := by
    simp [measure, hs, hy, hF, hR, hP]
  have hs' := stable_nextState pcall0 crypto codec st tr qy hs
  have hy' := syncOk_kept pcall0 crypto codec st tr qy hlive hs hy
  obtain ⟨hF', hW'⟩ := hFK st tr qy hpre hs hy hF hP
  show _ ∨ Orders.NatNat (measure codec atask (nextState pcall0 crypto codec st tr qy)).1
      (measure codec atask st).1 ∨
    (¬ ProofBuilder.Fair (cVx M P Nonce).Tickp ((cVx M P Nonce).Fair crypto codec pcall0)
        (measure codec atask st).2 st (rTr crypto codec tr qy) ∧
      (measure codec atask st).1 = (measure codec atask (nextState pcall0 crypto codec st tr qy)).1 ∧
      (measure codec atask st).2 = (measure codec atask (nextState pcall0 crypto codec st tr qy)).2)
  rw [hm]
  have hreg : RegionAt (nextState pcall0 crypto codec st tr qy) (frontier st) →
      Orders.NatNat (measure codec atask (nextState pcall0 crypto codec st tr qy)).1 (2, 0) := by
    intro hR'
    have hm' : (measure codec atask (nextState pcall0 crypto codec st tr qy)).1 = (1, 0) := by
      simp [measure, hs', hy', hF', hW', hR']
    rw [hm']
    exact Or.inl (by show 1 < 2; omega)
  by_cases hE : LeaderEntered (nextState pcall0 crypto codec st tr qy) (frontier st)
  · exact .inr (.inl (hreg (hEx st tr qy _ hps hs hy hF hP hW' hE)))
  by_cases hR' : RegionAt (nextState pcall0 crypto codec st tr qy) (frontier st)
  · exact .inr (.inl (hreg hR'))
  have hP' := hK st tr qy _ hps hs hy hF hP hW' hE
  have hm' : measure codec atask (nextState pcall0 crypto codec st tr qy) =
      ((2, 0), .extraF (frontier st, .relayF (leaderId (nextState pcall0 crypto codec st tr qy) (frontier st)))) := by
    simp [measure, hs', hy', hF', hW', hR', hP']
  rw [hm', hL st tr qy hlive]
  exact .inr (.inr ⟨hU st tr qy hlive hs hF hP hE, rfl, rfl⟩)

end LivePending

end ChainRestriction
