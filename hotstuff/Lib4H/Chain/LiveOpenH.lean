import Lib4H.Chain.LiveTask
import Lib4H.Chain.LiveOpenA
import Lib4H.Chain.LiveOpenB
import Lib4H.Chain.LiveOpenC
import Lib4H.Chain.LiveOpenD
import Lib4H.Chain.LiveOpenE
import Lib4H.Chain.LiveOpenF

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace LiveOpenH

variable {M P Nonce : Type}

open LiveRegion LivePending LiveOpenE LiveOpenA

theorem nextNodeLocal_start' (pcall : AbstractHotStuffView.PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (sp : AbstractHotStuffView.StateProxy P) (trk : AbstractHotStuffView.Transition P Nonce) :
    (AbstractHotStuffView.nextNodeLocal pcall crypto codec sp trk).eproof.isSome = true →
    ((AbstractHotStuffView.nextNodeLocal pcall crypto codec sp trk).start = sp.node.start ∧
        sp.node.eproof.isSome = true) ∨
      ((AbstractHotStuffView.nextNodeLocal pcall crypto codec sp trk).start = sp.node.time ∧
        sp.node.eproof.isSome = false) := by
  have key : ∀ e : Option ViewProof, e.isSome = true →
      ((if sp.node.eproof.isNone = true ∧ e.isSome = true then sp.node.time
          else sp.node.start) = sp.node.start ∧ sp.node.eproof.isSome = true) ∨
      ((if sp.node.eproof.isNone = true ∧ e.isSome = true then sp.node.time
          else sp.node.start) = sp.node.time ∧ sp.node.eproof.isSome = false) := by
    intro e he
    by_cases h : sp.node.eproof.isNone = true
    · refine .inr ⟨by simp [h, he], ?_⟩
      cases hq : sp.node.eproof <;> simp_all
    · refine .inl ⟨by simp [h], ?_⟩
      cases hq : sp.node.eproof <;> simp_all
  unfold AbstractHotStuffView.nextNodeLocal
  dsimp only
  repeat' (first | exact fun h => .inl ⟨rfl, h⟩ | exact key _ | split)

theorem startBound_step (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hlive : LiveViews st) (w : View) (T : Nat)
    (h : StartBound st w T) :
    StartBound (nextState pcall0 crypto codec st tr qy) w T := by
  obtain ⟨hd, hns⟩ := nextState_shape pcall0 crypto codec st tr qy
  intro id n' hn'
  rw [hd]
  rcases hns with hq | hq
  · rw [hq] at hn'; exact h id n' hn'
  rw [hq] at hn'
  obtain ⟨n, hn, rfl⟩ := joinNodes_honest_pre pcall0 crypto codec st _ id n' hn'
  have hb := h id n hn
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (EdgeStepAll.live_record hlive hn w)
  have hid := (ProofStep.honest_present st.nodes id n hn).1
  have hvx : viewNode n w = x := InvarCtx.viewNode_of_some hx
  rw [hvx] at hb
  by_cases he' : (viewNode (joinNode pcall0 crypto codec st (rTr crypto codec tr qy) id n) w).eproof.isSome = true
  · rw [ite_eq_left he']
    cases hx' : joinNode pcall0 crypto codec st (rTr crypto codec tr qy) id n w with
    | none => simp [viewNode, hx', AbstractHotStuffView.initNode] at he'
    | some x' =>
      rw [InvarCtx.viewNode_of_some hx'] at he' ⊢
      obtain ⟨x0, e, hx0, -, hc⟩ :=
        joinNode_cases pcall0 crypto codec st _ id n w x' hx'
      rw [hx] at hx0; cases hx0
      rcases hc with rfl | ⟨sp, trk, hsp, -, rfl⟩
      · rw [ite_eq_left he'] at hb; exact hb
      · rcases nextNodeLocal_start' _ crypto _ sp trk he' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, hsp]; rw [hsp] at h2; rw [ite_eq_left h2] at hb; exact hb
        · rw [h1, hsp]; rw [hsp] at h2; rw [ite_eq_right (by simp [h2])] at hb; exact hb
  · rw [ite_eq_right he']
    have hold : ¬ (viewNode n w).eproof.isSome = true := fun hc =>
      he' (LiveInvar.joinNode_eproof_kept pcall0 crypto codec st _ id n w
        (by simpa [viewNode, hx] using (hlive w).1) hc)
    rw [hvx] at hold
    rw [ite_eq_right hold] at hb
    rw [joinNode_time pcall0 crypto codec st _ id n w x (hlive w).1 hx hid]
    exact le_trans hb (Nat.add_le_add_right
      (stepClock_ge (rTr crypto codec tr qy).base st.time id x.time) _)

theorem pendStartKept_holds (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : LiveOpenE.PendStartKept pcall0 params crypto codec := by
  intro st tr qy w hNF
  have hlive : LiveViews st := hNF.1.1.1.2.2.2.1
  exact startBound_step pcall0 crypto codec st tr qy hlive _ _ hNF.2.2.2.2.1.2.2.2.1

def ArriveMajority (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ atask st tr qy, ArrNF pcall0 params crypto codec atask st tr qy →
    Primed st (frontier st) →
    ¬ LeaderHeard (nextState pcall0 crypto codec st tr qy) (frontier st + 1) →
    AbstractHotStuffView.MajoritySent (viewNodes st.nodes (frontier st))

def ArriveDeadlineLe (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ atask st tr qy, ArrNF pcall0 params crypto codec atask st tr qy →
    Primed st (frontier st) →
    ¬ LeaderHeard (nextState pcall0 crypto codec st tr qy) (frontier st + 1) →
    ∀ T, (st.extra (frontier st)).bind (·.vdeadline) = some T →
      vdeadlineAt (nextState pcall0 crypto codec st tr qy) (frontier st) ≤ T

theorem arriveStart_holds (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (hM : ArriveMajority pcall0 params crypto codec)
    (hD : ArriveDeadlineLe pcall0 params crypto codec) :
    LiveOpenE.ArriveStart pcall0 params crypto codec := by
  intro atask st tr qy hNF hPr hL
  have hlive : LiveViews st := hNF.1.1.2.2.2.1
  have hng : AbstractChain.NoGapFrom (istate codec st).nodes (frontier st) := by
    have hap := hNF.2.1.1
    exact hap.2.2.2.1.mono (LiveRegion.w_le_frontier codec st hNF.2.2.2.2.1 hap.2.2.1)
  obtain ⟨T, hT, hSB⟩ := LiveInvar.deadline_of_guarded codec st hNF.2.2.2.2.1 hng
    hNF.1.1.2.2.2.2.consecutive _ (Nat.le_refl _) hPr.2.2.2.2 (hM atask st tr qy hNF hPr hL)
  exact startBound_mono _ _ (hD atask st tr qy hNF hPr hL T hT)
    (startBound_step pcall0 crypto codec st tr qy hlive _ _ hSB)

theorem latch_of (pcall : AbstractHotStuffView.PrivateCall P) (crypto : Cryptosystem Nonce)
    (sp : AbstractHotStuffView.StateProxy P) (vtr : AbstractHotStuffView.Transition P Nonce)
    (xz : AbstractHotStuffView.Summary) {d : NodeID} {c l} (hb : vtr.base = .local_ d c l)
    (hs : sp.stable = true) (hcs : sp.extra.cstable = true) (hsn : sp.extra.send = none)
    (hvp : sp.node.vproof.isNone = true →
      (AbstractHotStuffView.nextNodeViewProof pcall crypto sp vtr).isSome = true)
    {v : ViewValue} {pf : ViewProof}
    (hsend : AbstractHotStuffView.nextSend pcall crypto sp vtr = some (v, some pf))
    (hncs : AbstractHotStuffView.NextCommitProtocolStable pcall crypto sp vtr)
    (hsy : sp.xz.sync = true) (hac : sp.xz.active = true) (hes : sp.xz.esent = false) :
    (AbstractHotStuffView.nextExtra pcall crypto sp vtr xz).committing = true ∧
      (AbstractHotStuffView.nextExtra pcall crypto sp vtr xz).cstable = true ∧
      (AbstractHotStuffView.nextExtra pcall crypto sp vtr xz).send = some (v, some pf) := by
  have hS : (if (sp.node.vproof.isNone = true →
      (AbstractHotStuffView.nextNodeViewProof pcall crypto sp vtr).isSome = true)
      then AbstractHotStuffView.nextSend pcall crypto sp vtr else sp.extra.send) = some (v, some pf) := by
    rw [ite_eq_left hvp, hsend]
  refine ⟨?_, ?_, ?_⟩
  · simp only [AbstractHotStuffView.nextExtra, hb, decide_eq_true_eq]
    refine Or.inl ⟨hs, hcs, hncs, ⟨by simp [hsn], ?_, ?_⟩, hsy, hac, hes⟩ <;> rw [hS] <;> rfl
  · simp only [AbstractHotStuffView.nextExtra, hb, decide_eq_true_eq]
    exact hncs
  · simp only [AbstractHotStuffView.nextExtra, hb]
    exact hS

theorem slack_le_sync (d : Nat) : slack d ≤ AbstractHotStuffView.synchronizationTolerance d := by
  simp only [slack, AbstractHotStuffView.synchronizationTolerance]; omega

theorem slack_succ_le_timer (d : Nat) : slack d + 1 ≤ AbstractHotStuffView.committingTimer d := by
  simp only [slack, AbstractHotStuffView.committingTimer, AbstractHotStuffView.delayLowerBound,
    AbstractHotStuffView.synchronizationTolerance]
  omega

theorem sync_of (st : State P) (hlive : LiveViews st) (w : View) (T : Nat)
    (hSB : StartBound st w T) (ht : st.time ≤ T) :
    AbstractHotStuffView.NodesSynchronized st.time st.delay
      (ProofBuilder.nodesOverNat st.nodes w) := by
  intro id x hx
  rw [nodesOverNat_eq hlive] at hx
  obtain ⟨n, hn, rfl⟩ := honestNode_map.1 hx
  have h := hSB id n hn
  have h2 := slack_le_sync st.delay
  show (if (viewNode n w).eproof.isSome = true then
      st.time ≤ (viewNode n w).start + AbstractHotStuffView.synchronizationTolerance st.delay
    else st.time ≤ (viewNode n w).time + AbstractHotStuffView.synchronizationTolerance st.delay)
  by_cases hc : (viewNode n w).eproof.isSome = true
  · rw [ite_eq_left hc] at h ⊢; exact le_trans ht (le_trans h (Nat.add_le_add_left h2 _))
  · rw [ite_eq_right hc] at h ⊢; exact le_trans ht (le_trans h (Nat.add_le_add_left h2 _))

theorem active_of (st : State P) (hlive : LiveViews st) (w : View) (T : Nat)
    (hSB : StartBound st w T) (ht : st.time ≤ T) :
    AbstractHotStuffView.NoNodesTimedOut st.time st.delay
      (ProofBuilder.nodesOverNat st.nodes w) := by
  rintro id ⟨x, hx, he, hlt⟩
  rw [nodesOverNat_eq hlive] at hx
  obtain ⟨n, hn, rfl⟩ := honestNode_map.1 hx
  have h := hSB id n hn
  rw [ite_eq_left (show (viewNode n w).eproof.isSome = true from he)] at h
  have h2 := slack_succ_le_timer st.delay
  exact absurd (lt_of_lt_of_le hlt (le_trans ht h))
    (Nat.not_lt.2 (Nat.add_le_add_left (le_trans (Nat.le_succ _) h2) _))

theorem timersSafe_next (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hlive : LiveViews st) (w : View) (T : Nat)
    (hSB : StartBound st w T) (ht : st.time ≤ T) :
    ∀ id node, HonestNode (nextState pcall0 crypto codec st tr qy).nodes id node →
      (viewNode node w).eproof.isSome = true →
      (nextState pcall0 crypto codec st tr qy).time ≤ (viewNode node w).start +
        AbstractHotStuffView.committingTimer (nextState pcall0 crypto codec st tr qy).delay := by
  intro id node hn he
  have hSB' := startBound_step pcall0 crypto codec st tr qy hlive w T hSB id node hn
  rw [ite_eq_left he] at hSB'
  have ht' : (nextState pcall0 crypto codec st tr qy).time ≤ st.time + 1 := by
    by_cases hv : ValidTick (M := M) (Nonce := Nonce) st (rTr crypto codec tr qy)
    · rw [(time_nextState pcall0 crypto codec st tr qy).1 hv]
    · rw [(time_nextState pcall0 crypto codec st tr qy).2 hv]; exact Nat.le_succ _
  have h2 := slack_succ_le_timer (nextState pcall0 crypto codec st tr qy).delay
  exact le_trans ht' (le_trans (Nat.succ_le_succ (le_trans ht hSB'))
    (Nat.add_le_add_left h2 _))

def LatchStep (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (w : View) (e : AbstractHotStuffView.ExtraState P) : Prop :=
  ∃ d c l node xz,
      (vtrAt crypto codec (ctx0 M P Nonce) st (rTr crypto codec tr qy).base
        (rTr crypto codec tr qy).abs w).base = .local_ d c l ∧
      HonestNode (stAt st w e).nodes d node ∧
      (nextState pcall0 crypto codec st tr qy).extra w =
        some (AbstractHotStuffView.nextExtra (pcallAt pcall0 codec w) crypto
          (AbstractHotStuffView.proxy (stAt st w e) node)
          (vtrAt crypto codec (ctx0 M P Nonce) st (rTr crypto codec tr qy).base
            (rTr crypto codec tr qy).abs w) xz) ∧
      ((AbstractHotStuffView.proxy (stAt st w e) node).node.vproof.isNone = true →
        (AbstractHotStuffView.nextNodeViewProof (pcallAt pcall0 codec w) crypto
          (AbstractHotStuffView.proxy (stAt st w e) node)
          (vtrAt crypto codec (ctx0 M P Nonce) st (rTr crypto codec tr qy).base
            (rTr crypto codec tr qy).abs w)).isSome = true) ∧
      (∃ v pf, AbstractHotStuffView.nextSend (pcallAt pcall0 codec w) crypto
          (AbstractHotStuffView.proxy (stAt st w e) node)
          (vtrAt crypto codec (ctx0 M P Nonce) st (rTr crypto codec tr qy).base
            (rTr crypto codec tr qy).abs w) = some (v, some pf)) ∧
      AbstractHotStuffView.NextCommitProtocolStable (pcallAt pcall0 codec w) crypto
        (AbstractHotStuffView.proxy (stAt st w e) node)
        (vtrAt crypto codec (ctx0 M P Nonce) st (rTr crypto codec tr qy).base
          (rTr crypto codec tr qy).abs w)

theorem region_of (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hlive : LiveViews st) (hs : st.stable = true) (w : View) (T : Nat)
    (hSB : StartBound st w T) (ht : st.time ≤ T) (hq : Quiet st w)
    (hq' : Quiet (nextState pcall0 crypto codec st tr qy) w)
    (e : AbstractHotStuffView.ExtraState P) (hcs : e.cstable = true) (hsn : e.send = none)
    (hstep : LatchStep pcall0 crypto codec st tr qy w e) :
    RegionAt (nextState pcall0 crypto codec st tr qy) w := by
  refine ⟨?_, hq', timersSafe_next pcall0 crypto codec st tr qy hlive _ _ hSB ht⟩
  obtain ⟨d, c, l, node, xz, hb, -, hex', hvp, ⟨v, pf, hsend⟩, hncs⟩ := hstep
  have hes : ¬ AbstractHotStuffView.ExistsSent (ProofBuilder.nodesOverNat st.nodes w) := by
    rw [nodesOverNat_eq hlive]; exact hq
  obtain ⟨h1, h2, h3⟩ := latch_of _ crypto _ _ xz hb hs hcs hsn hvp hsend hncs
    (by simp [AbstractHotStuffView.proxy, AbstractHotStuffView.summarize, stAt,
      sync_of st hlive _ _ hSB ht])
    (by simp [AbstractHotStuffView.proxy, AbstractHotStuffView.summarize, stAt,
      active_of st hlive _ _ hSB ht])
    (by simp [AbstractHotStuffView.proxy, AbstractHotStuffView.summarize, stAt, hes])
  exact ⟨_, hex', h1, h2, v, pf, h3⟩

def HeardLeaderStep (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (w : View),
    PendStep pcall0 params crypto codec st tr qy w → st.stable = true → SyncOk st →
    FrontierBounded st → Pending st (frontier st) →
    frontier (nextState pcall0 crypto codec st tr qy) = frontier st →
    LeaderHeard (nextState pcall0 crypto codec st tr qy) (frontier st) →
    ∀ e, st.extra (frontier st) = some e →
    LatchStep pcall0 crypto codec st tr qy (frontier st) e

def HeardQuiet (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (w : View),
    PendStep pcall0 params crypto codec st tr qy w → st.stable = true → SyncOk st →
    FrontierBounded st → Pending st (frontier st) →
    frontier (nextState pcall0 crypto codec st tr qy) = frontier st →
    LeaderHeard (nextState pcall0 crypto codec st tr qy) (frontier st) →
    Quiet (nextState pcall0 crypto codec st tr qy) (frontier st)

theorem leaderProposesLatches_holds (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (hL : HeardLeaderStep pcall0 params crypto codec)
    (hQ : HeardQuiet pcall0 params crypto codec) :
    LivePending.LeaderProposesLatches pcall0 params crypto codec := by
  intro st tr qy w hps hs hy hF hP hfr hH
  have hlive : LiveViews st := hps.1.1.2.2.2.1
  have hP0 := hP
  obtain ⟨-, ⟨exc, exp, -, -, hexc, -, -, -, -, hsn, hcs, -, -⟩, -, hSB, ht, hq⟩ := hP
  exact region_of pcall0 crypto codec st tr qy hlive hs _ _ hSB ht hq
    (hQ st tr qy w hps hs hy hF hP0 hfr hH) exc hcs hsn
    (hL st tr qy w hps hs hy hF hP0 hfr hH exc hexc)

def ArriveHeardStep (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ atask st tr qy, ArrNF pcall0 params crypto codec atask st tr qy →
    LeaderEntered (nextState pcall0 crypto codec st tr qy) (frontier st + 1) →
    ∀ e, st.extra (frontier st + 1) = some e →
    LatchStep pcall0 crypto codec st tr qy (frontier st + 1) e

def ArriveHeardTimers (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ atask st tr qy, ArrNF pcall0 params crypto codec atask st tr qy →
    LeaderEntered (nextState pcall0 crypto codec st tr qy) (frontier st + 1) →
    ∃ T, StartBound st (frontier st + 1) T ∧ st.time ≤ T

theorem arriveHeardTimers_holds (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : ArriveHeardTimers pcall0 params crypto codec := by
  intro atask st tr qy hNF _hH
  obtain ⟨hpre, -, hs, hsy, hF, -⟩ := hNF
  have hI : ChainEdgeInvar pcall0 codec st := hpre.1
  refine ⟨st.time, ?_, Nat.le_refl _⟩
  intro id node hn
  have hne : (viewNode node (frontier st + 1)).eproof.isSome = false := by
    cases h : (viewNode node (frontier st + 1)).eproof.isSome with
    | false => rfl
    | true =>
      exact absurd (frontier_greatest st hF (frontier st + 1) ⟨id, node, hn, h⟩)
        (Nat.not_succ_le_self _)
  rw [if_neg (by simp [hne])]
  have hc := hI.2.2.2.2.clocks id node hn (frontier st + 1)
  have hy := hsy hs id node hn
  have h1 : (st.time : Nat) ≤ ((viewNode node (frontier st + 1)).time : Nat) + st.delay + 1 := by
    rw [hc]; exact hy
  show st.time ≤ (viewNode node (frontier st + 1)).time + (3 * st.delay + 3)
  exact Nat.le_trans h1 (by omega)

theorem arriveHeardRegion_holds (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (hL : ArriveHeardStep pcall0 params crypto codec)
    (hT : ArriveHeardTimers pcall0 params crypto codec)
    (hQ : LiveOpenE.ArriveQuiet pcall0 params crypto codec) :
    LiveOpenE.ArriveHeardRegion pcall0 params crypto codec := by
  intro atask st tr qy hNF hH
  have hlive : LiveViews st := hNF.1.1.2.2.2.1
  have hs : st.stable = true := hNF.2.2.1
  have hPr : LiveOpenE.PrimedG st (frontier st) := hNF.2.2.2.2.2.2.2.2.2
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (hlive (frontier st + 1)).1
  obtain ⟨hcs, hsn⟩ := hPr.2.2.1 e he
  obtain ⟨T, hSB, ht⟩ := hT atask st tr qy hNF hH
  exact region_of pcall0 crypto codec st tr qy hlive hs _ _ hSB ht hPr.2.2.2.1
    (hQ atask st tr qy hNF) e hcs hsn (hL atask st tr qy hNF hH e he)

end LiveOpenH

end ChainRestriction
