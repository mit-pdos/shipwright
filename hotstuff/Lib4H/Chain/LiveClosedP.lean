import Lib4H.Chain.LiveTaskP
import Lib4H.Chain.LiveRelayKept
import Lib4H.Chain.LiveRelayAssemble

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace LiveClosedP

variable {M P Nonce : Type}

open LiveRotateP LiveTaskP

theorem timelyAt_mono {Pr : Type} {st : AbstractChain.State Pr}
    {tr : AbstractChain.Transition Pr Nonce} {w w' : View} (hw : w ≤ w')
    (h : AbstractChain.TimelyAt w st tr) : AbstractChain.TimelyAt w' st tr := by
  unfold AbstractChain.TimelyAt at h ⊢
  generalize tr.base = b at h ⊢
  cases b with
  | global _ => trivial
  | local_ dest ctx k =>
    intro node hn hc
    apply h node hn
    rcases hc with hc | ⟨u, hu, he⟩
    · exact Or.inl (Nat.le_trans hw hc)
    · exact Or.inr ⟨u, Nat.le_trans hw hu, he⟩

theorem apremiseP_frontier (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (p : NodeID) (w : View) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hF : FrontierBounded st)
    (h : LiveRegion.APremiseP (interpretPrivateCall pcall0 codec) crypto p w (istate codec st)
      (LiveRegion.aTr pcall0 crypto codec st tr qy)) :
    LiveRegion.APremiseP (interpretPrivateCall pcall0 codec) crypto p (frontier st)
      (istate codec st) (LiveRegion.aTr pcall0 crypto codec st tr qy) := by
  have hw := LiveRegion.w_le_frontier codec st hF h.2.2.1
  obtain ⟨h1, h2, -, h4, h5, h6, h7, h8⟩ := h
  obtain ⟨id, n, hn, he⟩ := frontier_spec st hF
  exact ⟨fun id node hn u hu => h1 id node hn u (Nat.le_trans hw hu),
    fun id node hn u hu => h2 id node hn u (Nat.le_trans hw hu),
    ⟨id, interpretNode n, LiveLink.honest_istate_of codec st hn, he⟩,
    h4.mono hw, h5, h6, h7, timelyAt_mono hw h8⟩

theorem pendingTierP_holds (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : PendingTierP pcall0 params crypto codec := by
  intro p w atask st tr qy hN hs hy hF hR hP
  have hpre := hN.1
  have hap := apremiseP_frontier pcall0 crypto codec p w st tr qy hF hN.2.1
  have hps : LivePending.PendStepP pcall0 params crypto codec st tr qy p (frontier st) :=
    ⟨hpre, hap⟩
  have hlive : LiveViews st := hpre.1.2.2.2.1
  have hm : measureP codec p atask st =
      ((2, 0), .extraF (frontier st, .relayF (leaderId st (frontier st)))) := by
    simp [measureP, hs, hy, hF, hR, hP]
  have hs' := LivePending.stable_nextState pcall0 crypto codec st tr qy hs
  have hy' := LivePending.syncOk_kept pcall0 crypto codec st tr qy hlive hs hy
  obtain ⟨hF', hW'⟩ := LiveOpenB.pendingRFrontierKept_holds pcall0 params crypto codec
    (LiveOpenC.votesEntered_holds pcall0 codec) (LiveOpenE.pendingRUncommitted_proved pcall0 codec)
    st tr qy hpre hs hy hF hP.2
  unfold GoalP
  rw [hm]
  have hreg : RegionAt (nextState pcall0 crypto codec st tr qy) (frontier st) →
      Orders.NatNat (measureP codec p atask (nextState pcall0 crypto codec st tr qy)).1
        (2, 0) := by
    intro hR'
    have hm' : (measureP codec p atask (nextState pcall0 crypto codec st tr qy)).1 = (1, 0) := by
      simp [measureP, hs', hy', hF', hW', hR']
    rw [hm']
    exact Or.inl (by show 1 < 2; omega)
  by_cases hE : LeaderEntered (nextState pcall0 crypto codec st tr qy) (frontier st)
  · exact .inl (hreg (LiveRelayAssemble.pendingR_exit_finalP pcall0 params crypto codec
      st tr qy p hps hs hy hF hP hW' hE))
  by_cases hR' : RegionAt (nextState pcall0 crypto codec st tr qy) (frontier st)
  · exact .inl (hreg hR')
  have hP' := LiveRelayKept.pendingR_kept_holdsP pcall0 params crypto codec st tr qy p
    ⟨hps, hs, hy, hF, hP, hW', hE⟩
  have hL := LiveRelay.leaderAt_next pcall0 crypto codec st tr qy hlive (frontier st)
  have hPP : PendingRP (nextState pcall0 crypto codec st tr qy) p (frontier st) :=
    ⟨hL.trans hP.1, hP'⟩
  have hm' : measureP codec p atask (nextState pcall0 crypto codec st tr qy) =
      ((2, 0), .extraF (frontier st,
        .relayF (leaderId (nextState pcall0 crypto codec st tr qy) (frontier st)))) := by
    simp [measureP, hs', hy', hF', hW', hR', hPP]
  have hLI : leaderId (nextState pcall0 crypto codec st tr qy) (frontier st) =
      leaderId st (frontier st) := by
    simp [leaderId, hL]
  rw [hm', hLI]
  exact .inr ⟨LiveRelay.pendingR_unfair pcall0 crypto codec st tr qy hlive hs hF hP.2 hE,
    rfl, rfl⟩

theorem liveP_closed (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (hA : ArrivePendingP pcall0 params crypto codec)
    (hR : RegionTierP pcall0 params crypto codec)
    (p : NodeID) (w : View) (atask : AbstractChain.Task) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hN : StepNFP pcall0 params crypto codec p w st tr qy) :
    GoalP pcall0 crypto codec p atask st tr qy :=
  taskP_at pcall0 params crypto codec hA hR (pendingTierP_holds pcall0 params crypto codec)
    p w atask st tr qy hN

open LiveRegion in
theorem measureP_region (codec : Codec.Bytes (View × M)) (p : NodeID)
    (task : AbstractChain.Task) (st : State P) (h : RegionTier st) :
    measureP codec p task st = ((1, 0), regionTask st) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp [measureP, h1, h2, h3, h4, regionTask]

open LiveRegion in
def RegionFairDeliversP (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ (st : State P) tr qy (p : NodeID) w, RegionTier st → StepOk pcall0 crypto codec st tr qy →
    APremiseP (interpretPrivateCall pcall0 codec) crypto p w (istate codec st)
      (aTr pcall0 crypto codec st tr qy) →
    ProofBuilder.Fair (cVx M P Nonce).Tickp ((cVx M P Nonce).Fair crypto codec pcall0)
      (regionTask st) st (rTr crypto codec tr qy) →
    AConclusion (interpretPrivateCall pcall0 codec) crypto w (istate codec st)
      (aTr pcall0 crypto codec st tr qy)

open LiveRegion in
def RegionKeptP (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ (st : State P) tr qy (p : NodeID) w (task : AbstractChain.Task), RegionTier st →
    StepOk pcall0 crypto codec st tr qy →
    APremiseP (interpretPrivateCall pcall0 codec) crypto p w (istate codec st)
      (aTr pcall0 crypto codec st tr qy) →
    ¬ AConclusion (interpretPrivateCall pcall0 codec) crypto w (istate codec st)
      (aTr pcall0 crypto codec st tr qy) →
    measureP codec p task (nextState pcall0 crypto codec st tr qy) = ((1, 0), regionTask st)

theorem regionTierP_of (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (hfair : RegionFairDeliversP pcall0 crypto codec)
    (hkept : RegionKeptP pcall0 crypto codec) : RegionTierP pcall0 params crypto codec := by
  intro p w atask st tr qy hN hs hy hF hRg
  have htier : LiveRegion.RegionTier st := ⟨hs, hy, hF, hRg⟩
  have hok : LiveRegion.StepOk pcall0 crypto codec st tr qy := hN.1
  unfold GoalP
  rw [measureP_region codec p atask st htier, hkept st tr qy p w atask htier hok hN.2.1 hN.2.2]
  exact .inr ⟨fun hf => hN.2.2 (hfair st tr qy p w htier hok hN.2.1 hf), rfl, rfl⟩

theorem liveP_closed' (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (hA : ArrivePendingP pcall0 params crypto codec)
    (hfair : RegionFairDeliversP pcall0 crypto codec) (hkept : RegionKeptP pcall0 crypto codec)
    (p : NodeID) (w : View) (atask : AbstractChain.Task) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hN : StepNFP pcall0 params crypto codec p w st tr qy) :
    GoalP pcall0 crypto codec p atask st tr qy :=
  liveP_closed pcall0 params crypto codec hA
    (regionTierP_of pcall0 params crypto codec hfair hkept) p w atask st tr qy hN

section RegionP
open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical
open LiveRegion

theorem uncommitted_lacksP (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (p : NodeID) (w : View) (htier : RegionTier st)
    (hp : APremiseP (interpretPrivateCall pcall0 codec) crypto p w (istate codec st)
      (aTr pcall0 crypto codec st tr qy)) :
    LacksCommit st (frontier st) (uncommitted st (frontier st)) := by
  by_cases h : ∃ id, LacksCommit st (frontier st) id
  · simp only [uncommitted, h, dif_pos]; exact Nat.find_spec h
  · exfalso
    obtain ⟨-, -, hF, ⟨ex, hex, -, -, v, pf, hsend⟩, -, -⟩ := htier
    obtain ⟨id, n, hn, -⟩ := frontier_spec st hF
    have hw := w_le_frontier codec st hF hp.2.2.1
    have hc := hp.1 id (interpretNode n) (LiveLink.honest_istate_of codec st hn)
      (frontier st) hw ⟨v, pf, by
        simp [istate, ProofBuilder.semiInterpretStateExtra, interpretExtra, hex, hsend]⟩
    apply h
    refine ⟨id, n, hn, ?_⟩
    simpa [interpretNode, interpretViewNode] using hc

def ChildCommitDeliversP (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ (st : State P) tr qy (p : NodeID) w c0 (e : AbstractHotStuffView.ExtraState P) node,
    RegionTier st → StepOk pcall0 crypto codec st tr qy →
    APremiseP (interpretPrivateCall pcall0 codec) crypto p w (istate codec st)
      (aTr pcall0 crypto codec st tr qy) →
    st.extra (frontier st) = some e →
    HonestNode (stAt st (frontier st) e).nodes (uncommitted st (frontier st)) node →
    (let vtr := vtrAt crypto codec c0 st (rTr crypto codec tr qy).base tr.abs
        (frontier st)
     match vtr.base with
     | .local_ dest ctx (.message ..) =>
       dest = uncommitted st (frontier st) ∧
       AbstractHotStuffView.CommitReceiveTransitionOk
         (JoinProgram.codecAt codec (frontier st)) (pcallAt pcall0 codec (frontier st))
         (AbstractHotStuffView.proxy (stAt st (frontier st) e) node) dest
         (EnumeratedNetwork.transitionEvent crypto vtr.base) ctx.unseal_
     | _ => False) →
    AConclusion (interpretPrivateCall pcall0 codec) crypto w (istate codec st)
      (aTr pcall0 crypto codec st tr qy)

theorem childCommitDeliversP (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : ChildCommitDeliversP pcall0 crypto codec := by
  intro st tr qy p w c0 e node htier hok hp hex hx hmatch
  obtain ⟨-, -, hF, ⟨ex, hex', -, -, v, pf, hsend⟩, -, -⟩ := id htier
  rw [hex] at hex'; cases hex'
  have hinv := hok.1
  have hlive : LiveViews st := hinv.2.2.2.1
  have hmore : ChainMoreInvar pcall0 codec st := hinv.2.2.2.2
  simp only at hmatch
  split at hmatch
  case h_2 => exact hmatch.elim
  rename_i d' c cr src msg ps hb'
  obtain ⟨rfl, hcr⟩ := hmatch
  obtain ⟨n, hn, rfl⟩ := LiveLink.honest_view hlive hx
  have hpres : st.nodes[uncommitted st (frontier st)]? = some (some n) := hn
  simp only [vtrAt] at hb'
  obtain ⟨c1, l1, hw⟩ := ProofStep.baseTransitionAt_dest codec _ _ _ c _ hb'
  have hr := wrapTransition_eq_local crypto codec c0 st _ _ c1 l1 n hpres hw
  rcases hb : tr.base with g | ⟨d, ctx, l⟩
  · rw [Bridge.rTr_base_global crypto codec qy hb] at hr; cases hr
  cases qy with
  | none =>
    rw [Bridge.rTr_base_local_none crypto codec hb] at hr
    simp only [EnumeratedNetwork.Transition.local_.injEq] at hr
    obtain ⟨rfl, -, -⟩ := hr
    have h1 := hok.2.1.1
    rw [hb] at h1
    obtain ⟨hlt, hs⟩ := ProofStep.honest_present st.nodes _ n hn
    have : (none : Option Query).isSome = true :=
      h1.mp ⟨hlt, by simpa [List.getElem!_eq_getElem?_getD, hlt] using hs⟩
    cases this
  | some q =>
  have hr' := hr
  rw [Bridge.rTr_base_local crypto codec q hb] at hr'
  simp only [EnumeratedNetwork.Transition.local_.injEq] at hr'
  obtain ⟨rfl, rfl, rfl⟩ := hr'
  have hwl := wrapTransition_local crypto codec c0 st _
    (ChainImplementation.context codec
      (EnumeratedNetwork.transitionEvent crypto tr.base) q ctx) l n hpres
  rw [Bridge.rTr_base_local crypto codec q hb, hwl] at hb'
  rcases ProofStep.baseTransitionAt_local_cases codec _ _ l (frontier st) with
    h1 | ⟨t, -, h1⟩ | ⟨cr', src', msg', ps', kmsg, rfl, hd, hk, h1⟩ | h1 <;>
    rw [h1] at hb' <;> simp only [EnumeratedNetwork.Transition.local_.injEq,
      reduceCtorEq] at hb'
  all_goals try (obtain ⟨-, -, h⟩ := hb'; cases h; done)
  obtain ⟨-, rfl, rfl, rfl, rfl, rfl⟩ := hb'
  have hev : EnumeratedNetwork.transitionEvent crypto
      (vtrAt crypto codec c0 st (rTr crypto codec tr (some q)).base tr.abs (frontier st)).base =
      EnumeratedNetwork.transitionEvent crypto tr.base := by
    simp only [vtrAt]; rw [hr, hwl, h1, hb]; rfl
  rw [hev, LiveLink.context_kctx] at hcr
  have hqv : ChildQueryValid pcall0 crypto codec st (uncommitted st (frontier st))
      (EnumeratedNetwork.transitionEvent crypto tr.base) q := by
    have := hok.2.1.2 q rfl
    rw [hb] at this ⊢
    exact this
  have hl := viewChangeLocalized_of hqv hmore.params
  have hcc := commitCorr_of hqv hlive hmore.params hinv.2.1 hinv.2.2.1 hmore.decodes
  have hevt' : EnumeratedNetwork.transitionEvent crypto tr.base =
      .message msg (EnumeratedNetwork.signMessages crypto ps src) := by rw [hb]; rfl
  have hmv : (codec.dec msg).map (·.1) = some (frontier st) := by rw [hd, ← hk]; rfl
  have hcs := (hcc n hn msg _ (frontier st) e ctx.toReads hevt' hmv hex).mpr (by
    rw [unseal_eq hqv hl]; exact hcr)
  unfold AConclusion
  simp only [aTr]
  rw [hb]
  refine ⟨interpretNode n, LiveLink.honest_istate_of codec st hn, frontier st,
    w_le_frontier codec st hF hp.2.2.1, ⟨v, pf, by
      simp [istate, ProofBuilder.semiInterpretStateExtra, interpretExtra, hex, hsend]⟩,
    Or.inl ?_⟩
  rw [← hb]
  exact hcs

theorem regionFairDeliversP_of (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (hdel : ChildCommitDeliversP pcall0 crypto codec) :
    RegionFairDeliversP pcall0 crypto codec := by
  intro st tr qy p w htier hok hp hf
  obtain ⟨hstab, -, hF, ⟨ex, hex, hcom, hcs, v, pf, hsend⟩, -, -⟩ := id htier
  obtain ⟨c0, hv⟩ := childFair_unfold pcall0 crypto codec st tr qy hex hf
  have hlk := uncommitted_lacksP pcall0 crypto codec st tr qy p w htier hp
  obtain ⟨⟨node, hn⟩, hcc⟩ := childPremise_of st hok.1.2.2.2.1 ex hlk
  have hls := viewLiveStep_vtrAtCore pcall0 crypto codec st tr qy c0 hok.1 hF hok.2.1
    (liveStepP_toCore hp.2.2.2.2.2.2.1) hex
  refine hdel st tr qy p w c0 ex node htier hok hp hex hn ?_
  exact hv node hn ⟨hcc node hn, by simp [stAt, hsend], by simp [stAt, hsend],
    hcom, hcs, hstab, hls⟩

end RegionP

theorem liveP_closed'' (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (hA : ArrivePendingP pcall0 params crypto codec)
    (hkept : RegionKeptP pcall0 crypto codec)
    (p : NodeID) (w : View) (atask : AbstractChain.Task) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hN : StepNFP pcall0 params crypto codec p w st tr qy) :
    GoalP pcall0 crypto codec p atask st tr qy :=
  liveP_closed' pcall0 params crypto codec hA
    (regionFairDeliversP_of pcall0 crypto codec (childCommitDeliversP pcall0 crypto codec))
    hkept p w atask st tr qy hN

end LiveClosedP

end ChainRestriction
