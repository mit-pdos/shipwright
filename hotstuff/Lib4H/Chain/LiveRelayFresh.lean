import Lib4H.Chain.LiveRelayStep

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace LiveRelayFresh

open LiveRelay LiveOpenD LiveOpenA LiveRelayStep

variable {M P Nonce : Type}

theorem relayEntryQuiet_holds (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : RelayEntryQuiet pcall0 params crypto codec := by
  intro st tr qy w hps _ _ hF hPend _ _ hpost
  obtain ⟨⟨hinv, hqv, -⟩, hp⟩ := hps
  obtain ⟨⟨-, -, -, -, T, -, -, -, -, -, -, -, -, hSB, hT⟩, hq⟩ := hPend
  rcases LiveOpenG.sentCases pcall0 crypto codec st tr qy hinv.2.2.2.1 _ hpost with h |
    ⟨id, n, e, x, c, l, hn, he, hx, hvb, hv⟩
  · exact hq h
  have hvx : viewNode n (frontier st) = x := by simp [viewNode, hx]
  have hhx : HonestNode (stAt st (frontier st) e).nodes id x :=
    honestNode_nodesOverNat st.nodes id n _ x hn hx
  have hT' := LiveOpenD.viewTimelyStep_vtrAt pcall0 crypto codec st tr qy (ctx0 M P Nonce)
    hinv hF hqv hp.2.2.2.2.2.1 hp.2.2.2.2.2.2 he hvb hhx
  have hq' : ¬ AbstractHotStuffView.ExistsSent (stAt st (frontier st) e).nodes := by
    show ¬ AbstractHotStuffView.ExistsSent (ProofBuilder.nodesOverNat st.nodes (frontier st))
    rw [← viewNodes_eq_nodesOverNat st.nodes (frontier st) (hinv.2.2.2.1 (frontier st)).2]
    exact hq
  have hvn : HonestNode (viewNodes st.nodes (frontier st)) id (viewNode n (frontier st)) := by
    have h0 : st.nodes[id]? = some (some n) := hn
    show (viewNodes st.nodes (frontier st))[id]? = some (some (viewNode n (frontier st)))
    simp [viewNodes, h0, viewNode]
  have hclk : (viewNode n (frontier st)).time ≤ st.time := by
    rw [hinv.2.2.2.2.clocks id n hn (frontier st)]
    exact hinv.2.2.2.2.clocksBehind id n hn
  refine LiveOpenF.quiet_local _ crypto _ (stAt st (frontier st) e) x _ hq'
    (fun h => hq (LiveOpenF.existsSent_of' hvn (hvx ▸ h))) (hvx ▸ hclk) ?_ hT' hv
  intro hep
  have hsb := hSB id n hn
  rw [hvx, if_pos hep] at hsb
  show st.time ≤ x.start + AbstractHotStuffView.committingTimer st.delay
  exact Nat.le_trans hT (Nat.le_trans hsb (Nat.add_le_add_left (LiveOpenG.slack_le_timer _) _))

theorem relayEntryQuiet_holdsP (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (p : NodeID)
    (hps : LivePending.PendStepP pcall0 params crypto codec st tr qy p (frontier st))
    (hF : FrontierBounded st) (hPend : PendingR st (frontier st)) :
    Quiet (nextState pcall0 crypto codec st tr qy) (frontier st) := by
  intro hpost
  obtain ⟨⟨hinv, hqv, -⟩, hp⟩ := hps
  obtain ⟨⟨-, -, -, -, T, -, -, -, -, -, -, -, -, hSB, hT⟩, hq⟩ := hPend
  rcases LiveOpenG.sentCases pcall0 crypto codec st tr qy hinv.2.2.2.1 _ hpost with h |
    ⟨id, n, e, x, c, l, hn, he, hx, hvb, hv⟩
  · exact hq h
  have hvx : viewNode n (frontier st) = x := by simp [viewNode, hx]
  have hhx : HonestNode (stAt st (frontier st) e).nodes id x :=
    honestNode_nodesOverNat st.nodes id n _ x hn hx
  have hT' := LiveOpenD.viewTimelyStep_vtrAtP pcall0 crypto codec st tr qy (ctx0 M P Nonce)
    hinv hF hqv (LiveRegion.liveStepP_toCore hp.2.2.2.2.2.2.1) hp.2.2.2.2.2.2.2 he hvb hhx
  have hq' : ¬ AbstractHotStuffView.ExistsSent (stAt st (frontier st) e).nodes := by
    show ¬ AbstractHotStuffView.ExistsSent (ProofBuilder.nodesOverNat st.nodes (frontier st))
    rw [← viewNodes_eq_nodesOverNat st.nodes (frontier st) (hinv.2.2.2.1 (frontier st)).2]
    exact hq
  have hvn : HonestNode (viewNodes st.nodes (frontier st)) id (viewNode n (frontier st)) := by
    have h0 : st.nodes[id]? = some (some n) := hn
    show (viewNodes st.nodes (frontier st))[id]? = some (some (viewNode n (frontier st)))
    simp [viewNodes, h0, viewNode]
  have hclk : (viewNode n (frontier st)).time ≤ st.time := by
    rw [hinv.2.2.2.2.clocks id n hn (frontier st)]
    exact hinv.2.2.2.2.clocksBehind id n hn
  refine LiveOpenF.quiet_local _ crypto _ (stAt st (frontier st) e) x _ hq'
    (fun h => hq (LiveOpenF.existsSent_of' hvn (hvx ▸ h))) (hvx ▸ hclk) ?_ hT' hv
  intro hep
  have hsb := hSB id n hn
  rw [hvx, if_pos hep] at hsb
  show st.time ≤ x.start + AbstractHotStuffView.committingTimer st.delay
  exact Nat.le_trans hT (Nat.le_trans hsb (Nat.add_le_add_left (LiveOpenG.slack_le_timer _) _))

theorem pendingR_exit_of (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (hL : RelayEntryProposes pcall0 params crypto codec) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (w : View)
    (hps : LivePending.PendStep pcall0 params crypto codec st tr qy w) (hs : st.stable = true)
    (hy : SyncOk st) (hF : FrontierBounded st) (hP : PendingR st (frontier st))
    (hfr : frontier (nextState pcall0 crypto codec st tr qy) = frontier st)
    (hE : LeaderEntered (nextState pcall0 crypto codec st tr qy) (frontier st)) :
    RegionAt (nextState pcall0 crypto codec st tr qy) (frontier st) :=
  pendingR_exit pcall0 params crypto codec hL (relayEntryQuiet_holds pcall0 params crypto codec)
    st tr qy w hps hs hy hF hP hfr hE

def ArriveNotLeft (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ atask (st : State P) tr qy, LiveOpenE.ArrNF pcall0 params crypto codec atask st tr qy →
    ∀ (e : AbstractHotStuffView.ExtraState P) (d : NodeID) (c : HotStuffViewAPI.Context)
      (l : EnumeratedNetwork.LocalTransition Nonce) (node : AbstractHotStuffView.Node),
    st.extra (frontier st + 1) = some e →
    (LiveRegion.vtrAt crypto codec (ctx0 M P Nonce) st (rTr crypto codec tr qy).base
      (rTr crypto codec tr qy).abs (frontier st + 1)).base = .local_ d c l →
    HonestNode (stAt st (frontier st + 1) e).nodes d node → ¬ c.left () = true

theorem noPropose_arrive (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (atask : AbstractChain.Task) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (h : LiveOpenE.ArrNF pcall0 params crypto codec atask st tr qy)
    (hno : ¬ LeaderEntered (nextState pcall0 crypto codec st tr qy) (frontier st + 1))
    (exc : AbstractHotStuffView.ExtraState P) (hexc : st.extra (frontier st + 1) = some exc)
    (d' : NodeID) (c : HotStuffViewAPI.Context) (l' : EnumeratedNetwork.LocalTransition Nonce)
    (node : AbstractHotStuffView.Node)
    (hvb : (LiveRegion.vtrAt crypto codec (ctx0 M P Nonce) st (rTr crypto codec tr qy).base
      (rTr crypto codec tr qy).abs (frontier st + 1)).base = .local_ d' c l')
    (hn : HonestNode (stAt st (frontier st + 1) exc).nodes d' node) :
    ¬ AbstractHotStuffView.HonestSendTransitionOk (pcallAt pcall0 codec (frontier st + 1)) crypto
        (AbstractHotStuffView.proxy (stAt st (frontier st + 1) exc) node)
        (LiveRegion.vtrAt crypto codec (ctx0 M P Nonce) st (rTr crypto codec tr qy).base
          (rTr crypto codec tr qy).abs (frontier st + 1)) := by
  obtain ⟨hpre, -, -, -, hF, -, -, -, -, hPr⟩ := h
  have hlive : LiveViews st := hpre.1.2.2.2.1
  obtain ⟨id, hlead, lnode, hhon⟩ := hPr.1
  have hnone : (viewNode lnode (frontier st + 1)).eproof.isNone = true := by
    simp [LiveInvar.nobody_beyond_frontier st hF id lnode hhon _ (Nat.lt_succ_self _)]
  intro hhs
  unfold AbstractHotStuffView.HonestSendTransitionOk at hhs
  rw [hvb] at hhs
  cases l' with
  | interrupt =>
    obtain ⟨hdl, -, -, hpi⟩ := hhs
    obtain ⟨val, pay, oc, hci⟩ : ∃ val pay oc, c.interrupt () = .propose val pay oc := by
      revert hpi; cases c.interrupt () <;> simp
    have hdec := LiveOpenS.propose_decodes pcall0 params crypto codec st tr qy hpre
      (frontier st + 1) exc d' c .interrupt node hvb hn val pay oc hci
    have hlen : (viewNodes st.nodes (frontier st + 1)).length = st.nodes.length := by
      simp [viewNodes]
    have hdid : d' = id := by
      have hl := hlead
      simp only [leaderAt, hexc, Option.map_some, Option.some.injEq] at hl
      rw [hdl, ← hl]
      simp only [AbstractHotStuffView.proxy, stAt, nodesOverNat_eq hlive, hlen]
    subst hdid
    obtain ⟨x, n', hx, hvx, hn', hnext⟩ :=
      viewNode_next pcall0 crypto codec st tr qy hlive (frontier st + 1) exc hexc d' lnode hhon
    have hxh : HonestNode (stAt st (frontier st + 1) exc).nodes d' x :=
      honestNode_nodesOverNat st.nodes d' lnode (frontier st + 1) x hhon hx
    have hxn : x = node := by
      have h1 : (stAt st (frontier st + 1) exc).nodes[d']? = some (some x) := hxh
      have h2 : (stAt st (frontier st + 1) exc).nodes[d']? = some (some node) := hn
      rw [h1] at h2; simpa using h2
    subst hxn
    have hlt : d' < (stAt st (frontier st + 1) exc).nodes.length :=
      (List.getElem?_eq_some_iff.mp hxh).1
    have hL := leaderAt_next pcall0 crypto codec st tr qy hlive (frontier st + 1)
    apply hno
    intro id2 node2 hl2 hh2
    rw [hL, hlead] at hl2
    cases hl2
    rw [LiveOpenA.honest_unique hh2 hn', hnext]
    rw [hvx] at hnone
    obtain ⟨pp, hpp⟩ := Option.isSome_iff_exists.mp hdec
    simp only [AbstractHotStuffView.nextNode, hvb, hlt, and_self, if_true,
      RefNode.nextNodeLocal_eproof _ crypto _ _ _ hvb,
      AbstractHotStuffView.nextNodeEntryProof]
    simp [AbstractHotStuffView.proxy, hvb, hci, AbstractHotStuffView.proposalEntry, hpp]
    split_ifs with hh
    · exact hh
    · rfl
  | message cr src msg ps =>
    obtain ⟨hdl, -, -, hve, -⟩ := hhs
    have hlen : (viewNodes st.nodes (frontier st + 1)).length = st.nodes.length := by
      simp [viewNodes]
    have hdid : d' = id := by
      have hl := hlead
      simp only [leaderAt, hexc, Option.map_some, Option.some.injEq] at hl
      rw [hdl, ← hl]
      simp only [AbstractHotStuffView.proxy, stAt, nodesOverNat_eq hlive, hlen]
    subst hdid
    obtain ⟨x, n', hx, hvx, hn', hnext⟩ :=
      viewNode_next pcall0 crypto codec st tr qy hlive (frontier st + 1) exc hexc d' lnode hhon
    have hxh : HonestNode (stAt st (frontier st + 1) exc).nodes d' x :=
      honestNode_nodesOverNat st.nodes d' lnode (frontier st + 1) x hhon hx
    have hxn : x = node := by
      have h1 : (stAt st (frontier st + 1) exc).nodes[d']? = some (some x) := hxh
      have h2 : (stAt st (frontier st + 1) exc).nodes[d']? = some (some node) := hn
      rw [h1] at h2; simpa using h2
    subst hxn
    have hlt : d' < (stAt st (frontier st + 1) exc).nodes.length :=
      (List.getElem?_eq_some_iff.mp hxh).1
    have hL := leaderAt_next pcall0 crypto codec st tr qy hlive (frontier st + 1)
    apply hno
    intro id2 node2 hl2 hh2
    rw [hL, hlead] at hl2
    cases hl2
    rw [LiveOpenA.honest_unique hh2 hn', hnext]
    simp only [AbstractHotStuffView.nextNode, hvb, hlt, and_self, if_true,
      RefNode.nextNodeLocal_eproof _ crypto _ _ _ hvb]
    exact HotStuffViewRestriction.entered_of_voteEntersOnStep _ crypto _ _ hve
  | timeout _ => exact hhs.elim

theorem arriveFresh_of (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (hNL : ArriveNotLeft pcall0 params crypto codec) :
    ArriveFresh pcall0 params crypto codec := by
  intro atask st tr qy hN hLE exc' hexc'
  have hN0 := hN
  obtain ⟨hpre, -, hs, -, hF, -, -, -, -, hPr⟩ := hN
  have hinv : ChainEdgeInvar pcall0 codec st := hpre.1
  have hlive : LiveViews st := hpre.1.2.2.2.1
  obtain ⟨exc, hexc⟩ := Option.isSome_iff_exists.mp (hlive (frontier st + 1)).1
  obtain ⟨hcs, hsend⟩ := hPr.2.2.1 exc hexc
  have hquiet : Quiet st (frontier st + 1) := hPr.2.2.2.1
  obtain ⟨id, hlead, lnode, hhon⟩ := hPr.1
  cases hb : tr.base with
  | global g =>
    rw [KeptExtra.nextState_extra_global pcall0 crypto codec st qy hb, hexc] at hexc'
    cases hexc'
    exact ⟨hsend, hcs⟩
  | local_ d ctx l =>
    rw [Bridge.nextState_extra_local pcall0 crypto codec st qy hb] at hexc'
    obtain ⟨e', he', hcase⟩ :=
      joinExtra_at pcall0 crypto codec st (rTr crypto codec tr qy) (frontier st + 1) exc hexc
    rw [he'] at hexc'
    cases hexc'
    rcases hcase with rfl | ⟨d', c, l', node, xz, hvb, hn, rfl⟩
    · exact ⟨hsend, hcs⟩
    have hnp := noPropose_arrive pcall0 params crypto codec atask st tr qy hN0 hLE exc hexc
      d' c l' node hvb hn
    have hleft := hNL atask st tr qy hN0 exc d' c l' node hexc hvb hn
    have hlen : (viewNodes st.nodes (frontier st + 1)).length = st.nodes.length := by
      simp [viewNodes]
    have hlok : (AbstractHotStuffView.proxy (stAt st (frontier st + 1) exc) node).leaderok =
        true := by
      simp only [leaderAt, hexc, Option.map_some, Option.some.injEq] at hlead
      simp only [AbstractHotStuffView.proxy, decide_eq_true_eq, stAt,
        nodesOverNat_eq hinv.2.2.2.1]
      rw [hlen, hlead]
      exact ⟨_, LiveOpenK.honest_to_viewNodes hhon _⟩
    have hact : (AbstractHotStuffView.proxy (stAt st (frontier st + 1) exc) node).xz.active =
        true := by
      simp only [AbstractHotStuffView.proxy, AbstractHotStuffView.summarize,
        decide_eq_true_eq, stAt, nodesOverNat_eq hinv.2.2.2.1]
      rintro i ⟨x, hx, hep, -⟩
      obtain ⟨n, hn', rfl⟩ := LiveOpenG.honest_viewNodes hx
      simp [LiveInvar.nobody_beyond_frontier st hF i n hn' _ (Nat.lt_succ_self _)] at hep
    generalize LiveRegion.vtrAt crypto codec (ctx0 M P Nonce) st (rTr crypto codec tr qy).base
      (rTr crypto codec tr qy).abs (frontier st + 1) = vtr at hvb hnp ⊢
    have hmv : AbstractHotStuffView.MayVoteSend exc node c := by
      intro hh; simp [hsend] at hh
    have hns : AbstractHotStuffView.NotStoppedOk node c := by
      refine Or.inl ⟨fun hv => hquiet ?_, hleft⟩
      have hn' := hn
      simp only [stAt, nodesOverNat_eq hinv.2.2.2.1] at hn'
      exact existsSent_of hn' hv
    have hms : ¬ AbstractHotStuffView.MaliciousSendTransitionOk
        (AbstractHotStuffView.proxy (stAt st (frontier st + 1) exc) node) vtr := by
      intro hm
      unfold AbstractHotStuffView.MaliciousSendTransitionOk at hm
      rw [hvb] at hm
      cases l' <;> simp only at hm
      exact hm.1 hlok
    have hsn : (AbstractHotStuffView.proxy (stAt st (frontier st + 1) exc) node).extra.send =
        none := hsend
    have hns' : AbstractHotStuffView.nextSend (pcallAt pcall0 codec (frontier st + 1)) crypto
        (AbstractHotStuffView.proxy (stAt st (frontier st + 1) exc) node) vtr = none := by
      unfold AbstractHotStuffView.nextSend
      rw [if_neg (by simp [hsn]), if_neg hnp, if_neg hms, hsn]
    have hact' : ((AbstractHotStuffView.proxy (stAt st (frontier st + 1) exc) node).xz.active ||
        (!(AbstractHotStuffView.proxy (stAt st (frontier st + 1) exc) node).xz.committed &&
          exc.committing)) = true := by
      rw [hact]; rfl
    refine ⟨?_, ?_⟩
    · simp only [AbstractHotStuffView.nextExtra, hvb]
      split_ifs
      · exact hns'
      · exact hsn
    · simp only [AbstractHotStuffView.nextExtra, hvb, decide_eq_true_eq]
      unfold AbstractHotStuffView.NextCommitProtocolStable
      rw [hvb]
      dsimp only
      rw [ite_cond_eq_true _ _ (eq_true ⟨hcs, hact', fun _ => ⟨hns, hmv⟩⟩)]
      exact Or.inl hs

theorem arrive_pendingR_holds (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (hNL : ArriveNotLeft pcall0 params crypto codec)
    (atask : AbstractChain.Task) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hN : LiveOpenE.ArrNF pcall0 params crypto codec atask st tr qy)
    (hLE : ¬ LeaderEntered (nextState pcall0 crypto codec st tr qy) (frontier st + 1)) :
    PendingR (nextState pcall0 crypto codec st tr qy) (frontier st + 1) :=
  arrive_pendingR pcall0 params crypto codec (arriveFresh_of pcall0 params crypto codec hNL)
    atask st tr qy hN hLE

open LiveRegion LivePending in
theorem notLeft_vtrAt (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (c0 : JoinProgram.MapContext View HotStuffViewAPI.Context)
    (hinv : ChainEdgeInvar pcall0 codec st) (hfb : FrontierBounded st)
    (hq : ProofBuilder.QueryValidity crypto codec
      ((cVx M P Nonce).Qyp crypto codec pcall0) st tr.base qy)
    (hls : AbstractChain.LiveStepCore (interpretPrivateCall pcall0 codec) crypto
      (istate codec st) (aTr pcall0 crypto codec st tr qy))
    (u : View) (hu : frontier st ≤ u) {e : AbstractHotStuffView.ExtraState P}
    {d : NodeID} {c l}
    (hvb : (vtrAt crypto codec c0 st (rTr crypto codec tr qy).base
      (rTr crypto codec tr qy).abs u).base = .local_ d c l)
    {x : AbstractHotStuffView.Node} (hx : HonestNode (stAt st u e).nodes d x) :
    ¬ c.left () = true := by
  obtain ⟨n, hn, rfl⟩ := LiveLink.honest_view hinv.2.2.2.1 hx
  have hpres : st.nodes[d]? = some (some n) := hn
  have hvb' := hvb
  simp only [vtrAt] at hvb'
  obtain ⟨c1, l1, hw⟩ := ProofStep.baseTransitionAt_dest codec _ _ d c l hvb'
  have hr := wrapTransition_eq_local crypto codec c0 st _ d c1 l1 n hpres hw
  rcases hb : tr.base with g | ⟨d0, ctx, l0⟩
  · rw [Bridge.rTr_base_global crypto codec qy hb] at hr; cases hr
  · cases qy with
    | none =>
      rw [Bridge.rTr_base_local_none crypto codec hb] at hr
      simp only [EnumeratedNetwork.Transition.local_.injEq] at hr
      obtain ⟨rfl, -, -⟩ := hr
      have h1 := hq.1
      rw [hb] at h1
      obtain ⟨hlt, hs⟩ := ProofStep.honest_present st.nodes d0 n hn
      have : (none : Option Query).isSome = true :=
        h1.mp ⟨hlt, by simpa [List.getElem!_eq_getElem?_getD, hlt] using hs⟩
      cases this
    | some q =>
      have hr' := hr
      rw [Bridge.rTr_base_local crypto codec q hb] at hr'
      simp only [EnumeratedNetwork.Transition.local_.injEq] at hr'
      obtain ⟨rfl, -, -⟩ := hr'
      have hni := LiveLink.honest_istate_of codec st hn
      have hctx : AbstractChain.LiveContextCore (interpretPrivateCall pcall0 codec)
          (istate codec st) (interpretNode n) d0
          (EnumeratedNetwork.transitionEvent crypto tr.base) ctx := by
        unfold AbstractChain.LiveStepCore at hls
        simp only [aTr] at hls
        rw [hb] at hls
        rw [hb]
        exact hls _ hni
      have hwl := wrapTransition_local crypto codec c0 st d0
        (ChainImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q ctx) l0 n hpres
      have hb2 : (vtrAt crypto codec c0 st (rTr crypto codec tr (some q)).base
          (rTr crypto codec tr (some q)).abs u).base = JoinNetwork.baseTransitionAt codec
          (.local_ d0 (ChainImplementation.context codec
            (EnumeratedNetwork.transitionEvent crypto tr.base) q ctx) l0) u := by
        simp only [vtrAt]
        rw [Bridge.rTr_base_local crypto codec q hb, hwl]
      rw [hvb] at hb2
      have hc := ProofStep.baseTransitionAt_ctx codec _ _ _ u _ _ _ hb2.symm
      subst hc
      obtain ⟨-, hcur, -⟩ := hctx
      exact LiveLink.left_false_at_frontier codec _ q ctx
        (Nat.le_trans (LiveLink.curView_le_frontier codec st hfb hcur) hu)

def ArriveLive (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ atask (st : State P) tr qy, LiveOpenE.ArrNF pcall0 params crypto codec atask st tr qy →
    AbstractChain.LiveStepCore (interpretPrivateCall pcall0 codec) crypto
      (istate codec st) (LiveRegion.aTr pcall0 crypto codec st tr qy)

theorem arriveNotLeft_of_live (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (h : ArriveLive pcall0 params crypto codec) :
    ArriveNotLeft pcall0 params crypto codec := by
  intro atask st tr qy hN e d c l node _ hvb hn
  exact notLeft_vtrAt pcall0 crypto codec st tr qy (ctx0 M P Nonce) hN.1.1 hN.2.2.2.2.1
    hN.1.2.1 (h atask st tr qy hN) (frontier st + 1) (Nat.le_succ _) hvb hn

end LiveRelayFresh

end ChainRestriction
