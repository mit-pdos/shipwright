import Lib4H.Chain.LiveRelay
import Lib4H.Chain.LiveOpenS

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace LiveRelayKept

open LiveRelay LiveOpenD LiveOpenA

variable {M P Nonce : Type}

theorem noPropose_relayCore (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query)
    (hPS1 : RefAssemble.StepPremise pcall0 params crypto codec st tr qy)
    (hP : PendingR st (frontier st))
    (hno : ¬ LeaderEntered (nextState pcall0 crypto codec st tr qy) (frontier st))
    (exc : AbstractHotStuffView.ExtraState P) (hexc : st.extra (frontier st) = some exc)
    (d' : NodeID) (c : HotStuffViewAPI.Context) (l' : EnumeratedNetwork.LocalTransition Nonce)
    (node : AbstractHotStuffView.Node)
    (hvb : (LiveRegion.vtrAt crypto codec (ctx0 M P Nonce) st (rTr crypto codec tr qy).base
      (rTr crypto codec tr qy).abs (frontier st)).base = .local_ d' c l')
    (hn : HonestNode (stAt st (frontier st) exc).nodes d' node) :
    ¬ AbstractHotStuffView.HonestSendTransitionOk (pcallAt pcall0 codec (frontier st)) crypto
        (AbstractHotStuffView.proxy (stAt st (frontier st) exc) node)
        (LiveRegion.vtrAt crypto codec (ctx0 M P Nonce) st (rTr crypto codec tr qy).base
          (rTr crypto codec tr qy).abs (frontier st)) := by
  have hlive : LiveViews st := hPS1.1.2.2.2.1
  obtain ⟨⟨exc0, id, lnode, R, T, hex0, hlead, hhon, hnone, -⟩, -⟩ := hP
  rw [hexc] at hex0
  cases hex0
  intro hhs
  unfold AbstractHotStuffView.HonestSendTransitionOk at hhs
  rw [hvb] at hhs
  cases l' with
  | interrupt =>
    obtain ⟨hdl, -, -, hpi⟩ := hhs
    obtain ⟨val, pay, oc, hci⟩ : ∃ val pay oc, c.interrupt () = .propose val pay oc := by
      revert hpi; cases c.interrupt () <;> simp
    have hdec := LiveOpenS.propose_decodes pcall0 params crypto codec st tr qy hPS1
      (frontier st) exc d' c .interrupt node hvb hn val pay oc hci
    have hlen : (viewNodes st.nodes (frontier st)).length = st.nodes.length := by
      simp [viewNodes]
    have hdid : d' = id := by
      have hl := hlead
      simp only [leaderAt, hexc, Option.map_some, Option.some.injEq] at hl
      rw [hdl, ← hl]
      simp only [AbstractHotStuffView.proxy, stAt, nodesOverNat_eq hlive, hlen]
    subst hdid
    obtain ⟨x, n', hx, hvx, hn', hnext⟩ :=
      viewNode_next pcall0 crypto codec st tr qy hlive (frontier st) exc hexc d' lnode hhon
    have hxh : HonestNode (stAt st (frontier st) exc).nodes d' x :=
      honestNode_nodesOverNat st.nodes d' lnode (frontier st) x hhon hx
    have hxn : x = node := by
      have h1 : (stAt st (frontier st) exc).nodes[d']? = some (some x) := hxh
      have h2 : (stAt st (frontier st) exc).nodes[d']? = some (some node) := hn
      rw [h1] at h2; simpa using h2
    subst hxn
    have hlt : d' < (stAt st (frontier st) exc).nodes.length :=
      (List.getElem?_eq_some_iff.mp hxh).1
    have hL := leaderAt_next pcall0 crypto codec st tr qy hlive (frontier st)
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
    have hlen : (viewNodes st.nodes (frontier st)).length = st.nodes.length := by
      simp [viewNodes]
    have hdid : d' = id := by
      have hl := hlead
      simp only [leaderAt, hexc, Option.map_some, Option.some.injEq] at hl
      rw [hdl, ← hl]
      simp only [AbstractHotStuffView.proxy, stAt, nodesOverNat_eq hlive, hlen]
    subst hdid
    obtain ⟨x, n', hx, hvx, hn', hnext⟩ :=
      viewNode_next pcall0 crypto codec st tr qy hlive (frontier st) exc hexc d' lnode hhon
    have hxh : HonestNode (stAt st (frontier st) exc).nodes d' x :=
      honestNode_nodesOverNat st.nodes d' lnode (frontier st) x hhon hx
    have hxn : x = node := by
      have h1 : (stAt st (frontier st) exc).nodes[d']? = some (some x) := hxh
      have h2 : (stAt st (frontier st) exc).nodes[d']? = some (some node) := hn
      rw [h1] at h2; simpa using h2
    subst hxn
    have hlt : d' < (stAt st (frontier st) exc).nodes.length :=
      (List.getElem?_eq_some_iff.mp hxh).1
    have hL := leaderAt_next pcall0 crypto codec st tr qy hlive (frontier st)
    apply hno
    intro id2 node2 hl2 hh2
    rw [hL, hlead] at hl2
    cases hl2
    rw [LiveOpenA.honest_unique hh2 hn', hnext]
    simp only [AbstractHotStuffView.nextNode, hvb, hlt, and_self, if_true,
      RefNode.nextNodeLocal_eproof _ crypto _ _ _ hvb]
    exact HotStuffViewRestriction.entered_of_voteEntersOnStep _ crypto _ _ hve
  | timeout _ => exact hhs.elim

theorem noPropose_relay (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (w : View) (h : PendRNF pcall0 params crypto codec st tr qy w)
    (exc : AbstractHotStuffView.ExtraState P) (hexc : st.extra (frontier st) = some exc)
    (d' : NodeID) (c : HotStuffViewAPI.Context) (l' : EnumeratedNetwork.LocalTransition Nonce)
    (node : AbstractHotStuffView.Node)
    (hvb : (LiveRegion.vtrAt crypto codec (ctx0 M P Nonce) st (rTr crypto codec tr qy).base
      (rTr crypto codec tr qy).abs (frontier st)).base = .local_ d' c l')
    (hn : HonestNode (stAt st (frontier st) exc).nodes d' node) :
    ¬ AbstractHotStuffView.HonestSendTransitionOk (pcallAt pcall0 codec (frontier st)) crypto
        (AbstractHotStuffView.proxy (stAt st (frontier st) exc) node)
        (LiveRegion.vtrAt crypto codec (ctx0 M P Nonce) st (rTr crypto codec tr qy).base
          (rTr crypto codec tr qy).abs (frontier st)) :=
  noPropose_relayCore pcall0 params crypto codec st tr qy h.1.1 h.2.2.2.2.1 h.2.2.2.2.2.2
    exc hexc d' c l' node hvb hn

theorem pendRSendKept_holds (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : PendRSendKept pcall0 params crypto codec := by
  intro st tr qy w h
  have h0 := h
  obtain ⟨⟨⟨hinv, hq, -⟩, hap⟩, hs, -, hF, hPend, -, -⟩ := h
  obtain ⟨⟨exc, id, lnode, R, T, hexc, hlead, hhon, -, -, hsend, hcs, -, hSB, htime⟩,
    hquiet⟩ := hPend
  cases hb : tr.base with
  | global g =>
    rw [KeptExtra.nextState_extra_global pcall0 crypto codec st qy hb]
    exact ⟨exc, hexc, hsend, hcs⟩
  | local_ d ctx l =>
    rw [Bridge.nextState_extra_local pcall0 crypto codec st qy hb]
    obtain ⟨e', he', hcase⟩ :=
      joinExtra_at pcall0 crypto codec st (rTr crypto codec tr qy) (frontier st) exc hexc
    refine ⟨e', he', ?_⟩
    rcases hcase with rfl | ⟨d', c, l', node, xz, hvb, hn, rfl⟩
    · exact ⟨hsend, hcs⟩
    have hT := viewTimelyStep_vtrAt pcall0 crypto codec st tr qy (ctx0 M P Nonce) hinv hF
      hq hap.liveStep hap.timely hexc hvb hn
    replace hT : AbstractHotStuffView.TimelyStep _ (LiveRegion.vtrAt crypto codec
        (ctx0 M P Nonce) st (rTr crypto codec tr qy).base (rTr crypto codec tr qy).abs
        (frontier st)) := hT
    have hnp := noPropose_relay pcall0 params crypto codec st tr qy w h0 exc hexc d' c l'
      node hvb hn
    have hlen : (viewNodes st.nodes (frontier st)).length = st.nodes.length := by
      simp [viewNodes]
    have hlok : (AbstractHotStuffView.proxy (stAt st (frontier st) exc) node).leaderok =
        true := by
      simp only [leaderAt, hexc, Option.map_some, Option.some.injEq] at hlead
      simp only [AbstractHotStuffView.proxy, decide_eq_true_eq, stAt,
        nodesOverNat_eq hinv.2.2.2.1]
      rw [hlen, hlead]
      exact ⟨_, LiveOpenK.honest_to_viewNodes hhon _⟩
    have hact : (AbstractHotStuffView.proxy (stAt st (frontier st) exc) node).xz.active =
        true := by
      simp only [AbstractHotStuffView.proxy, AbstractHotStuffView.summarize,
        decide_eq_true_eq, stAt, nodesOverNat_eq hinv.2.2.2.1]
      rintro i ⟨x, hx, hep, hlt⟩
      obtain ⟨n, hn', rfl⟩ := LiveOpenG.honest_viewNodes hx
      have hb' := hSB i n hn'
      rw [if_pos hep] at hb'
      simp only [AbstractHotStuffView.committingTimer, AbstractHotStuffView.delayLowerBound,
        slack] at hb' hlt
      have h3 : ¬ ((viewNode n (frontier st)).start + (st.delay + 3 * (3 * st.delay + 4) +
          AbstractHotStuffView.synchronizationTolerance st.delay + 1) < st.time) :=
        Nat.not_lt.mpr (le_trans htime (le_trans hb' (by omega)))
      exact h3 hlt
    generalize LiveRegion.vtrAt crypto codec (ctx0 M P Nonce) st (rTr crypto codec tr qy).base
      (rTr crypto codec tr qy).abs (frontier st) = vtr at hvb hT hnp ⊢
    have hmv : AbstractHotStuffView.MayVoteSend exc node c := by
      intro hh; simp [hsend] at hh
    have hns : AbstractHotStuffView.NotStoppedOk node c := by
      have hT' := hT
      unfold AbstractHotStuffView.TimelyStep at hT'
      rw [hvb] at hT'
      rcases hT' with ⟨hcc, -⟩ | ⟨-, hleft, -⟩
      · exact Or.inr hcc
      · refine Or.inl ⟨fun hv => hquiet ?_, hleft⟩
        have hn' := hn
        simp only [stAt, nodesOverNat_eq hinv.2.2.2.1] at hn'
        exact existsSent_of hn' hv
    have hms : ¬ AbstractHotStuffView.MaliciousSendTransitionOk
        (AbstractHotStuffView.proxy (stAt st (frontier st) exc) node) vtr := by
      intro hm
      unfold AbstractHotStuffView.MaliciousSendTransitionOk at hm
      rw [hvb] at hm
      cases l' <;> simp only at hm
      exact hm.1 hlok
    have hsn : (AbstractHotStuffView.proxy (stAt st (frontier st) exc) node).extra.send =
        none := hsend
    have hns' : AbstractHotStuffView.nextSend (pcallAt pcall0 codec (frontier st)) crypto
        (AbstractHotStuffView.proxy (stAt st (frontier st) exc) node) vtr = none := by
      unfold AbstractHotStuffView.nextSend
      rw [if_neg (by simp [hsn]), if_neg hnp, if_neg hms, hsn]
    have hact' : ((AbstractHotStuffView.proxy (stAt st (frontier st) exc) node).xz.active ||
        (!(AbstractHotStuffView.proxy (stAt st (frontier st) exc) node).xz.committed &&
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

theorem pendRQuietKept_holds (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : PendRQuietKept pcall0 params crypto codec := by
  intro st tr qy w hN hpost
  obtain ⟨⟨⟨hinv, hqv, -⟩, hp⟩, -, -, hF, hPend, -, -⟩ := hN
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

theorem pendRStartKept_holds (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : PendRStartKept pcall0 params crypto codec := by
  intro st tr qy w T hN hSB _
  exact LiveOpenH.startBound_step pcall0 crypto codec st tr qy hN.1.1.1.2.2.2.1 _ T hSB

theorem pendingR_kept_holds (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (w : View) (h : PendRNF pcall0 params crypto codec st tr qy w) :
    PendingR (nextState pcall0 crypto codec st tr qy) (frontier st) :=
  pendingR_kept pcall0 params crypto codec (pendRSendKept_holds pcall0 params crypto codec)
    (pendRStartKept_holds pcall0 params crypto codec)
    (pendRQuietKept_holds pcall0 params crypto codec) st tr qy w h

def PendRNFP (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (p : NodeID) : Prop :=
  LivePending.PendStepP pcall0 params crypto codec st tr qy p (frontier st) ∧
    st.stable = true ∧ SyncOk st ∧ FrontierBounded st ∧ PendingRP st p (frontier st) ∧
    frontier (nextState pcall0 crypto codec st tr qy) = frontier st ∧
    ¬ LeaderEntered (nextState pcall0 crypto codec st tr qy) (frontier st)

theorem pendRSendKept_holdsP (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (p : NodeID)
    (h : PendRNFP pcall0 params crypto codec st tr qy p) :
    ∃ exc, (nextState pcall0 crypto codec st tr qy).extra (frontier st) = some exc ∧
      exc.send = none ∧ exc.cstable = true := by
  have h0 := h
  obtain ⟨⟨⟨hinv, hq, -⟩, hap⟩, hs, -, hF, ⟨-, hPend⟩, -, -⟩ := h
  obtain ⟨⟨exc, id, lnode, R, T, hexc, hlead, hhon, -, -, hsend, hcs, -, hSB, htime⟩,
    hquiet⟩ := hPend
  cases hb : tr.base with
  | global g =>
    rw [KeptExtra.nextState_extra_global pcall0 crypto codec st qy hb]
    exact ⟨exc, hexc, hsend, hcs⟩
  | local_ d ctx l =>
    rw [Bridge.nextState_extra_local pcall0 crypto codec st qy hb]
    obtain ⟨e', he', hcase⟩ :=
      joinExtra_at pcall0 crypto codec st (rTr crypto codec tr qy) (frontier st) exc hexc
    refine ⟨e', he', ?_⟩
    rcases hcase with rfl | ⟨d', c, l', node, xz, hvb, hn, rfl⟩
    · exact ⟨hsend, hcs⟩
    have hT := viewTimelyStep_vtrAtP pcall0 crypto codec st tr qy (ctx0 M P Nonce) hinv hF
      hq (LiveRegion.liveStepP_toCore hap.2.2.2.2.2.2.1) hap.2.2.2.2.2.2.2 hexc hvb hn
    replace hT : AbstractHotStuffView.TimelyStep _ (LiveRegion.vtrAt crypto codec
        (ctx0 M P Nonce) st (rTr crypto codec tr qy).base (rTr crypto codec tr qy).abs
        (frontier st)) := hT
    have hnp := noPropose_relayCore pcall0 params crypto codec st tr qy h0.1.1 h0.2.2.2.2.1.2
      h0.2.2.2.2.2.2 exc hexc d' c l'
      node hvb hn
    have hlen : (viewNodes st.nodes (frontier st)).length = st.nodes.length := by
      simp [viewNodes]
    have hlok : (AbstractHotStuffView.proxy (stAt st (frontier st) exc) node).leaderok =
        true := by
      simp only [leaderAt, hexc, Option.map_some, Option.some.injEq] at hlead
      simp only [AbstractHotStuffView.proxy, decide_eq_true_eq, stAt,
        nodesOverNat_eq hinv.2.2.2.1]
      rw [hlen, hlead]
      exact ⟨_, LiveOpenK.honest_to_viewNodes hhon _⟩
    have hact : (AbstractHotStuffView.proxy (stAt st (frontier st) exc) node).xz.active =
        true := by
      simp only [AbstractHotStuffView.proxy, AbstractHotStuffView.summarize,
        decide_eq_true_eq, stAt, nodesOverNat_eq hinv.2.2.2.1]
      rintro i ⟨x, hx, hep, hlt⟩
      obtain ⟨n, hn', rfl⟩ := LiveOpenG.honest_viewNodes hx
      have hb' := hSB i n hn'
      rw [if_pos hep] at hb'
      simp only [AbstractHotStuffView.committingTimer, AbstractHotStuffView.delayLowerBound,
        slack] at hb' hlt
      have h3 : ¬ ((viewNode n (frontier st)).start + (st.delay + 3 * (3 * st.delay + 4) +
          AbstractHotStuffView.synchronizationTolerance st.delay + 1) < st.time) :=
        Nat.not_lt.mpr (le_trans htime (le_trans hb' (by omega)))
      exact h3 hlt
    generalize LiveRegion.vtrAt crypto codec (ctx0 M P Nonce) st (rTr crypto codec tr qy).base
      (rTr crypto codec tr qy).abs (frontier st) = vtr at hvb hT hnp ⊢
    have hmv : AbstractHotStuffView.MayVoteSend exc node c := by
      intro hh; simp [hsend] at hh
    have hns : AbstractHotStuffView.NotStoppedOk node c := by
      have hT' := hT
      unfold AbstractHotStuffView.TimelyStep at hT'
      rw [hvb] at hT'
      rcases hT' with ⟨hcc, -⟩ | ⟨-, hleft, -⟩
      · exact Or.inr hcc
      · refine Or.inl ⟨fun hv => hquiet ?_, hleft⟩
        have hn' := hn
        simp only [stAt, nodesOverNat_eq hinv.2.2.2.1] at hn'
        exact existsSent_of hn' hv
    have hms : ¬ AbstractHotStuffView.MaliciousSendTransitionOk
        (AbstractHotStuffView.proxy (stAt st (frontier st) exc) node) vtr := by
      intro hm
      unfold AbstractHotStuffView.MaliciousSendTransitionOk at hm
      rw [hvb] at hm
      cases l' <;> simp only at hm
      exact hm.1 hlok
    have hsn : (AbstractHotStuffView.proxy (stAt st (frontier st) exc) node).extra.send =
        none := hsend
    have hns' : AbstractHotStuffView.nextSend (pcallAt pcall0 codec (frontier st)) crypto
        (AbstractHotStuffView.proxy (stAt st (frontier st) exc) node) vtr = none := by
      unfold AbstractHotStuffView.nextSend
      rw [if_neg (by simp [hsn]), if_neg hnp, if_neg hms, hsn]
    have hact' : ((AbstractHotStuffView.proxy (stAt st (frontier st) exc) node).xz.active ||
        (!(AbstractHotStuffView.proxy (stAt st (frontier st) exc) node).xz.committed &&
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

theorem pendRQuietKept_holdsP (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (p : NodeID)
    (hN : PendRNFP pcall0 params crypto codec st tr qy p) :
    Quiet (nextState pcall0 crypto codec st tr qy) (frontier st) := by
  intro hpost
  obtain ⟨⟨⟨hinv, hqv, -⟩, hp⟩, -, -, hF, ⟨-, hPend⟩, -, -⟩ := hN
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

theorem pendingR_kept_holdsP (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (p : NodeID)
    (h : PendRNFP pcall0 params crypto codec st tr qy p) :
    PendingR (nextState pcall0 crypto codec st tr qy) (frontier st) := by
  have h0 := h
  obtain ⟨hPS, hst, -, -, ⟨-, hP⟩, -, hno⟩ := h
  have hlive : LiveViews st := hPS.1.1.2.2.2.1
  obtain ⟨⟨exc, id, node, R, T, hex, hlead, hhon, hnone, hR, -, -, hRT, hSB, htime⟩, -⟩ := hP
  obtain ⟨exc', hex', hsend', hcs'⟩ := pendRSendKept_holdsP pcall0 params crypto codec st tr qy p h0
  obtain ⟨x, n', hx, hvx, hn', hnext⟩ :=
    viewNode_next pcall0 crypto codec st tr qy hlive (frontier st) exc hex id node hhon
  have hL := leaderAt_next pcall0 crypto codec st tr qy hlive (frontier st)
  have hnone' : ∀ m, HonestNode (nextState pcall0 crypto codec st tr qy).nodes id m →
      (viewNode m (frontier st)).eproof.isNone = true := by
    intro m hm
    cases hc : (viewNode m (frontier st)).eproof with
    | none => rfl
    | some p =>
      exfalso; apply hno
      intro id2 node2 hl2 hh2
      rw [hL, hlead] at hl2
      cases hl2
      rw [LiveOpenA.honest_unique hh2 hm, hc]; rfl
  obtain ⟨R', hR', hle⟩ := relay_kept pcall0 crypto codec st tr qy hlive hst (frontier st)
    exc exc' hex hex' id node hhon hnone hR hnone'
  have htime' : (nextState pcall0 crypto codec st tr qy).time ≤ T := by
    by_cases hv : LivePending.ValidTick (M := M) (Nonce := Nonce) st (rTr crypto codec tr qy)
    · rw [(LivePending.time_nextState pcall0 crypto codec st tr qy).1 hv]
      have hok := LiveOpenA.tickpAt_holds (M := M) (Nonce := Nonce) st (frontier st) exc hv.2 hex
      have h3 := hok.2.2 id R (by simpa [stAt] using hR)
      simp only [stAt] at h3
      exact Nat.le_trans (Nat.succ_le_succ h3) hRT
    · rw [(LivePending.time_nextState pcall0 crypto codec st tr qy).2 hv]; exact htime
  refine ⟨⟨exc', id, n', R', T, hex', by rw [hL]; exact hlead, hn', hnone' n' hn', hR',
    hsend', hcs', Nat.le_trans (Nat.succ_le_succ hle) hRT, LiveOpenH.startBound_step pcall0 crypto codec st tr qy hlive _ T hSB, htime'⟩, pendRQuietKept_holdsP pcall0 params crypto codec st tr qy p h0⟩

end LiveRelayKept

end ChainRestriction
