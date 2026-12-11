import Lib4H.Chain.LiveRelayAssemble
import Lib4H.Chain.LiveRelayLive

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace LiveRelayArrive

variable {M P Nonce : Type}

open LiveRelay LiveRegion LivePending LiveOpenA LiveOpenG LiveOpenJ LiveRelayStep LiveRelayExit
  LiveRelayAssemble

theorem honestProposal_of_entryP (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (w : View) (id : NodeID)
    (hP : RefAssemble.StepPremise pcall0 params crypto codec st tr qy)
    (hls : AbstractChain.LiveStepP id (interpretPrivateCall pcall0 codec) crypto
      (istate codec st) (aTr pcall0 crypto codec st tr qy))
    (exc : AbstractHotStuffView.ExtraState P) (hexc : st.extra w = some exc)
    (hlid : leaderAt st w = some id)
    (node : Node) (hhn : HonestNode st.nodes id node)
    (hnone : (viewNode node w).eproof.isNone = true) (hsn : exc.send = none)
    (hE : LeaderEntered (nextState pcall0 crypto codec st tr qy) w)
    (hF : FrontierBounded st) (hle : frontier st ≤ w)
    (hfr : frontier (nextState pcall0 crypto codec st tr qy) ≤ w) :
    ∃ d c l n, tr.base = .local_ d c l ∧ st.nodes[d]? = some (some n) ∧
      AbstractChain.HonestProposal (interpretPrivateCall pcall0 codec) crypto (RefStep.ast st)
        (RefExtra.absTr pcall0 crypto codec st (nextState pcall0 crypto codec st tr qy) tr)
        w := by
  have hlive : LiveViews st := hP.1.2.2.2.1
  obtain ⟨x, n', hx, hvx, hn', hv'⟩ := viewNode_next pcall0 crypto codec st tr qy hlive
    w exc hexc id node hhn
  have hent := hE id n'
    ((leaderAt_next pcall0 crypto codec st tr qy hlive w).trans hlid) hn'
  rw [hv'] at hent
  have hxn : x.eproof = none := by rw [← hvx]; exact Option.isNone_iff_eq_none.mp hnone
  have hK : KeptInvar.vtrK crypto codec st (rTr crypto codec tr qy) w =
      vtrAt crypto codec (ctx0 M P Nonce) st (rTr crypto codec tr qy).base
        (rTr crypto codec tr qy).abs w := rfl
  rw [← hK] at hent
  unfold AbstractHotStuffView.nextNode at hent
  cases hvb : (KeptInvar.vtrK crypto codec st (rTr crypto codec tr qy) w).base with
  | global g => rw [hvb] at hent; simp [hxn] at hent
  | local_ dest kc lw =>
  simp only [hvb] at hent
  by_cases hdd : id = dest ∧ id < (stAt st w exc).nodes.length
  swap
  · rw [if_neg hdd] at hent; simp [hxn] at hent
  rw [if_pos hdd] at hent
  obtain ⟨rfl, -⟩ := hdd
  rw [VoterEntered.nextNodeLocal_eproof_local _ _ _ _ _ hvb] at hent
  obtain ⟨c, l, hb⟩ := KeptInvar.tr_local_ofK crypto codec st tr qy w id kc lw hvb
  have hsd : st.nodes[id]? = some (some node) := hhn
  have hd : id < st.nodes.length := (List.getElem?_eq_some_iff.mp hsd).1
  have hsx : (st.nodes[id]'hd).isSome = true := by
    rw [(List.getElem?_eq_some_iff.mp hsd).2]; rfl
  obtain ⟨q, rfl⟩ : ∃ q, qy = some q := by
    have := hP.2.1.1
    rw [hb] at this
    simp only [hd, hsx, getElem!_pos st.nodes id hd, and_self, true_iff] at this
    exact Option.isSome_iff_exists.mp this
  have hrb := Bridge.rTr_base_local (P := P) crypto codec q hb
  have hvb2 : (KeptInvar.vtrK crypto codec st (rTr crypto codec tr (some q)) w).base =
      JoinNetwork.baseTransitionAt codec (.local_ id (ChainImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto (.local_ id c l)) q c) l) w := by
    simp only [KeptInvar.vtrK, hrb, ProofStep.wrap_local crypto codec _ st id _ l hd hsx, hb]
  have hq : ChildQueryValid pcall0 crypto codec st id
      (EnumeratedNetwork.transitionEvent crypto (.local_ id c l)) q := by
    have := hP.2.1.2 q rfl
    rw [hb] at this
    exact this
  have hld : id = AbstractChain.leader (interpretExtra st).params st.nodes.length w := by
    have h := LiveOpenT.leaderAt_eq pcall0 codec st hP.1 w
    rw [hlid] at h
    simpa [AbstractChain.leader] using h
  unfold AbstractChain.LiveStepP at hls
  have hab : (aTr pcall0 crypto codec st tr (some q)).base = .local_ id c l := hb
  rw [hab] at hls
  have hhon : HonestNode (istate codec st).nodes id (interpretNode node) := by
    show (istate codec st).nodes[id]? = some (some (interpretNode node))
    rw [istate_nodes]; simp [hsd]
  have hlp := (hls _ hhon).2 rfl w
    (by rw [istate_extra, istate_nodes, List.length_map]; exact hld)
    (by simp [interpretExtra, hexc, hsn])
  have hwc := (hls _ hhon).1.2.2.2.2
  have hb' : (RefExtra.absTr pcall0 crypto codec st (nextState pcall0 crypto codec st tr (some q))
      tr).base = .local_ id c l := hb
  have hlead : id = AbstractChain.leader (RefStep.ast st).extra.params
      (RefStep.ast st).nodes.length w := by simpa [RefStep.ast] using hld
  have hex : ∃ nd, HonestNode (RefStep.ast st).nodes id nd := ⟨interpretNode node, by
      show (RefStep.ast st).nodes[id]? = some (some (interpretNode node))
      simp [RefStep.ast, hsd]⟩
  have huniq : ∀ nd, HonestNode (RefStep.ast st).nodes id nd → nd = interpretNode node := by
    intro nd hnd
    have h2 : (RefStep.ast st).nodes[id]? = some (some nd) := hnd
    simp [RefStep.ast, hsd] at h2
    exact h2.symm
  have hvb0 := hvb
  rw [hvb2] at hvb
  rcases ProofStep.baseTransitionAt_local_cases codec id (ChainImplementation.context codec
      (EnumeratedNetwork.transitionEvent crypto (.local_ id c l)) q c) l w with
    h1 | ⟨t, rfl, h1⟩ | ⟨cr, src, msg, ps, km, rfl, hdm, hk, h1⟩ | h1
  · rw [h1] at hvb; cases hvb
  · rw [h1] at hvb; cases hvb
    simp [AbstractHotStuffView.nextNodeEntryProof, hvb0, AbstractHotStuffView.proxy, hxn] at hent
  · rw [h1] at hvb; cases hvb
    have hxs : HonestNode (stAt st w exc).nodes id x := by
      rw [← hvx]; exact viewNode_honest hP.1.2.2.2.1 hhn w
    have hlen : (stAt st w exc).nodes.length = st.nodes.length :=
      (ProofBuilder.nodesOverNat_spec st.nodes w).symm
    have hdl : id = AbstractHotStuffView.leader exc.params
        (stAt st w exc).nodes.length := by
      simp only [leaderAt, hexc, Option.map_some, Option.some.injEq] at hlid
      rw [hlen]; exact hlid.symm
    have hmv : (interpretPrivateCall pcall0 codec).msgView msg = some w := by
      simp [interpretPrivateCall, hdm, hk]
    by_cases hve : AbstractHotStuffView.VoteEntersOnStep (pcallAt pcall0 codec w) crypto
        (AbstractHotStuffView.proxy (stAt st w exc) x)
        (KeptInvar.vtrK crypto codec st (rTr crypto codec tr (some q)) w)
    · obtain ⟨hen, hev⟩ := (KeptSendHon.voteEnters_iff pcall0 crypto codec hq
        hP.1.2.2.2.2.params w exc hexc
        (AbstractHotStuffView.proxy (stAt st w exc) x)
        (by simp [AbstractHotStuffView.proxy, stAt]) _ hvb0 hmv).1 hve
      have hcv : c.curView () ≤ w := Nat.le_trans
        (LiveLink.curView_le_frontier codec st hF (hls _ hhon).1.2.1) hle
      have hni : AbstractChain.NoInterruptAt c (w + 1) := by
        refine ⟨fun e he => ?_, fun b qc en he => ?_⟩ <;>
        · have := LiveRelayAssemble.interrupt_above_frontier pcall0 params crypto codec st tr q hP
            hF id node hhn c _ hb (w + 1) (Nat.lt_succ_of_le hle) (by simp [AbstractChain.SeesInterrupt, hmv])
            (by first | exact .inl ⟨_, he⟩ | exact .inr ⟨_, _, _, he⟩)
          exact Nat.not_succ_le_self _ (Nat.le_trans this hfr)
      obtain ⟨b, qc, en, hi⟩ := hlp (Option.isNone_iff_eq_none.mp hnone)
        (fun u' hu' hse => Nat.not_le.mpr hu' (Nat.le_trans
          (frontier_greatest st hF u' (LiveLink.someEnteredAt_of_istate codec st hse)) hle))
        (.inr ⟨hcv, hni, .inr hev⟩)
      refine ⟨id, c, _, node, hb, hsd, ?_⟩
      simp only [AbstractChain.HonestProposal]
      rw [hb']
      refine ⟨hlead, hex, fun nd hnd => ?_, by rw [hi]⟩
      rw [huniq nd hnd]
      refine Or.inr ⟨?_, hev⟩
      rw [← hvx] at hen
      exact hen
    · have hno := LiveRelayRound.no_round_entry pcall0 crypto codec st hq tr (some q)
        w exc id _ x hP.1 ⟨id, hlid, node, hhn⟩ hexc hsn hvb0 hxs hdl hxn hve
      rw [Option.isNone_iff_eq_none] at hno
      rw [hno] at hent
      cases hent
  · rw [h1] at hvb; cases hvb
    have hsee := sees_of_base_interrupt pcall0 crypto codec q c id l w _ h1
    simp only [AbstractHotStuffView.nextNodeEntryProof, hvb0, AbstractHotStuffView.proxy, hxn,
      ProofStep.context_kctx, ChainImplementation.viewInterrupt] at hent
    refine ⟨id, c, l, node, hb, hsd, ?_⟩
    simp only [AbstractChain.HonestProposal]
    rw [hb']
    refine ⟨hlead, hex, fun nd hnd => Or.inl hsee, ?_⟩
    cases hci : c.interrupt () with
    | propose w' b qc en =>
      simp only
      by_contra hne
      simp [hci, hne] at hent
    | wake w' e =>
      by_cases hw : w' = w
      · exfalso
        rw [hw] at hci
        obtain ⟨b, qc, en, hp⟩ := hlp (Option.isNone_iff_eq_none.mp hnone)
          (fun u' hu' hse => Nat.not_le.mpr hu' (Nat.le_trans
          (frontier_greatest st hF u' (LiveLink.someEnteredAt_of_istate codec st hse)) hle)) (.inl ⟨e, hci⟩)
        rw [hci] at hp
        cases hp
      · simp [hci, hw] at hent
    | noop => simp [hci] at hent

theorem honestProposal_of_entry (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (w : View)
    (hP : RefAssemble.StepPremise pcall0 params crypto codec st tr qy)
    (hls : AbstractChain.LiveStep (interpretPrivateCall pcall0 codec) crypto
      (istate codec st) (aTr pcall0 crypto codec st tr qy))
    (exc : AbstractHotStuffView.ExtraState P) (hexc : st.extra w = some exc)
    (id : NodeID) (hlid : leaderAt st w = some id)
    (node : Node) (hhn : HonestNode st.nodes id node)
    (hnone : (viewNode node w).eproof.isNone = true) (hsn : exc.send = none)
    (hE : LeaderEntered (nextState pcall0 crypto codec st tr qy) w)
    (hF : FrontierBounded st) (hle : frontier st ≤ w)
    (hfr : frontier (nextState pcall0 crypto codec st tr qy) ≤ w) :
    ∃ d c l n, tr.base = .local_ d c l ∧ st.nodes[d]? = some (some n) ∧
      AbstractChain.HonestProposal (interpretPrivateCall pcall0 codec) crypto (RefStep.ast st)
        (RefExtra.absTr pcall0 crypto codec st (nextState pcall0 crypto codec st tr qy) tr)
        w :=
  honestProposal_of_entryP pcall0 params crypto codec st tr qy w id hP
    (LiveRegion.liveStep_toP id hls) exc hexc hlid node hhn hnone hsn hE hF hle hfr

theorem arriveProposal_holds (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) :
    LiveOpenM.ArriveProposal pcall0 params crypto codec := by
  intro atask st tr qy hN hLE
  obtain ⟨hpre, ⟨-, -, p, hlp, hls⟩, -, -, hF, -, -, -, hfr, hPr⟩ := hN
  have hlive : LiveViews st := hpre.1.2.2.2.1
  obtain ⟨exc, hexc⟩ := Option.isSome_iff_exists.mp (hlive (frontier st + 1)).1
  obtain ⟨-, hsend⟩ := hPr.2.2.1 exc hexc
  obtain ⟨id, hlead, lnode, hhon⟩ := hPr.1
  have hls' := (Option.some.inj (hlp.symm.trans hlead)) ▸ hls
  have hnone : (viewNode lnode (frontier st + 1)).eproof.isNone = true := by
    cases h : (viewNode lnode (frontier st + 1)).eproof with
    | none => rfl
    | some _ =>
      have := frontier_greatest st hF (frontier st + 1) ⟨id, lnode, hhon, by simp [h]⟩
      exact absurd this (Nat.not_succ_le_self _)
  exact honestProposal_of_entryP pcall0 params crypto codec st tr qy (frontier st + 1) id hpre
    hls'
    exc hexc hlead lnode hhon hnone hsend hLE hF (Nat.le_succ _) (le_of_eq hfr)

end LiveRelayArrive

end ChainRestriction
