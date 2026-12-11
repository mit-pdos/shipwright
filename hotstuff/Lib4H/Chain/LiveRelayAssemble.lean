import Lib4H.Chain.LiveRelayRound
import Lib4H.Chain.LiveOpenT

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace LiveRelayAssemble

variable {M P Nonce : Type}

open LiveRelay LiveRegion LivePending LiveOpenA LiveOpenG LiveOpenJ LiveRelayStep LiveRelayExit

theorem sees_of_base_interrupt (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query) (c : ChainAPI.Context)
    (d : NodeID) (l : EnumeratedNetwork.LocalTransition Nonce) (w : View)
    (k : HotStuffViewAPI.Context)
    (h : JoinNetwork.baseTransitionAt codec
      (.local_ d (ChainImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto (.local_ d c l)) qy c) l) w =
      .local_ d k .interrupt) :
    AbstractChain.SeesInterrupt (interpretPrivateCall pcall0 codec) c l w := by
  cases l with
  | timeout t => simp [JoinNetwork.baseTransitionAt] at h
  | interrupt =>
    simp only [AbstractChain.SeesInterrupt]
    unfold JoinNetwork.baseTransitionAt at h
    simp only [EnumeratedNetwork.transitionEvent, ChainImplementation.context] at h
    split_ifs at h <;> simp_all <;> (by_contra hne; simp [hne] at h)
  | message cr src msg ps =>
    simp only [AbstractChain.SeesInterrupt, interpretPrivateCall]
    unfold JoinNetwork.baseTransitionAt at h
    simp only [EnumeratedNetwork.transitionEvent, ChainImplementation.context] at h
    cases hd : codec.dec msg with
    | none =>
      simp only [hd] at h
      split_ifs at h <;> simp_all
    | some km =>
      simp only [hd] at h
      simp only [Option.map_some]
      split_ifs at h <;> simp_all <;>
        grind

theorem interrupt_above_frontier (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (q : Query) (hP : RefAssemble.StepPremise pcall0 params crypto codec st tr (some q))
    (hF : FrontierBounded st) (id : NodeID) (node : Node) (hhn : HonestNode st.nodes id node)
    (c : ChainAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ id c l) (v : View) (hv : frontier st < v)
    (hs : AbstractChain.SeesInterrupt (interpretPrivateCall pcall0 codec) c l v)
    (hi : (∃ e, c.interrupt () = .wake v e) ∨ ∃ b qc en, c.interrupt () = .propose v b qc en) :
    v ≤ frontier (nextState pcall0 crypto codec st tr (some q)) := by
  have hlive : LiveViews st := hP.1.2.2.2.1
  obtain ⟨exc, hexc⟩ := Option.isSome_iff_exists.mp (hlive v).1
  obtain ⟨x, n', -, hvx, hn', hv'⟩ := viewNode_next pcall0 crypto codec st tr (some q) hlive
    v exc hexc id node hhn
  have hxn : x.eproof = none := by
    cases h : x.eproof with
    | none => rfl
    | some _ =>
      exfalso
      exact absurd (frontier_greatest st hF v ⟨id, node, hhn, by rw [hvx, h]; rfl⟩)
        (Nat.not_le.mpr hv)
  have hsd : st.nodes[id]? = some (some node) := hhn
  have hd : id < st.nodes.length := (List.getElem?_eq_some_iff.mp hsd).1
  have hsx : (st.nodes[id]'hd).isSome = true := by
    rw [(List.getElem?_eq_some_iff.mp hsd).2]; rfl
  have hrb := Bridge.rTr_base_local (P := P) crypto codec q hb
  have hvb : (KeptInvar.vtrK crypto codec st (rTr crypto codec tr (some q)) v).base =
      JoinNetwork.baseTransitionAt codec (.local_ id (ChainImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto (.local_ id c l)) q c) l) v := by
    simp only [KeptInvar.vtrK, hrb, ProofStep.wrap_local crypto codec _ st id _ l hd hsx, hb]
  rw [KeptSendHon.base_interrupt_of_sees pcall0 crypto codec q c id l v hs] at hvb
  have hK : KeptInvar.vtrK crypto codec st (rTr crypto codec tr (some q)) v =
      vtrAt crypto codec (ctx0 M P Nonce) st (rTr crypto codec tr (some q)).base
        (rTr crypto codec tr (some q)).abs v := rfl
  rw [← hK] at hv'
  have hlen : id < (stAt st v exc).nodes.length := by
    exact lt_of_lt_of_eq hd (ProofBuilder.nodesOverNat_spec st.nodes v)
  have he' : (viewNode n' v).eproof.isSome = true := by
    rw [hv']
    unfold AbstractHotStuffView.nextNode
    simp only [hvb]
    rw [if_pos (by simp [hlen]), VoterEntered.nextNodeLocal_eproof_local _ _ _ _ _ hvb]
    simp only [AbstractHotStuffView.nextNodeEntryProof, hvb, AbstractHotStuffView.proxy, hxn,
      ProofStep.context_kctx, ChainImplementation.viewInterrupt]
    rcases hi with ⟨e, h⟩ | ⟨b, qc, en, h⟩ <;>
      simp [h, AbstractHotStuffView.proposalEntry, HotStuffBlock.decodeProposal_encodeProposal]
  have hb' : EntriesBounded (nextState pcall0 crypto codec st tr (some q)) := by
    obtain ⟨B, hB⟩ := hF.2
    exact KeptInvar.entriesBounded_joinStep pcall0 crypto codec st (rTr crypto codec tr (some q))
      ⟨B, fun i n u hn he => hB u ⟨i, n, hn, he⟩⟩ _
      (nextState_nodes_join pcall0 crypto codec st tr (some q) hlive)
  have hF' := LiveInvar.frontierBounded_next st _ hF hb'
    (LiveInvar.entriesKept_nextState pcall0 crypto codec st tr (some q) hlive)
  exact frontier_greatest _ hF' v ⟨id, n', hn', he'⟩

theorem relayProposalNW_holdsP (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (w : View) (p : NodeID)
    (hps : LivePending.PendStepP pcall0 params crypto codec st tr qy p w)
    (hs : st.stable = true) (hy : SyncOk st) (hF : FrontierBounded st)
    (hPd : PendingRP st p (frontier st))
    (hfr : frontier (nextState pcall0 crypto codec st tr qy) = frontier st)
    (hE : LeaderEntered (nextState pcall0 crypto codec st tr qy) (frontier st))
    (hNW : NoLeaderWake pcall0 crypto codec st tr) :
    ∃ d c l n, tr.base = .local_ d c l ∧ st.nodes[d]? = some (some n) ∧
      AbstractChain.HonestProposal (interpretPrivateCall pcall0 codec) crypto (RefStep.ast st)
        (RefExtra.absTr pcall0 crypto codec st (nextState pcall0 crypto codec st tr qy) tr)
        (frontier st) := by
  have hP := hps.1
  have hlive : LiveViews st := hps.1.1.2.2.2.1
  obtain ⟨hlp0, ⟨exc, id, node, R, T, hexc, hlid, hhn, hnone, -, hsn, -⟩, -⟩ := hPd
  have hidp : id = p := Option.some.inj (hlid.symm.trans hlp0)
  obtain ⟨x, n', hx, hvx, hn', hv'⟩ := viewNode_next pcall0 crypto codec st tr qy hlive
    (frontier st) exc hexc id node hhn
  have hent := hE id n'
    ((leaderAt_next pcall0 crypto codec st tr qy hlive (frontier st)).trans hlid) hn'
  rw [hv'] at hent
  have hxn : x.eproof = none := by rw [← hvx]; exact Option.isNone_iff_eq_none.mp hnone
  have hK : KeptInvar.vtrK crypto codec st (rTr crypto codec tr qy) (frontier st) =
      vtrAt crypto codec (ctx0 M P Nonce) st (rTr crypto codec tr qy).base
        (rTr crypto codec tr qy).abs (frontier st) := rfl
  rw [← hK] at hent
  unfold AbstractHotStuffView.nextNode at hent
  cases hvb : (KeptInvar.vtrK crypto codec st (rTr crypto codec tr qy) (frontier st)).base with
  | global g => rw [hvb] at hent; simp [hxn] at hent
  | local_ dest kc lw =>
  simp only [hvb] at hent
  by_cases hdd : id = dest ∧ id < (stAt st (frontier st) exc).nodes.length
  swap
  · rw [if_neg hdd] at hent; simp [hxn] at hent
  rw [if_pos hdd] at hent
  obtain ⟨rfl, -⟩ := hdd
  rw [VoterEntered.nextNodeLocal_eproof_local _ _ _ _ _ hvb] at hent
  obtain ⟨c, l, hb⟩ := KeptInvar.tr_local_ofK crypto codec st tr qy (frontier st) id kc lw hvb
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
  have hvb2 : (KeptInvar.vtrK crypto codec st (rTr crypto codec tr (some q)) (frontier st)).base =
      JoinNetwork.baseTransitionAt codec (.local_ id (ChainImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto (.local_ id c l)) q c) l) (frontier st) := by
    simp only [KeptInvar.vtrK, hrb, ProofStep.wrap_local crypto codec _ st id _ l hd hsx, hb]
  have hq : ChildQueryValid pcall0 crypto codec st id
      (EnumeratedNetwork.transitionEvent crypto (.local_ id c l)) q := by
    have := hP.2.1.2 q rfl
    rw [hb] at this
    exact this
  have hld : id = AbstractChain.leader (interpretExtra st).params st.nodes.length (frontier st) := by
    have h := LiveOpenT.leaderAt_eq pcall0 codec st hP.1 (frontier st)
    rw [hlid] at h
    simpa [AbstractChain.leader] using h
  have hls := hps.2.2.2.2.2.2.2.1
  unfold AbstractChain.LiveStepP at hls
  have hab : (aTr pcall0 crypto codec st tr (some q)).base = .local_ id c l := hb
  rw [hab] at hls
  have hhon : HonestNode (istate codec st).nodes id (interpretNode node) := by
    show (istate codec st).nodes[id]? = some (some (interpretNode node))
    rw [istate_nodes]; simp [hsd]
  have hlp := (hls _ hhon).2 hidp (frontier st)
    (by rw [istate_extra, istate_nodes, List.length_map]; exact hld)
    (by simp [interpretExtra, hexc, hsn])
  have hb' : (RefExtra.absTr pcall0 crypto codec st (nextState pcall0 crypto codec st tr (some q))
      tr).base = .local_ id c l := hb
  have hlead : id = AbstractChain.leader (RefStep.ast st).extra.params
      (RefStep.ast st).nodes.length (frontier st) := by simpa [RefStep.ast] using hld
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
      (EnumeratedNetwork.transitionEvent crypto (.local_ id c l)) q c) l (frontier st) with
    h1 | ⟨t, rfl, h1⟩ | ⟨cr, src, msg, ps, km, rfl, hdm, hk, h1⟩ | h1
  · rw [h1] at hvb; cases hvb
  · rw [h1] at hvb; cases hvb
    simp [AbstractHotStuffView.nextNodeEntryProof, hvb0, AbstractHotStuffView.proxy, hxn] at hent
  · rw [h1] at hvb; cases hvb
    have hxs : HonestNode (stAt st (frontier st) exc).nodes id x := by
      rw [← hvx]; exact viewNode_honest hP.1.2.2.2.1 hhn (frontier st)
    have hlen : (stAt st (frontier st) exc).nodes.length = st.nodes.length :=
      (ProofBuilder.nodesOverNat_spec st.nodes (frontier st)).symm
    have hdl : id = AbstractHotStuffView.leader exc.params
        (stAt st (frontier st) exc).nodes.length := by
      simp only [leaderAt, hexc, Option.map_some, Option.some.injEq] at hlid
      rw [hlen]; exact hlid.symm
    have hmv : (interpretPrivateCall pcall0 codec).msgView msg = some (frontier st) := by
      simp [interpretPrivateCall, hdm, hk]
    by_cases hve : AbstractHotStuffView.VoteEntersOnStep (pcallAt pcall0 codec (frontier st)) crypto
        (AbstractHotStuffView.proxy (stAt st (frontier st) exc) x)
        (KeptInvar.vtrK crypto codec st (rTr crypto codec tr (some q)) (frontier st))
    · obtain ⟨hen, hev⟩ := (KeptSendHon.voteEnters_iff pcall0 crypto codec hq
        hP.1.2.2.2.2.params (frontier st) exc hexc
        (AbstractHotStuffView.proxy (stAt st (frontier st) exc) x)
        (by simp [AbstractHotStuffView.proxy, stAt]) _ hvb0 hmv).1 hve
      have hcv : c.curView () ≤ frontier st :=
        LiveLink.curView_le_frontier codec st hF (hls _ hhon).1.2.1
      have hni : AbstractChain.NoInterruptAt c (frontier st + 1) := by
        refine ⟨fun e he => ?_, fun b qc en he => ?_⟩ <;>
        · have := interrupt_above_frontier pcall0 params crypto codec st tr q hP
            hF id node hhn c _ hb (frontier st + 1) (Nat.lt_succ_self _)
            (by simp [AbstractChain.SeesInterrupt, hmv])
            (by first | exact .inl ⟨_, he⟩ | exact .inr ⟨_, _, _, he⟩)
          rw [hfr] at this
          exact Nat.not_succ_le_self _ this
      obtain ⟨b, qc, en, hi⟩ := hlp (Option.isNone_iff_eq_none.mp hnone)
        (fun u' hu' hse => Nat.not_le.mpr hu'
          (frontier_greatest st hF u' (LiveLink.someEnteredAt_of_istate codec st hse)))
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
        (frontier st) exc id _ x hP.1 ⟨id, hlid, node, hhn⟩ hexc hsn hvb0 hxs hdl hxn hve
      rw [Option.isNone_iff_eq_none] at hno
      rw [hno] at hent
      cases hent
  · rw [h1] at hvb; cases hvb
    have hsee := sees_of_base_interrupt pcall0 crypto codec q c id l (frontier st) _ h1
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
      by_cases hw : w' = frontier st
      · subst hw
        exact absurd hci (hNW id c l node e hb hsd hld (Option.isNone_iff_eq_none.mp hnone))
      · simp [hci, hw] at hent
    | noop => simp [hci] at hent

theorem relayProposalNW_holds (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) :
    RelayProposalNW pcall0 params crypto codec := by
  intro st tr qy w hps hs hy hF hPd hfr hE hNW
  obtain ⟨exc, id, node, -, -, -, hl, hhn, -⟩ := hPd.1
  exact relayProposalNW_holdsP pcall0 params crypto codec st tr qy w id (hps.toP hhn)
    hs hy hF ⟨hl, hPd⟩ hfr hE hNW

theorem pendingR_exit_final (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (w : View)
    (hps : LivePending.PendStep pcall0 params crypto codec st tr qy w) (hs : st.stable = true)
    (hy : SyncOk st) (hF : FrontierBounded st) (hP : PendingR st (frontier st))
    (hfr : frontier (nextState pcall0 crypto codec st tr qy) = frontier st)
    (hE : LeaderEntered (nextState pcall0 crypto codec st tr qy) (frontier st)) :
    RegionAt (nextState pcall0 crypto codec st tr qy) (frontier st) :=
  pendingR_exit_nw pcall0 params crypto codec
    (relayProposalNW_holds pcall0 params crypto codec) st tr qy w hps hs hy hF hP hfr hE

theorem pendingR_exit_finalP (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (p : NodeID)
    (hps : LivePending.PendStepP pcall0 params crypto codec st tr qy p (frontier st))
    (hs : st.stable = true) (hy : SyncOk st) (hF : FrontierBounded st)
    (hPd : PendingRP st p (frontier st))
    (hfr : frontier (nextState pcall0 crypto codec st tr qy) = frontier st)
    (hE : LeaderEntered (nextState pcall0 crypto codec st tr qy) (frontier st)) :
    RegionAt (nextState pcall0 crypto codec st tr qy) (frontier st) := by
  have hlive : LiveViews st := hps.1.1.2.2.2.1
  have hP0 := hPd.2
  obtain ⟨⟨exc, -, -, -, T, hexc, -, -, -, -, hsn, hcs, -, hSB, ht⟩, hq⟩ := hPd.2
  exact LiveOpenH.region_of pcall0 crypto codec st tr qy hlive hs _ T hSB ht hq
    (LiveRelayFresh.relayEntryQuiet_holdsP pcall0 params crypto codec st tr qy p hps hF hP0)
    exc hcs hsn
    (LiveRelayExit.relayEntryProposes_ofCore pcall0 params crypto codec
      (fun _ _ _ hP w e he => (hP.1.2.2.2.2.leaders w e he).symm) st tr qy hps.1
      (LiveRegion.liveStepP_toCore hps.2.2.2.2.2.2.2.1) hs hy hF hP0 hfr hE
      (relayProposalNW_holdsP pcall0 params crypto codec st tr qy _ p hps hs hy hF hPd hfr hE
        (LiveRelayExit.noLeaderWake_ofP pcall0 params crypto codec st tr qy _ p hps hF hPd))
      exc hexc)

end LiveRelayAssemble

end ChainRestriction
