import Lib4H.Chain.LiveOpenJ
import Lib4H.Chain.LiveRelayFresh

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace LiveRelayExit

variable {M P Nonce : Type}

open LiveRelay LiveRegion LivePending LiveOpenA LiveOpenG LiveOpenJ LiveRelayStep

def RelayProposal (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (w : View),
    PendStep pcall0 params crypto codec st tr qy w → st.stable = true → SyncOk st →
    FrontierBounded st → PendingR st (frontier st) →
    frontier (nextState pcall0 crypto codec st tr qy) = frontier st →
    LeaderEntered (nextState pcall0 crypto codec st tr qy) (frontier st) →
    ∃ d c l n, tr.base = .local_ d c l ∧ st.nodes[d]? = some (some n) ∧
      AbstractChain.HonestProposal (interpretPrivateCall pcall0 codec) crypto (RefStep.ast st)
        (RefExtra.absTr pcall0 crypto codec st (nextState pcall0 crypto codec st tr qy) tr)
        (frontier st)

theorem relayEntryProposes_ofCore (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (hla : KeptSendHon.LeaderAgree pcall0 params crypto codec) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query)
    (hP : RefAssemble.StepPremise pcall0 params crypto codec st tr qy)
    (hcore : AbstractChain.LiveStepCore (interpretPrivateCall pcall0 codec) crypto
      (istate codec st) (aTr pcall0 crypto codec st tr qy))
    (hs : st.stable = true) (hy : SyncOk st) (hF : FrontierBounded st)
    (hPd : PendingR st (frontier st))
    (hfr : frontier (nextState pcall0 crypto codec st tr qy) = frontier st)
    (hH : LeaderEntered (nextState pcall0 crypto codec st tr qy) (frontier st))
    (hHP : ∃ d c l n, tr.base = .local_ d c l ∧ st.nodes[d]? = some (some n) ∧
      AbstractChain.HonestProposal (interpretPrivateCall pcall0 codec) crypto (RefStep.ast st)
        (RefExtra.absTr pcall0 crypto codec st (nextState pcall0 crypto codec st tr qy) tr)
        (frontier st))
    (e : AbstractHotStuffView.ExtraState P) (he : st.extra (frontier st) = some e) :
    LiveOpenH.LatchStep pcall0 crypto codec st tr qy (frontier st) e := by
  obtain ⟨d, c, l, n, hb, hsd, hHon⟩ := hHP
  have hd : d < st.nodes.length := (List.getElem?_eq_some_iff.mp hsd).1
  have hsx : (st.nodes[d]'hd).isSome = true := by
    rw [(List.getElem?_eq_some_iff.mp hsd).2]; rfl
  obtain ⟨qy, rfl⟩ : ∃ q, qy = some q := by
    have := hP.2.1.1
    rw [hb] at this
    simp only [hd, hsx, getElem!_pos st.nodes d hd, and_self, true_iff] at this
    exact Option.isSome_iff_exists.mp this
  have hb' : (RefExtra.absTr pcall0 crypto codec st
      (nextState pcall0 crypto codec st tr (some qy)) tr).base = .local_ d c l := hb
  simp only [AbstractChain.HonestProposal] at hHon
  rw [hb'] at hHon
  obtain ⟨hlead, -, hsee, hint⟩ := hHon
  have hrb := Bridge.rTr_base_local (P := P) crypto codec qy hb
  have hsee1 := hsee (interpretNode n) (by simp [RefStep.ast, HonestNode, hsd])
  obtain ⟨lk, hA, hlk⟩ : ∃ lk, JoinNetwork.baseTransitionAt codec
      (.local_ d (ChainImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto (.local_ d c l)) qy c) l) (frontier st) =
      .local_ d ((ChainImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto (.local_ d c l)) qy c).kctx (frontier st)) lk ∧
      (lk = .interrupt ∨
        ∃ cr src msg ps, l = .message cr src msg ps ∧ lk = .message cr src msg ps ∧
          (interpretPrivateCall pcall0 codec).msgView msg = some (frontier st) ∧
          ((interpretNode n).views (frontier st)).entry.isNone = true ∧
          AbstractChain.EntryVoteStep (interpretPrivateCall pcall0 codec)
            (RefStep.ast st).extra.priv d
            (EnumeratedNetwork.transitionEvent crypto (.local_ d c l)) (frontier st)) := by
    rcases hsee1 with hs | ⟨hen, hev⟩
    · exact ⟨_, KeptSendHon.base_interrupt_of_sees pcall0 crypto codec qy c d l (frontier st) hs,
        .inl rfl⟩
    · cases l with
      | message cr src msg ps =>
        have hmv : (interpretPrivateCall pcall0 codec).msgView msg = some (frontier st) := by
          have h := hev
          simp only [AbstractChain.EntryVoteStep, AbstractChain.voteEntry,
            EnumeratedNetwork.transitionEvent] at h
          split_ifs at h with h1
          · exact h1
          · simp at h
        obtain ⟨m, hdec⟩ : ∃ m, codec.dec msg = some (frontier st, m) := by
          simp only [interpretPrivateCall] at hmv
          revert hmv
          cases codec.dec msg with
          | none => simp
          | some km => intro h; simp at h; exact ⟨km.2, by rw [← h]⟩
        refine ⟨_, ?_, .inr ⟨cr, src, msg, ps, rfl, rfl, hmv, hen, hev⟩⟩
        simp [JoinNetwork.baseTransitionAt, hdec]
      | timeout t =>
        simp [AbstractChain.EntryVoteStep, AbstractChain.voteEntry,
          EnumeratedNetwork.transitionEvent] at hev
      | interrupt =>
        simp [AbstractChain.EntryVoteStep, AbstractChain.voteEntry,
          EnumeratedNetwork.transitionEvent] at hev
  have hx := viewNode_honest hP.1.2.2.2.1 hsd (frontier st)
  have hvb : (vtrAt crypto codec (ctx0 M P Nonce) st (rTr crypto codec tr (some qy)).base
      (rTr crypto codec tr (some qy)).abs (frontier st)).base =
      .local_ d ((ChainImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto (.local_ d c l)) qy c).kctx (frontier st))
        lk := by
    simp only [vtrAt, hrb, ProofStep.wrap_local crypto codec _ st d _ l hd hsx, hb]; exact hA
  obtain ⟨b0, qc, en, hci⟩ : ∃ b qc en, c.interrupt () = .propose (frontier st) b qc en := by
    revert hint; cases c.interrupt () <;> simp
  have hvi : ((ChainImplementation.context codec
      (EnumeratedNetwork.transitionEvent crypto (.local_ d c l)) qy c).kctx (frontier st)).interrupt () =
      .propose (some (HotStuffBlock.encodeBlock b0))
        (HotStuffBlock.encodeProposal { block := b0, highQC := qc, entry := en }) qc := by
    rw [ProofStep.context_kctx]
    simp [ChainImplementation.viewInterrupt, hci]
  have hlive : LiveViews st := hP.1.2.2.2.1
  obtain ⟨⟨exc, -, -, -, T, hexc, -, -, -, -, hsn, hcs, -, hSB, ht⟩, hq⟩ := hPd
  have hee : exc = e := by rw [hexc] at he; exact Option.some.inj he
  subst hee
  have hlen : (ProofBuilder.nodesOverNat st.nodes (frontier st)).length = st.nodes.length := by
    simp [ProofBuilder.nodesOverNat]
  have hvl : d = AbstractHotStuffView.leader exc.params
      (ProofBuilder.nodesOverNat st.nodes (frontier st)).length := by
    rw [hlead]
    simp only [AbstractChain.leader, AbstractHotStuffView.leader, hlen,
      hP.1.2.2.2.2.params (frontier st) exc he, hla st tr _ hP (frontier st) exc he, RefStep.ast,
      List.length_map]
  have hlok : (AbstractHotStuffView.proxy (stAt st (frontier st) exc)
      (viewNode n (frontier st))).leaderok = true := by
    simp only [AbstractHotStuffView.proxy]
    apply decide_eq_true
    show ∃ node, HonestNode (ProofBuilder.nodesOverNat st.nodes (frontier st))
      (AbstractHotStuffView.leader exc.params
        (ProofBuilder.nodesOverNat st.nodes (frontier st)).length) node
    rw [← hvl]
    exact ⟨_, hx⟩
  obtain ⟨hHS, hVS⟩ : AbstractHotStuffView.HonestSendTransitionOk
      (pcallAt pcall0 codec (frontier st)) crypto (AbstractHotStuffView.proxy (stAt st (frontier st) exc) (viewNode n (frontier st)))
      (vtrAt crypto codec (ctx0 M P Nonce) st (rTr crypto codec tr (some qy)).base
        (rTr crypto codec tr (some qy)).abs (frontier st)) ∧
    (((AbstractHotStuffView.proxy (stAt st (frontier st) exc) (viewNode n (frontier st))).node.vproof.isNone = true →
      (AbstractHotStuffView.nextNodeViewProof (pcallAt pcall0 codec (frontier st)) crypto
        (AbstractHotStuffView.proxy (stAt st (frontier st) exc) (viewNode n (frontier st)))
        (vtrAt crypto codec (ctx0 M P Nonce) st (rTr crypto codec tr (some qy)).base
          (rTr crypto codec tr (some qy)).abs (frontier st))).isSome = true) ∧
    (AbstractHotStuffView.HonestSendTransitionOk (pcallAt pcall0 codec (frontier st)) crypto
        (AbstractHotStuffView.proxy (stAt st (frontier st) exc) (viewNode n (frontier st)))
        (vtrAt crypto codec (ctx0 M P Nonce) st (rTr crypto codec tr (some qy)).base
          (rTr crypto codec tr (some qy)).abs (frontier st)) →
      AbstractHotStuffView.nextSend (pcallAt pcall0 codec (frontier st)) crypto
        (AbstractHotStuffView.proxy (stAt st (frontier st) exc) (viewNode n (frontier st)))
        (vtrAt crypto codec (ctx0 M P Nonce) st (rTr crypto codec tr (some qy)).base
          (rTr crypto codec tr (some qy)).abs (frontier st)) =
        some (some (HotStuffBlock.encodeBlock b0), some (HotStuffBlock.encodeProposal
          { block := b0, highQC := qc, entry := en })))) := by
    rcases hlk with rfl | ⟨cr, src, msg, ps, rfl, rfl, hmv, hen, hev⟩
    · refine ⟨?_, interrupt_vp_send (pcallAt pcall0 codec (frontier st)) crypto
        (stAt st (frontier st) exc) _ d _ _ hvb hx _ _ _ hvi⟩
      simp only [AbstractHotStuffView.HonestSendTransitionOk, hvb, hvi]
      exact ⟨hvl, hlok, by simp [AbstractHotStuffView.proxy, stAt, hsn], trivial⟩
    · have hq : ChildQueryValid pcall0 crypto codec st d
          (EnumeratedNetwork.transitionEvent crypto (.local_ d c (.message cr src msg ps))) qy := by
        have := hP.2.1.2 qy rfl
        rw [hb] at this
        exact this
      have hve := (KeptSendHon.voteEnters_iff pcall0 crypto codec hq hP.1.2.2.2.2.params
        (frontier st) exc hexc
        (AbstractHotStuffView.proxy (stAt st (frontier st) exc) (viewNode n (frontier st)))
        (by simp [AbstractHotStuffView.proxy, stAt]) _ hvb hmv).2 ⟨hen, hev⟩
      refine ⟨?_, message_vp_send (pcallAt pcall0 codec (frontier st)) crypto
        (stAt st (frontier st) exc) _ d _ _ hvb hx hve _ _ _ hvi⟩
      simp only [AbstractHotStuffView.HonestSendTransitionOk, hvb, hvi]
      exact ⟨hvl, hlok, by simp [AbstractHotStuffView.proxy, stAt, hsn], hve, trivial⟩
  refine ⟨d, _, _, viewNode n (frontier st), ?xz, hvb, hx, ?ex, hVS.1, ⟨_, _, hVS.2 hHS⟩, ?cs⟩
  case ex =>
    rw [Bridge.nextState_extra_local pcall0 crypto codec st (some qy) hb]
    have he := hexc
    have hm : Dafny.IMap.Mem st.extra (frontier st) := by simp [Dafny.IMap.Mem, he]
    simp only [joinExtra, ProofBuilder.treeOverNatVertexExtra, hm, dite_true]
    have hge : Dafny.IMap.get st.extra (frontier st) hm = exc := by simp [Dafny.IMap.get, he]
    unfold ProofBuilder.treeOverNatVertexExtraKey
    simp only [hge, vtrAt, JoinNetwork.transitionAt, hrb,
      ProofStep.wrap_local crypto codec _ st d _ l hd hsx, hb, hA]
    have hx2 : (ProofBuilder.nodesOverNat st.nodes (frontier st))[d]? =
        some (some (viewNode n (frontier st))) := hx
    simp only [AbstractHotStuffView.spec, AbstractHotStuffView.nextBase, ifHonest, hx2]
    rfl
  case cs =>
    have hls : AbstractHotStuffView.LiveStep (stAt st (frontier st) exc)
        (vtrAt crypto codec (ctx0 M P Nonce) st (rTr crypto codec tr (some qy)).base
          (rTr crypto codec tr (some qy)).abs (frontier st)) :=
      LiveRegion.viewLiveStep_vtrAtCore pcall0 crypto codec st tr (some qy) (ctx0 M P Nonce)
        hP.1 hF hP.2.1 hcore he
    unfold AbstractHotStuffView.LiveStep at hls
    rw [hvb] at hls
    have hlc := hls _ hx
    have hvn : HonestNode (viewNodes st.nodes (frontier st)) d (viewNode n (frontier st)) := by
      show (viewNodes st.nodes (frontier st))[d]? = some (some (viewNode n (frontier st)))
      simp [viewNodes, hsd, viewNode]
    have hvc : ¬ (viewNode n (frontier st)).vcsent = true :=
      fun h => hq (LiveOpenF.existsSent_of' hvn h)
    unfold AbstractHotStuffView.NextCommitProtocolStable
    rw [hvb]
    simp only
    rw [if_pos]
    · exact .inl hs
    refine ⟨by simpa [AbstractHotStuffView.proxy, stAt] using hcs, ?_, fun _ => ⟨?_, ?_⟩⟩
    · simp [AbstractHotStuffView.proxy, AbstractHotStuffView.summarize, stAt,
        LiveOpenH.active_of st hlive _ _ hSB ht]
    · rcases hlc with ⟨hcc, -⟩ | ⟨hnl, -, -⟩
      · exact .inr (by simpa [AbstractHotStuffView.proxy] using hcc)
      · exact .inl ⟨by simpa [AbstractHotStuffView.proxy] using hvc, hnl⟩
    · intro hm
      exfalso
      have := hm.1
      simp [AbstractHotStuffView.proxy, stAt, hsn] at this

theorem relayEntryProposes_of (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (hla : KeptSendHon.LeaderAgree pcall0 params crypto codec)
    (hHP : RelayProposal pcall0 params crypto codec) :
    RelayEntryProposes pcall0 params crypto codec := by
  intro st tr qy w hps hs hy hF hPd hfr hH e he
  exact relayEntryProposes_ofCore pcall0 params crypto codec hla st tr qy hps.1
    (LiveRegion.liveStepP_toCore (LiveRegion.liveStep_toP 0 hps.2.liveStep)) hs hy hF hPd hfr hH
    (hHP st tr qy w hps hs hy hF hPd hfr hH) e he

theorem relayEntryProposes_holds (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (hRP : RelayProposal pcall0 params crypto codec) :
    RelayEntryProposes pcall0 params crypto codec :=
  relayEntryProposes_of pcall0 params crypto codec
    (fun _ _ _ hP w e he => (hP.1.2.2.2.2.leaders w e he).symm) hRP

theorem pendingR_exit_holds (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (hRP : RelayProposal pcall0 params crypto codec) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (w : View)
    (hps : LivePending.PendStep pcall0 params crypto codec st tr qy w) (hs : st.stable = true)
    (hy : SyncOk st) (hF : FrontierBounded st) (hP : PendingR st (frontier st))
    (hfr : frontier (nextState pcall0 crypto codec st tr qy) = frontier st)
    (hE : LeaderEntered (nextState pcall0 crypto codec st tr qy) (frontier st)) :
    RegionAt (nextState pcall0 crypto codec st tr qy) (frontier st) :=
  LiveRelayFresh.pendingR_exit_of pcall0 params crypto codec
    (relayEntryProposes_holds pcall0 params crypto codec hRP) st tr qy w hps hs hy hF hP hfr hE

def NoLeaderWake (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P)) : Prop :=
  ∀ d c l n e, tr.base = .local_ d c l → st.nodes[d]? = some (some n) →
    d = AbstractChain.leader (interpretExtra st).params st.nodes.length (frontier st) →
    ((interpretNode n).views (frontier st)).entry = none →
    c.interrupt () ≠ .wake (frontier st) e

theorem noLeaderWake_ofP (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (w : View) (p : NodeID)
    (hps : LivePending.PendStepP pcall0 params crypto codec st tr qy p w)
    (hF : FrontierBounded st) (hPd : PendingRP st p (frontier st)) :
    NoLeaderWake pcall0 crypto codec st tr := by
  intro d c l n e hb hsd hld hcn hwk
  obtain ⟨hlp0, ⟨exc, -, -, -, -, hexc, -, -, -, -, hsn, -, -, -, -⟩, -⟩ := hPd
  have hdp : d = p := by
    have h : leaderAt st (frontier st) = some (ProtocolDefinitions.leader
        (interpretExtra st).params.leader0 st.nodes.length (frontier st)) := by
      have hinv := hps.1.1
      obtain ⟨ex, hex⟩ := Option.isSome_iff_exists.mp (hinv.2.2.2.1 (frontier st)).1
      have hv : ex.params.view = frontier st := hinv.2.2.2.2.params _ ex hex
      have hl := hinv.2.2.2.2.leaders _ ex hex
      simp only [leaderAt, hex, Option.map_some, AbstractHotStuffView.leader, hv, hl]
    rw [hlp0] at h
    exact hld.trans (by simpa [AbstractChain.leader] using h.symm)
  have hls := hps.2.2.2.2.2.2.2.1
  unfold AbstractChain.LiveStepP at hls
  have hab : (aTr pcall0 crypto codec st tr qy).base = .local_ d c l := hb
  rw [hab] at hls
  have hhon : HonestNode (istate codec st).nodes d (interpretNode n) := by
    show (istate codec st).nodes[d]? = some (some (interpretNode n))
    rw [istate_nodes]; simp [hsd]
  obtain ⟨-, hlpP⟩ := hls _ hhon
  have hlp := hlpP hdp
  obtain ⟨b, qc, en, hp⟩ := hlp (frontier st)
    (by rw [istate_extra, istate_nodes, List.length_map]; exact hld)
    (by simp [interpretExtra, hexc, hsn]) hcn
    (fun u' hu' hse => Nat.not_le.mpr hu'
      (frontier_greatest st hF u' (LiveLink.someEnteredAt_of_istate codec st hse)))
    (.inl ⟨e, hwk⟩)
  rw [hwk] at hp
  cases hp

theorem noLeaderWake_of (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (w : View)
    (hps : LivePending.PendStep pcall0 params crypto codec st tr qy w)
    (hF : FrontierBounded st) (hPd : PendingR st (frontier st)) :
    NoLeaderWake pcall0 crypto codec st tr := by
  obtain ⟨exc, id, node, -, -, -, hl, hhn, -⟩ := hPd.1
  exact noLeaderWake_ofP pcall0 params crypto codec st tr qy w id (hps.toP hhn) hF ⟨hl, hPd⟩

def RelayProposalNW (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (w : View),
    PendStep pcall0 params crypto codec st tr qy w → st.stable = true → SyncOk st →
    FrontierBounded st → PendingR st (frontier st) →
    frontier (nextState pcall0 crypto codec st tr qy) = frontier st →
    LeaderEntered (nextState pcall0 crypto codec st tr qy) (frontier st) →
    NoLeaderWake pcall0 crypto codec st tr →
    ∃ d c l n, tr.base = .local_ d c l ∧ st.nodes[d]? = some (some n) ∧
      AbstractChain.HonestProposal (interpretPrivateCall pcall0 codec) crypto (RefStep.ast st)
        (RefExtra.absTr pcall0 crypto codec st (nextState pcall0 crypto codec st tr qy) tr)
        (frontier st)

theorem relayProposal_of_nw (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (hNW : RelayProposalNW pcall0 params crypto codec) :
    RelayProposal pcall0 params crypto codec :=
  fun st tr qy w hps hs hy hF hPd hfr hH =>
    hNW st tr qy w hps hs hy hF hPd hfr hH
      (noLeaderWake_of pcall0 params crypto codec st tr qy w hps hF hPd)

theorem pendingR_exit_nw (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (hNW : RelayProposalNW pcall0 params crypto codec) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (w : View)
    (hps : LivePending.PendStep pcall0 params crypto codec st tr qy w) (hs : st.stable = true)
    (hy : SyncOk st) (hF : FrontierBounded st) (hP : PendingR st (frontier st))
    (hfr : frontier (nextState pcall0 crypto codec st tr qy) = frontier st)
    (hE : LeaderEntered (nextState pcall0 crypto codec st tr qy) (frontier st)) :
    RegionAt (nextState pcall0 crypto codec st tr qy) (frontier st) :=
  pendingR_exit_holds pcall0 params crypto codec
    (relayProposal_of_nw pcall0 params crypto codec hNW) st tr qy w hps hs hy hF hP hfr hE

end LiveRelayExit

end ChainRestriction
