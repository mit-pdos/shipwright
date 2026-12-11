import Lib4H.Chain.LiveOpenJ

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace LiveOpenM

variable {M P Nonce : Type}

open LiveRegion LivePending LiveOpenA LiveOpenG

theorem majorityLeft_iff (codec : Codec.Bytes (View × M)) (st : State P) (W : View) :
    AbstractChain.MajorityLeft (istate codec st).nodes W ↔
      AbstractHotStuffView.MajoritySent (viewNodes st.nodes W) := by
  unfold AbstractChain.MajorityLeft AbstractHotStuffView.MajoritySent
    AbstractHotStuffView.nodesSent
  rw [istate_nodes]
  have h1 : Partition.count (AbstractChain.seqHonest (st.nodes.map (Option.map interpretNode))) =
      Partition.count (AbstractHotStuffView.seqHonest (viewNodes st.nodes W)) := by
    congr 1
    apply List.ext_getElem
    · simp [AbstractChain.seqHonest, AbstractHotStuffView.seqHonest, EnumeratedNetwork.honestNodes, viewNodes]
    · intro i h1 h2
      simp [AbstractChain.seqHonest, AbstractHotStuffView.seqHonest, EnumeratedNetwork.honestNodes, viewNodes]
  have h2 : Partition.count (Dafny.Seq.gen (st.nodes.map (Option.map interpretNode)).length
      (fun i => (st.nodes.map (Option.map interpretNode))[i].isSome &&
        ((st.nodes.map (Option.map interpretNode))[i].get!.views W).left)) =
      Partition.count (Dafny.Seq.gen (viewNodes st.nodes W).length
      (fun i => (viewNodes st.nodes W)[i].isSome && (viewNodes st.nodes W)[i].get!.vcsent)) := by
    congr 1
    apply List.ext_getElem
    · simp [viewNodes]
    · intro i h1 h2
      simp only [Dafny.Seq.getElem_gen, List.getElem_map]
      cases hn : st.nodes[i]'(by simpa [Dafny.Seq.length_gen] using h1) with
      | none => simp [viewNodes, hn]
      | some n => simp [viewNodes, hn, interpretNode, interpretViewNode, viewNode]
  rw [h1, h2]

def CommitHonestSend (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ st : State P, (refinement pcall0 params crypto).Invar crypto codec st →
    ∀ u, honestLeader st u → (istate codec st).extra.committed u = true →
      AbstractChain.HonestSend (istate codec st).extra u

theorem arriveMajority_of (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (hCS : CommitHonestSend pcall0 params crypto codec) :
    LiveOpenH.ArriveMajority pcall0 params crypto codec := by
  intro atask st tr qy hN hPr _
  obtain ⟨hpre, hnf, -, -, hF, -, -, hF', hfr, -⟩ := hN
  have hap := hnf.1
  have hnc := hnf.2.1
  have hok : StepOk pcall0 crypto codec st tr qy := hpre
  obtain ⟨id, n', hn', he'⟩ := frontier_spec _ hF'
  rw [hfr] at he'
  obtain ⟨p, hp'⟩ := Option.isSome_iff_exists.mp he'
  have hnse : ¬ SomeEnteredAt st (frontier st + 1) := fun h =>
    Nat.not_succ_le_self _ (frontier_greatest st hF _ h)
  have hJ := LiveOpenB.newEntry_justified pcall0 params crypto codec st tr qy hpre _ hnse
    id n' p hn' hp'
  unfold AbstractChain.EntryJustified at hJ
  split at hJ
  · exact absurd hJ (Nat.succ_ne_zero _)
  · rename_i c hdec
    obtain ⟨-, hcv, hcom⟩ := hJ
    simp only [Nat.add_sub_cancel] at hcv hcom
    have hCE : AbstractChain.CommitEntry p (frontier st) := ⟨c, hdec, hcv⟩
    have hHS := hCS st hpre.1 (frontier st) (by simpa using hPr.1.2.1) hcom
    exfalso
    cases hb : tr.base with
    | global g =>
      rw [Bridge.nextState_nodes_global pcall0 crypto codec st qy hb] at hn'
      exact hnse ⟨id, n', hn', by rw [hp']; rfl⟩
    | local_ d ctx l =>
      rw [Bridge.nextState_nodes_local pcall0 crypto codec st qy hb] at hn'
      obtain ⟨n, hn, rfl⟩ := joinNodes_honest_pre pcall0 crypto codec st _ id n' hn'
      have hpre0 : ((interpretNode n).views (frontier st + 1)).entry = none := by
        cases h : ((interpretNode n).views (frontier st + 1)).entry with
        | none => rfl
        | some q => exact absurd ⟨id, n, hn, by
            show (viewNode n (frontier st + 1)).eproof.isSome = true
            have h' : (viewNode n (frontier st + 1)).eproof = some q := h
            rw [h']; rfl⟩ hnse
      have hpost : ((AbstractChain.nextNode (interpretPrivateCall pcall0 codec) crypto
          (istate codec st) (aTr pcall0 crypto codec st tr qy) id (interpretNode n)).views
          (frontier st + 1)).entry = some p := by
        rw [← post_interp pcall0 crypto codec st tr qy hok hb id n hn]; exact hp'
      have hab : (aTr pcall0 crypto codec st tr qy).base = .local_ d ctx l := hb
      have hls := hap.2.2.2.2.2
      unfold AbstractChain.LiveStepCore at hls
      rw [hab] at hls
      unfold AbstractChain.nextNode at hpost
      rw [hab] at hpost
      dsimp only at hpost
      by_cases hc : id = d ∧ id < (istate codec st).nodes.length
      swap
      · rw [if_neg hc, hpre0] at hpost; exact absurd hpost (by simp)
      rw [if_pos hc] at hpost
      obtain ⟨rfl, -⟩ := hc
      cases l with
      | message src dst msg ps =>
        apply hnc
        unfold AConclusion
        rw [hab]
        exact ⟨interpretNode n, LiveLink.honest_istate_of codec st hn, frontier st,
          w_le_frontier codec st hF hap.2.2.1, hHS, Or.inr ⟨hpre0, p, hpost, hCE⟩⟩
      | interrupt =>
        obtain ⟨u, hu, hse⟩ := (hls (interpretNode n) (LiveLink.honest_istate_of codec st hn)).2.1
        have hcur : ctx.curView () ≤ frontier st := Nat.le_trans hu (w_le_frontier codec st hF hse)
        have hne : ¬ (frontier st + 1 = ctx.curView ()) := by
          intro h; rw [← h] at hcur; exact Nat.not_succ_le_self _ hcur
        unfold AbstractChain.nextNodeLocal AbstractChain.nextViewNode at hpost
        simp [hab, hpre0, AbstractChain.SeesInterrupt, hne, AbstractChain.acceptPay,
          AbstractChain.EntryVoteStep, AbstractChain.voteEntry,
          EnumeratedNetwork.transitionEvent] at hpost
      | timeout t =>
        unfold AbstractChain.nextNodeLocal AbstractChain.nextViewNode at hpost
        simp [hab, hpre0, AbstractChain.SeesInterrupt, AbstractChain.acceptPay,
          AbstractChain.EntryVoteStep, AbstractChain.voteEntry,
          EnumeratedNetwork.transitionEvent] at hpost
  · exact (majorityLeft_iff codec st _).mp (by simpa using hJ.2)
  · exact hJ.elim

theorem active_beyond (st : State P) (hlive : LiveViews st) (hF : FrontierBounded st)
    (u : View) (hu : frontier st < u) :
    AbstractHotStuffView.NoNodesTimedOut st.time st.delay
      (ProofBuilder.nodesOverNat st.nodes u) := by
  rintro id ⟨x, hx, hep, -⟩
  rw [nodesOverNat_eq hlive] at hx
  obtain ⟨n, hn, rfl⟩ := honestNode_map.1 hx
  have h0 : ((n u).getD AbstractHotStuffView.initNode).eproof = none :=
    LiveInvar.nobody_beyond_frontier st hF id n hn u hu
  rw [h0] at hep
  exact absurd hep (by simp)

def ArriveProposal (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ atask st tr qy, LiveOpenE.ArrNF pcall0 params crypto codec atask st tr qy →
    LeaderEntered (nextState pcall0 crypto codec st tr qy) (frontier st + 1) →
    ∃ d c l n, tr.base = .local_ d c l ∧ st.nodes[d]? = some (some n) ∧
      AbstractChain.HonestProposal (interpretPrivateCall pcall0 codec) crypto (RefStep.ast st)
        (RefExtra.absTr pcall0 crypto codec st (nextState pcall0 crypto codec st tr qy) tr)
        (frontier st + 1)

theorem arriveHeardStep_of (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (hla : KeptSendHon.LeaderAgree pcall0 params crypto codec)
    (hAP : ArriveProposal pcall0 params crypto codec) :
    LiveOpenH.ArriveHeardStep pcall0 params crypto codec := by
  intro atask st tr qy hN hH e he
  obtain ⟨d, c, l, n, hb, hsd, hHon⟩ := hAP atask st tr qy hN hH
  obtain ⟨hpre, hnf, hs, -, hF, -, -, -, -, hPr⟩ := hN
  have hap := hnf.1
  have hP := hpre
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
        (EnumeratedNetwork.transitionEvent crypto (.local_ d c l)) qy c) l) (frontier st + 1) =
      .local_ d ((ChainImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto (.local_ d c l)) qy c).kctx (frontier st + 1)) lk ∧
      (lk = .interrupt ∨
        ∃ cr src msg ps, l = .message cr src msg ps ∧ lk = .message cr src msg ps ∧
          (interpretPrivateCall pcall0 codec).msgView msg = some (frontier st + 1) ∧
          ((interpretNode n).views (frontier st + 1)).entry.isNone = true ∧
          AbstractChain.EntryVoteStep (interpretPrivateCall pcall0 codec)
            (RefStep.ast st).extra.priv d
            (EnumeratedNetwork.transitionEvent crypto (.local_ d c l)) (frontier st + 1)) := by
    rcases hsee1 with hs | ⟨hen, hev⟩
    · exact ⟨_, KeptSendHon.base_interrupt_of_sees pcall0 crypto codec qy c d l (frontier st + 1) hs,
        .inl rfl⟩
    · cases l with
      | message cr src msg ps =>
        have hmv : (interpretPrivateCall pcall0 codec).msgView msg = some (frontier st + 1) := by
          have h := hev
          simp only [AbstractChain.EntryVoteStep, AbstractChain.voteEntry,
            EnumeratedNetwork.transitionEvent] at h
          split_ifs at h with h1
          · exact h1
          · simp at h
        obtain ⟨m, hdec⟩ : ∃ m, codec.dec msg = some (frontier st + 1, m) := by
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
  have hx := viewNode_honest hP.1.2.2.2.1 hsd (frontier st + 1)
  have hvb : (vtrAt crypto codec (ctx0 M P Nonce) st (rTr crypto codec tr (some qy)).base
      (rTr crypto codec tr (some qy)).abs (frontier st + 1)).base =
      .local_ d ((ChainImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto (.local_ d c l)) qy c).kctx (frontier st + 1))
        lk := by
    simp only [vtrAt, hrb, ProofStep.wrap_local crypto codec _ st d _ l hd hsx, hb]; exact hA
  obtain ⟨b0, qc, en, hci⟩ : ∃ b qc en, c.interrupt () = .propose (frontier st + 1) b qc en := by
    revert hint; cases c.interrupt () <;> simp
  have hvi : ((ChainImplementation.context codec
      (EnumeratedNetwork.transitionEvent crypto (.local_ d c l)) qy c).kctx (frontier st + 1)).interrupt () =
      .propose (some (HotStuffBlock.encodeBlock b0))
        (HotStuffBlock.encodeProposal { block := b0, highQC := qc, entry := en }) qc := by
    rw [ProofStep.context_kctx]
    simp [ChainImplementation.viewInterrupt, hci]
  have hlive : LiveViews st := hP.1.2.2.2.1
  have hcs : e.cstable = true := (hPr.2.2.1 e he).1
  have hsn : e.send = none := (hPr.2.2.1 e he).2
  have hq : Quiet st (frontier st + 1) := hPr.2.2.2.1
  have hlen : (ProofBuilder.nodesOverNat st.nodes (frontier st + 1)).length = st.nodes.length := by
    simp [ProofBuilder.nodesOverNat]
  have hvl : d = AbstractHotStuffView.leader e.params
      (ProofBuilder.nodesOverNat st.nodes (frontier st + 1)).length := by
    rw [hlead]
    simp only [AbstractChain.leader, AbstractHotStuffView.leader, hlen,
      hP.1.2.2.2.2.params (frontier st + 1) e he, hla st tr _ hP (frontier st + 1) e he, RefStep.ast,
      List.length_map]
  have hlok : (AbstractHotStuffView.proxy (stAt st (frontier st + 1) e)
      (viewNode n (frontier st + 1))).leaderok = true := by
    simp only [AbstractHotStuffView.proxy]
    apply decide_eq_true
    show ∃ node, HonestNode (ProofBuilder.nodesOverNat st.nodes (frontier st + 1))
      (AbstractHotStuffView.leader e.params
        (ProofBuilder.nodesOverNat st.nodes (frontier st + 1)).length) node
    rw [← hvl]
    exact ⟨_, hx⟩
  obtain ⟨hHS, hVS⟩ : AbstractHotStuffView.HonestSendTransitionOk
      (pcallAt pcall0 codec (frontier st + 1)) crypto
      (AbstractHotStuffView.proxy (stAt st (frontier st + 1) e) (viewNode n (frontier st + 1)))
      (vtrAt crypto codec (ctx0 M P Nonce) st (rTr crypto codec tr (some qy)).base
        (rTr crypto codec tr (some qy)).abs (frontier st + 1)) ∧
    (((AbstractHotStuffView.proxy (stAt st (frontier st + 1) e) (viewNode n (frontier st + 1))).node.vproof.isNone = true →
      (AbstractHotStuffView.nextNodeViewProof (pcallAt pcall0 codec (frontier st + 1)) crypto
        (AbstractHotStuffView.proxy (stAt st (frontier st + 1) e) (viewNode n (frontier st + 1)))
        (vtrAt crypto codec (ctx0 M P Nonce) st (rTr crypto codec tr (some qy)).base
          (rTr crypto codec tr (some qy)).abs (frontier st + 1))).isSome = true) ∧
    (AbstractHotStuffView.HonestSendTransitionOk (pcallAt pcall0 codec (frontier st + 1)) crypto
        (AbstractHotStuffView.proxy (stAt st (frontier st + 1) e) (viewNode n (frontier st + 1)))
        (vtrAt crypto codec (ctx0 M P Nonce) st (rTr crypto codec tr (some qy)).base
          (rTr crypto codec tr (some qy)).abs (frontier st + 1)) →
      AbstractHotStuffView.nextSend (pcallAt pcall0 codec (frontier st + 1)) crypto
        (AbstractHotStuffView.proxy (stAt st (frontier st + 1) e) (viewNode n (frontier st + 1)))
        (vtrAt crypto codec (ctx0 M P Nonce) st (rTr crypto codec tr (some qy)).base
          (rTr crypto codec tr (some qy)).abs (frontier st + 1)) =
        some (some (HotStuffBlock.encodeBlock b0), some (HotStuffBlock.encodeProposal
          { block := b0, highQC := qc, entry := en })))) := by
    rcases hlk with rfl | ⟨cr, src, msg, ps, rfl, rfl, hmv, hen, hev⟩
    · refine ⟨?_, LiveOpenJ.interrupt_vp_send (pcallAt pcall0 codec (frontier st + 1)) crypto
        (stAt st (frontier st + 1) e) _ d _ _ hvb hx _ _ _ hvi⟩
      simp only [AbstractHotStuffView.HonestSendTransitionOk, hvb, hvi]
      exact ⟨hvl, hlok, by simp [AbstractHotStuffView.proxy, stAt, hsn], trivial⟩
    · have hq : ChildQueryValid pcall0 crypto codec st d
          (EnumeratedNetwork.transitionEvent crypto (.local_ d c (.message cr src msg ps))) qy := by
        have := hP.2.1.2 qy rfl
        rw [hb] at this
        exact this
      have hve := (KeptSendHon.voteEnters_iff pcall0 crypto codec hq hP.1.2.2.2.2.params
        (frontier st + 1) e he
        (AbstractHotStuffView.proxy (stAt st (frontier st + 1) e) (viewNode n (frontier st + 1)))
        (by simp [AbstractHotStuffView.proxy, stAt]) _ hvb hmv).2 ⟨hen, hev⟩
      refine ⟨?_, LiveOpenJ.message_vp_send (pcallAt pcall0 codec (frontier st + 1)) crypto
        (stAt st (frontier st + 1) e) _ d _ _ hvb hx hve _ _ _ hvi⟩
      simp only [AbstractHotStuffView.HonestSendTransitionOk, hvb, hvi]
      exact ⟨hvl, hlok, by simp [AbstractHotStuffView.proxy, stAt, hsn], hve, trivial⟩
  refine ⟨d, _, _, viewNode n (frontier st + 1), ?xz, hvb, hx, ?ex, hVS.1, ⟨_, _, hVS.2 hHS⟩, ?cs⟩
  case ex =>
    rw [Bridge.nextState_extra_local pcall0 crypto codec st (some qy) hb]
    have hm : Dafny.IMap.Mem st.extra (frontier st + 1) := by simp [Dafny.IMap.Mem, he]
    simp only [joinExtra, ProofBuilder.treeOverNatVertexExtra, hm, dite_true]
    have hge : Dafny.IMap.get st.extra (frontier st + 1) hm = e := by simp [Dafny.IMap.get, he]
    unfold ProofBuilder.treeOverNatVertexExtraKey
    simp only [hge, vtrAt, JoinNetwork.transitionAt, hrb,
      ProofStep.wrap_local crypto codec _ st d _ l hd hsx, hb, hA]
    have hx2 : (ProofBuilder.nodesOverNat st.nodes (frontier st + 1))[d]? =
        some (some (viewNode n (frontier st + 1))) := hx
    simp only [AbstractHotStuffView.spec, AbstractHotStuffView.nextBase, ifHonest, hx2]
    rfl
  case cs =>
    have hvn : HonestNode (viewNodes st.nodes (frontier st + 1)) d
        (viewNode n (frontier st + 1)) := by
      show (viewNodes st.nodes (frontier st + 1))[d]? =
        some (some (viewNode n (frontier st + 1)))
      simp [viewNodes, hsd, viewNode]
    have hvc : ¬ (viewNode n (frontier st + 1)).vcsent = true :=
      fun h => hq (LiveOpenF.existsSent_of' hvn h)
    have hab : (aTr pcall0 crypto codec st tr (some qy)).base = .local_ d c l := hb
    have hls := hap.2.2.2.2.2
    unfold AbstractChain.LiveStepCore at hls
    rw [hab] at hls
    obtain ⟨u, hu, hse⟩ := (hls (interpretNode n) (LiveLink.honest_istate_of codec st hsd)).2.1
    have hcur : c.curView () ≤ frontier st := Nat.le_trans hu (w_le_frontier codec st hF hse)
    have hnl := LiveLink.left_false_at_frontier codec
      (EnumeratedNetwork.transitionEvent crypto (.local_ d c l)) qy c
      (W := frontier st + 1) (Nat.le_succ_of_le hcur)
    unfold AbstractHotStuffView.NextCommitProtocolStable
    rw [hvb]
    simp only
    rw [if_pos]
    · exact .inl hs
    refine ⟨by simpa [AbstractHotStuffView.proxy, stAt] using hcs, ?_, fun _ => ⟨?_, ?_⟩⟩
    · simp [AbstractHotStuffView.proxy, AbstractHotStuffView.summarize, stAt,
        active_beyond st hlive hF _ (Nat.lt_succ_self _)]
    · exact .inl ⟨by simpa [AbstractHotStuffView.proxy] using hvc, hnl⟩
    · intro hm
      exfalso
      have := hm.1
      simp [AbstractHotStuffView.proxy, stAt, hsn] at this

theorem arriveHeardStep_holds (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (hAP : ArriveProposal pcall0 params crypto codec) :
    LiveOpenH.ArriveHeardStep pcall0 params crypto codec :=
  arriveHeardStep_of pcall0 params crypto codec
    (fun _ _ _ hP w e he => (hP.1.2.2.2.2.leaders w e he).symm) hAP

def ArriveViewChange (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ atask st tr qy, LiveOpenE.ArrNF pcall0 params crypto codec atask st tr qy →
    LeaderHeard (nextState pcall0 crypto codec st tr qy) (frontier st + 1) →
    ∃ d c cr src msg ps n,
      tr.base = .local_ d c (.message cr src msg ps) ∧ st.nodes[d]? = some (some n) ∧
      d = AbstractChain.leader (interpretExtra st).params st.nodes.length (frontier st + 1) ∧
      (interpretPrivateCall pcall0 codec).msgView msg = some (frontier st) ∧
      AbstractChain.ViewChangeStep (interpretPrivateCall pcall0 codec) (interpretExtra st).priv
        c.toReads d (EnumeratedNetwork.transitionEvent crypto tr.base) (frontier st)

end LiveOpenM

end ChainRestriction
