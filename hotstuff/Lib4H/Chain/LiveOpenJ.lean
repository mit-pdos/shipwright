import Lib4H.Chain.LiveTask
import Lib4H.Chain.LiveOpenA
import Lib4H.Chain.LiveOpenB
import Lib4H.Chain.LiveOpenC
import Lib4H.Chain.LiveOpenD
import Lib4H.Chain.LiveOpenE
import Lib4H.Chain.LiveOpenF
import Lib4H.Chain.LiveOpenG
import Lib4H.Chain.LiveOpenH
import Lib4H.Chain.LiveOpenI
import Lib4H.Chain.StaticLaws

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace LiveOpenJ

variable {M P Nonce : Type}

open LiveRegion LivePending LiveOpenA LiveOpenG

theorem heardQuiet_holds (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : LiveOpenH.HeardQuiet pcall0 params crypto codec := by
  intro st tr qy w hps _hs _hy hF hPend _hfr _hH hpost
  obtain ⟨⟨hinv, hqv, -⟩, hp⟩ := hps
  obtain ⟨-, -, -, hSB, hT, hq⟩ := hPend
  rcases sentCases pcall0 crypto codec st tr qy hinv.2.2.2.1 _ hpost with h |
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
  exact Nat.le_trans hT (Nat.le_trans hsb (Nat.add_le_add_left (slack_le_timer _) _))

theorem interrupt_vp_send (pc : AbstractHotStuffView.PrivateCall P) (crypto : Cryptosystem Nonce)
    (stk : AbstractHotStuffView.State P) (trk : AbstractHotStuffView.Transition P Nonce)
    (d : NodeID) (ctx : HotStuffViewAPI.Context) (x : AbstractHotStuffView.Node)
    (hb : trk.base = .local_ d ctx .interrupt) (hx : HonestNode stk.nodes d x)
    (val : ViewValue) (pay : ViewProof) (oc : Option ValueCertificate)
    (hi : ctx.interrupt () = .propose val pay oc) :
    ((AbstractHotStuffView.proxy stk x).node.vproof.isNone = true →
      (AbstractHotStuffView.nextNodeViewProof pc crypto
        (AbstractHotStuffView.proxy stk x) trk).isSome = true) ∧
    (AbstractHotStuffView.HonestSendTransitionOk pc crypto (AbstractHotStuffView.proxy stk x) trk →
      AbstractHotStuffView.nextSend pc crypto (AbstractHotStuffView.proxy stk x) trk =
        some (val, some pay)) := by
  have hd : d < stk.nodes.length := (List.getElem?_eq_some_iff.mp hx).1
  constructor
  · intro hv
    unfold AbstractHotStuffView.nextNodeViewProof
    split
    · assumption
    · rw [hb]
      simp only
      have hw : AbstractHotStuffView.InterruptWakeTransitionOk
          pc crypto (AbstractHotStuffView.proxy stk x) trk := by
        simp only [AbstractHotStuffView.InterruptWakeTransitionOk, hb, hi, and_true]
        exact ⟨hd, hv⟩
      simp only [hw, hi, ite_true, Option.isSome_some]
      simp
  · intro hH
    have hsn : stk.extra.send.isNone = true := by
      simp only [AbstractHotStuffView.HonestSendTransitionOk, hb] at hH; exact hH.2.2.1
    have hsn' : (AbstractHotStuffView.proxy stk x).extra.send.isSome = false := by
      simpa [AbstractHotStuffView.proxy] using hsn
    unfold AbstractHotStuffView.nextSend
    simp only [hsn', Bool.false_eq_true, ite_false, hH, ite_true, hb, hi]

theorem message_vp_send (pc : AbstractHotStuffView.PrivateCall P) (crypto : Cryptosystem Nonce)
    (stk : AbstractHotStuffView.State P) (trk : AbstractHotStuffView.Transition P Nonce)
    (d : NodeID) (ctx : HotStuffViewAPI.Context) (x : AbstractHotStuffView.Node)
    {cr : Runtime.Time} {src : NodeID} {msg : Runtime.Message}
    {ps : List (Runtime.Message × Nonce)}
    (hb : trk.base = .local_ d ctx (.message cr src msg ps)) (hx : HonestNode stk.nodes d x)
    (hve : AbstractHotStuffView.VoteEntersOnStep pc crypto (AbstractHotStuffView.proxy stk x) trk)
    (val : ViewValue) (pay : ViewProof) (oc : Option ValueCertificate)
    (hi : ctx.interrupt () = .propose val pay oc) :
    ((AbstractHotStuffView.proxy stk x).node.vproof.isNone = true →
      (AbstractHotStuffView.nextNodeViewProof pc crypto
        (AbstractHotStuffView.proxy stk x) trk).isSome = true) ∧
    (AbstractHotStuffView.HonestSendTransitionOk pc crypto (AbstractHotStuffView.proxy stk x) trk →
      AbstractHotStuffView.nextSend pc crypto (AbstractHotStuffView.proxy stk x) trk =
        some (val, some pay)) := by
  have hd : d < stk.nodes.length := (List.getElem?_eq_some_iff.mp hx).1
  constructor
  · intro hv
    unfold AbstractHotStuffView.nextNodeViewProof
    split
    · assumption
    · have hw : AbstractHotStuffView.InterruptWakeTransitionOk
          pc crypto (AbstractHotStuffView.proxy stk x) trk := by
        unfold AbstractHotStuffView.InterruptWakeTransitionOk
        rw [hb]
        simp only [hi, and_true]
        exact ⟨hd, by simpa using hv, hve⟩
      rw [hb]
      simp only
      simp only [hw, hi, ite_true, Option.isSome_some]
      simp
  · intro hH
    have hsn : stk.extra.send.isNone = true := by
      have h := hH
      simp only [AbstractHotStuffView.HonestSendTransitionOk, hb] at h; exact h.2.2.1
    have hsn' : (AbstractHotStuffView.proxy stk x).extra.send.isSome = false := by
      simpa [AbstractHotStuffView.proxy] using hsn
    unfold AbstractHotStuffView.nextSend
    simp only [hsn', Bool.false_eq_true, ite_false, hH, ite_true, hb, hi]

def HeardProposal (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (w : View),
    PendStep pcall0 params crypto codec st tr qy w → st.stable = true → SyncOk st →
    FrontierBounded st → Pending st (frontier st) →
    frontier (nextState pcall0 crypto codec st tr qy) = frontier st →
    LeaderHeard (nextState pcall0 crypto codec st tr qy) (frontier st) →
    ∃ d c l n, tr.base = .local_ d c l ∧ st.nodes[d]? = some (some n) ∧
      AbstractChain.HonestProposal (interpretPrivateCall pcall0 codec) crypto (RefStep.ast st)
        (RefExtra.absTr pcall0 crypto codec st (nextState pcall0 crypto codec st tr qy) tr)
        (frontier st)

theorem heardLeaderStep_of (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (hla : KeptSendHon.LeaderAgree pcall0 params crypto codec)
    (hHP : HeardProposal pcall0 params crypto codec) :
    LiveOpenH.HeardLeaderStep pcall0 params crypto codec := by
  intro st tr qy w hps hs hy hF hPd hfr hH e he
  obtain ⟨d, c, l, n, hb, hsd, hHon⟩ := hHP st tr qy w hps hs hy hF hPd hfr hH
  have hP := hps.1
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
  have hlive : LiveViews st := hps.1.1.2.2.2.1
  obtain ⟨-, ⟨exc, -, -, -, hexc, -, -, -, -, hsn, hcs, -, -⟩, -, hSB, ht, hq⟩ := hPd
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
      LiveRegion.viewLiveStep_vtrAt pcall0 crypto codec st tr (some qy) (ctx0 M P Nonce)
        hps.1.1 hF hps.1.2.1 hps.2.2.2.2.2.2.1 he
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

theorem heardLeaderStep_holds (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (hHP : HeardProposal pcall0 params crypto codec) :
    LiveOpenH.HeardLeaderStep pcall0 params crypto codec :=
  heardLeaderStep_of pcall0 params crypto codec
    (fun _ _ _ hP w e he => (hP.1.2.2.2.2.leaders w e he).symm) hHP

def HeardViewChange (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (w : View),
    PendStep pcall0 params crypto codec st tr qy w → st.stable = true → SyncOk st →
    FrontierBounded st → Pending st (frontier st) →
    frontier (nextState pcall0 crypto codec st tr qy) = frontier st →
    LeaderHeard (nextState pcall0 crypto codec st tr qy) (frontier st) →
    ∃ d c cr src msg ps n,
      tr.base = .local_ d c (.message cr src msg ps) ∧ st.nodes[d]? = some (some n) ∧
      d = AbstractChain.leader (interpretExtra st).params st.nodes.length (frontier st) ∧
      (interpretPrivateCall pcall0 codec).msgView msg = some (frontier st - 1) ∧
      AbstractChain.ViewChangeStep (interpretPrivateCall pcall0 codec) (interpretExtra st).priv
        c.toReads d (EnumeratedNetwork.transitionEvent crypto tr.base) (frontier st - 1)

end LiveOpenJ

end ChainRestriction
