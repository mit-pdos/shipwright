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

namespace LiveOpenG

variable {M P Nonce : Type}

open LiveRegion LivePending LiveOpenA

theorem existsSent_honest {nodes : List (Option AbstractHotStuffView.Node)}
    (h : AbstractHotStuffView.ExistsSent nodes) :
    ∃ d x, HonestNode nodes d x ∧ x.vcsent = true := by
  unfold AbstractHotStuffView.ExistsSent AbstractHotStuffView.nodesSent at h
  simp only [Partition.count, Dafny.Seq.gen, gt_iff_lt, List.count_pos_iff,
    List.mem_ofFn] at h
  obtain ⟨i, hi⟩ := h
  cases hx : nodes[i] with
  | none => simp [hx] at hi
  | some x =>
    simp [hx] at hi
    refine ⟨i, x, ?_, hi⟩
    show nodes[(i : Nat)]? = some (some x)
    rw [List.getElem?_eq_getElem i.2]; simp only [Option.some.injEq]; exact hx

theorem honest_viewNodes {nodes : List (Option Node)} {w : View} {d : NodeID}
    {x : AbstractHotStuffView.Node} (h : HonestNode (viewNodes nodes w) d x) :
    ∃ n, HonestNode nodes d n ∧ x = viewNode n w := by
  unfold HonestNode viewNodes at h
  rw [List.getElem?_map] at h
  cases hn : nodes[d]? with
  | none => simp [hn] at h
  | some o =>
    cases o with
    | none => simp [hn] at h
    | some n =>
      simp [hn] at h
      exact ⟨n, hn, by rw [← h]; rfl⟩

theorem sentCases (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hlive : LiveViews st) (w : View)
    (hpost : AbstractHotStuffView.ExistsSent
      (viewNodes (nextState pcall0 crypto codec st tr qy).nodes w)) :
    AbstractHotStuffView.ExistsSent (viewNodes st.nodes w) ∨
    ∃ id n e x c l, HonestNode st.nodes id n ∧ st.extra w = some e ∧ n w = some x ∧
      (vtrAt crypto codec (ctx0 M P Nonce) st (rTr crypto codec tr qy).base
        tr.abs w).base = .local_ id c l ∧
      (AbstractHotStuffView.nextNodeLocal (pcallAt pcall0 codec w) crypto
        (JoinProgram.codecAt codec w) (AbstractHotStuffView.proxy (stAt st w e) x)
        (vtrAt crypto codec (ctx0 M P Nonce) st (rTr crypto codec tr qy).base
          tr.abs w)).vcsent = true := by
  obtain ⟨d, x', hx', hv⟩ := existsSent_honest hpost
  obtain ⟨n', hn', rfl⟩ := honest_viewNodes hx'
  cases hb : tr.base with
  | global g =>
    rw [Bridge.nextState_nodes_global pcall0 crypto codec st qy hb] at hn'
    exact .inl (LiveOpenF.existsSent_of' (by
      show (viewNodes st.nodes w)[d]? = some (some (viewNode n' w))
      have h0 : st.nodes[d]? = some (some n') := hn'
      simp [viewNodes, h0, viewNode]) hv)
  | local_ d0 ctx l0 =>
    rw [Bridge.nextState_nodes_local pcall0 crypto codec st qy hb] at hn'
    obtain ⟨n, hn, rfl⟩ := joinNodes_honest_pre pcall0 crypto codec st _ d n' hn'
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (hlive w).1
    have hid : d < st.nodes.length := (List.getElem?_eq_some_iff.mp hn).1
    have hget : st.nodes[d] = some n := by
      have h0 : st.nodes[d]? = some (some n) := hn
      rw [List.getElem?_eq_getElem hid] at h0; simpa using h0
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ((hlive w).2 d hid n hget)
    have hvx : viewNode n w = x := by simp [viewNode, hx]
    have hold : x.vcsent = true → AbstractHotStuffView.ExistsSent (viewNodes st.nodes w) :=
      fun h => LiveOpenF.existsSent_of' (by
        show (viewNodes st.nodes w)[d]? = some (some (viewNode n w))
        simp [viewNodes, hn, viewNode]) (hvx ▸ h)
    rw [viewNode_joinNode pcall0 crypto codec st _ d n w x e hx he] at hv
    unfold AbstractHotStuffView.nextNode at hv
    generalize hvt : vtrAt crypto codec (ctx0 M P Nonce) st (rTr crypto codec tr qy).base
      (rTr crypto codec tr qy).abs w = vtr at hv
    have hvt' : vtrAt crypto codec (ctx0 M P Nonce) st (rTr crypto codec tr qy).base
      tr.abs w = vtr := hvt
    rw [hvt']
    split at hv
    · rename_i d1 c1 l1 hb1
      split at hv
      · rename_i hc
        obtain ⟨rfl, -⟩ := hc
        exact .inr ⟨d, n, e, x, c1, l1, hn, he, hx, hb1, hv⟩
      · exact .inl (hold hv)
    · exact .inl (hold hv)

theorem quietStepCase_of (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hF : FrontierBounded st) (hok : StepOk pcall0 crypto codec st tr qy)
    (hls : AbstractChain.LiveStepCore (interpretPrivateCall pcall0 codec) crypto
      (istate codec st) (aTr pcall0 crypto codec st tr qy))
    (htw : AbstractChain.TimelyAt (frontier st) (istate codec st)
      (aTr pcall0 crypto codec st tr qy)) :
    LiveOpenF.QuietStepCase pcall0 crypto codec st tr qy := by
  intro hpost
  rcases sentCases pcall0 crypto codec st tr qy hok.1.2.2.2.1 _ hpost with h |
    ⟨id, n, e, x, c, l, hn, he, hx, hvb, hv⟩
  · exact .inl h
  · right
    have hvx : viewNode n (frontier st) = x := by simp [viewNode, hx]
    have hhx : HonestNode (stAt st (frontier st) e).nodes id x :=
      honestNode_nodesOverNat st.nodes id n _ x hn hx
    have hT := LiveOpenD.viewTimelyStep_vtrAtP pcall0 crypto codec st tr qy (ctx0 M P Nonce)
      hok.1 hF hok.2.1 hls htw he hvb hhx
    refine ⟨id, n, e, vtrAt crypto codec (ctx0 M P Nonce) st (rTr crypto codec tr qy).base
      tr.abs (frontier st), hn, he, ?_, ?_⟩
    · rw [hvx]; exact hT
    · rw [hvx]; exact hv

theorem quietStepCases_holds (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : LiveOpenF.QuietStepCases pcall0 crypto codec := by
  intro st tr qy w hNF
  obtain ⟨⟨-, -, hF, -⟩, hok, hp, -⟩ := hNF
  exact quietStepCase_of pcall0 crypto codec st tr qy hF hok
    (liveStepP_toCore (liveStep_toP 0 hp.2.2.2.2.2.1)) (timelyFrom_toAt _ hp.2.2.2.2.2.2)

theorem slack_le_timer (d : Nat) : slack d ≤ AbstractHotStuffView.committingTimer d := by
  simp only [slack, AbstractHotStuffView.committingTimer, AbstractHotStuffView.delayLowerBound,
    AbstractHotStuffView.synchronizationTolerance]
  omega

theorem pendQuietKept_holds (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : LiveOpenE.PendQuietKept pcall0 params crypto codec := by
  intro st tr qy w hN hpost
  obtain ⟨⟨⟨hinv, hqv, -⟩, hp⟩, -, -, hF, hPend, -⟩ := hN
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

theorem arriveQuiet_holds (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : LiveOpenE.ArriveQuiet pcall0 params crypto codec := by
  intro atask st tr qy hN hpost
  obtain ⟨⟨hinv, -⟩, -, -, -, hF, -, -, -, -, hPr⟩ := hN
  have hq : Quiet st (frontier st + 1) := hPr.2.2.2.1
  rcases sentCases pcall0 crypto codec st tr qy hinv.2.2.2.1 _ hpost with h |
    ⟨id, n, e, x, c, l, hn, he, hx, hvb, hv⟩
  · exact hq h
  have hvx : viewNode n (frontier st + 1) = x := by simp [viewNode, hx]
  have hvn : HonestNode (viewNodes st.nodes (frontier st + 1)) id
      (viewNode n (frontier st + 1)) := by
    have h0 : st.nodes[id]? = some (some n) := hn
    show (viewNodes st.nodes (frontier st + 1))[id]? = some (some (viewNode n (frontier st + 1)))
    simp [viewNodes, h0, viewNode]
  have hnone := LiveInvar.nobody_beyond_frontier st hF id n hn (frontier st + 1) (Nat.lt_succ_self _)
  rw [hvx] at hnone
  rcases LiveOpenF.nextNodeLocal_vcsent _ crypto _ _ _ hv with h | h | h
  · exact hq (LiveOpenF.existsSent_of' hvn (hvx ▸ h))
  · unfold AbstractHotStuffView.NodeEarlySendOk at h
    split at h
    · obtain ⟨-, hes, -⟩ := h
      simp only [AbstractHotStuffView.proxy, AbstractHotStuffView.summarize,
        decide_eq_true_eq] at hes
      apply hq
      show AbstractHotStuffView.ExistsSent (viewNodes st.nodes (frontier st + 1))
      rw [viewNodes_eq_nodesOverNat st.nodes _ (hinv.2.2.2.1 (frontier st + 1)).2]
      exact hes
    · exact h
  · unfold AbstractHotStuffView.NodeFirstSendOk at h
    obtain ⟨-, h2⟩ := h
    split at h2
    · obtain ⟨-, -, -, hep⟩ := h2
      simp [AbstractHotStuffView.proxy, hnone] at hep
    · exact h2
theorem post_interp (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hok : LiveRegion.StepOk pcall0 crypto codec st tr qy)
    {d : NodeID} {ctx : ChainAPI.Context} {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : tr.base = .local_ d ctx l) (id : NodeID) (n : Node) (hn : HonestNode st.nodes id n) :
    interpretNode (joinNode pcall0 crypto codec st (rTr crypto codec tr qy) id n) =
      AbstractChain.nextNode (interpretPrivateCall pcall0 codec) crypto (istate codec st)
        (LiveRegion.aTr pcall0 crypto codec st tr qy) id (interpretNode n) := by
  obtain ⟨b, a⟩ := tr
  simp only at hb
  subst hb
  have hTN := KeptNode.transitionNode pcall0 [] crypto codec st ⟨.local_ d ctx l, a⟩ qy id
  unfold ProofBuilder.TransparentSemiReducedConditionsTransitionNodeAt at hTN
  obtain ⟨hid, hs⟩ := ProofStep.honest_present st.nodes _ n hn
  have hs' : st.nodes[id]!.isSome = true := by
    rw [getElem!_pos st.nodes id hid]; exact hs
  have h := hTN ⟨hok.1, hok.2.1, hid, hs', hok.2.2⟩
  have hg : st.nodes[id]!.get hs' = n := by
    have h0 : st.nodes[id]? = some (some n) := hn
    rw [List.getElem?_eq_getElem hid] at h0; simp at h0
    simp [getElem!_pos st.nodes id hid, h0]
  simp only [hg] at h
  refine (Eq.trans ?_ h).trans ?_
  · rfl
  · rfl
theorem noNewCommitEntry_of (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (w : View) (htier : RegionTier st)
    (hok : StepOk pcall0 crypto codec st tr qy)
    (hse : AbstractChain.SomeEntered (istate codec st).nodes w)
    (hls : AbstractChain.LiveStepCore (interpretPrivateCall pcall0 codec) crypto
      (istate codec st) (aTr pcall0 crypto codec st tr qy))
    (hnc : ¬ AConclusion (interpretPrivateCall pcall0 codec) crypto w (istate codec st)
      (aTr pcall0 crypto codec st tr qy)) :
    ∀ id n' p, HonestNode (nextState pcall0 crypto codec st tr qy).nodes id n' →
      (viewNode n' (frontier st + 1)).eproof = some p →
      ¬ SomeEnteredAt st (frontier st + 1) → ¬ AbstractChain.CommitEntry p (frontier st) := by
  intro id n' p hn' hp' hnse hCE
  obtain ⟨-, -, hF, ⟨ex, hex, -, -, v, pf, hsend⟩, -, -⟩ := htier
  cases hb : tr.base with
  | global g =>
    rw [Bridge.nextState_nodes_global pcall0 crypto codec st qy hb] at hn'
    exact hnse ⟨id, n', hn', by rw [hp']; rfl⟩
  | local_ d ctx l =>
    rw [Bridge.nextState_nodes_local pcall0 crypto codec st qy hb] at hn'
    obtain ⟨n, hn, rfl⟩ := joinNodes_honest_pre pcall0 crypto codec st _ id n' hn'
    have hpre : ((interpretNode n).views (frontier st + 1)).entry = none := by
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
    unfold AbstractChain.LiveStepCore at hls
    rw [hab] at hls
    unfold AbstractChain.nextNode at hpost
    rw [hab] at hpost
    dsimp only at hpost
    by_cases hc : id = d ∧ id < (istate codec st).nodes.length
    swap
    · rw [if_neg hc, hpre] at hpost; exact absurd hpost (by simp)
    rw [if_pos hc] at hpost
    obtain ⟨rfl, -⟩ := hc
    cases l with
    | message src dst msg ps =>
      apply hnc
      unfold AConclusion
      rw [hab]
      exact ⟨interpretNode n, LiveLink.honest_istate_of codec st hn, frontier st,
        w_le_frontier codec st hF hse, ⟨v, pf, by
          simp [istate, ProofBuilder.semiInterpretStateExtra, interpretExtra, hex, hsend]⟩,
        Or.inr ⟨hpre, p, hpost, hCE⟩⟩
    | interrupt =>
      obtain ⟨u, hu, hse⟩ := (hls (interpretNode n) (LiveLink.honest_istate_of codec st hn)).2.1
      have hcur : ctx.curView () ≤ frontier st := Nat.le_trans hu (w_le_frontier codec st hF hse)
      have hne : ¬ (frontier st + 1 = ctx.curView ()) := by
        intro h; rw [← h] at hcur; exact Nat.not_succ_le_self _ hcur
      unfold AbstractChain.nextNodeLocal AbstractChain.nextViewNode at hpost
      simp [hab, hpre, AbstractChain.SeesInterrupt, hne, AbstractChain.acceptPay,
        AbstractChain.EntryVoteStep, AbstractChain.voteEntry,
        EnumeratedNetwork.transitionEvent] at hpost
    | timeout t =>
      unfold AbstractChain.nextNodeLocal AbstractChain.nextViewNode at hpost
      simp [hab, hpre, AbstractChain.SeesInterrupt, AbstractChain.acceptPay,
        AbstractChain.EntryVoteStep, AbstractChain.voteEntry,
        EnumeratedNetwork.transitionEvent] at hpost

theorem noNewCommitEntry_holds (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : LiveOpenB.NoNewCommitEntry pcall0 crypto codec := by
  intro st tr qy w hNF
  exact noNewCommitEntry_of pcall0 crypto codec st tr qy w hNF.1 hNF.2.1 hNF.2.2.1.2.2.1
    (liveStepP_toCore (liveStep_toP 0 hNF.2.2.1.2.2.2.2.2.1)) hNF.2.2.2

end LiveOpenG

end ChainRestriction
