import Lib4H.Chain.LiveTask
import Lib4H.Chain.LiveOpenA
import Lib4H.Chain.LiveOpenB
import Lib4H.Chain.LiveOpenC

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace LiveOpenD

variable {M P Nonce : Type}

open LiveRegion LivePending LiveOpenA

theorem joinExtra_at (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P) (ctr : RefStep.ChildTr M P Nonce)
    (w : View) (e : AbstractHotStuffView.ExtraState P) (he : st.extra w = some e) :
    ∃ e', joinExtra pcall0 crypto codec st ctr w = some e' ∧
      (e' = e ∨ ∃ d c l node xz,
        (vtrAt crypto codec (ctx0 M P Nonce) st ctr.base ctr.abs w).base = .local_ d c l ∧
        HonestNode (stAt st w e).nodes d node ∧
        e' = AbstractHotStuffView.nextExtra (pcallAt pcall0 codec w) crypto
          (AbstractHotStuffView.proxy (stAt st w e) node)
          (vtrAt crypto codec (ctx0 M P Nonce) st ctr.base ctr.abs w) xz) := by
  have hm : Dafny.IMap.Mem st.extra w := by simp [Dafny.IMap.Mem, he]
  have hge : Dafny.IMap.get st.extra w hm = e := by simp [Dafny.IMap.get, he]
  simp only [joinExtra, ProofBuilder.treeOverNatVertexExtra, hm, dite_true, Option.some.injEq,
    exists_eq_left']
  unfold ProofBuilder.treeOverNatVertexExtraKey
  simp only [hge, vtrAt, JoinNetwork.transitionAt]
  generalize JoinNetwork.baseTransitionAt codec _ w = b
  split
  · exact .inl rfl
  · rename_i hnb
    simp only [AbstractHotStuffView.spec, AbstractHotStuffView.nextBase]
    cases b with
    | global g => exact .inl rfl
    | local_ d c l =>
      simp only [ifHonest]
      split
      · rename_i node hn
        exact .inr ⟨d, c, l, node, _, rfl, hn, rfl⟩
      · exact .inl rfl

theorem existsSent_of {nodes : List (Option AbstractHotStuffView.Node)} {d : NodeID}
    {x : AbstractHotStuffView.Node} (hx : HonestNode nodes d x) (hv : x.vcsent = true) :
    AbstractHotStuffView.ExistsSent nodes := by
  have hlt : d < nodes.length := (List.getElem?_eq_some_iff.mp hx).1
  have hget : nodes[d] = some x := (List.getElem?_eq_some_iff.mp hx).2
  unfold AbstractHotStuffView.ExistsSent AbstractHotStuffView.nodesSent
  simp only [Partition.count, Dafny.Seq.gen, gt_iff_lt, List.count_pos_iff, List.mem_ofFn]
  exact ⟨⟨d, hlt⟩, by simp [hget, hv]⟩

theorem viewTimelyStep_vtrAtP (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (c0 : JoinProgram.MapContext View HotStuffViewAPI.Context)
    {e : AbstractHotStuffView.ExtraState P}
    (hinv : ChainEdgeInvar pcall0 codec st) (hfb : FrontierBounded st)
    (hq : ProofBuilder.QueryValidity crypto codec
      ((cVx M P Nonce).Qyp crypto codec pcall0) st tr.base qy)
    (hls : AbstractChain.LiveStepCore (interpretPrivateCall pcall0 codec) crypto
      (istate codec st) (aTr pcall0 crypto codec st tr qy))
    (htf : AbstractChain.TimelyAt (frontier st) (istate codec st)
      (aTr pcall0 crypto codec st tr qy))
    (he : st.extra (frontier st) = some e) {d : NodeID} {c l}
    (hvb : (vtrAt crypto codec c0 st (rTr crypto codec tr qy).base tr.abs
      (frontier st)).base = .local_ d c l)
    {x : AbstractHotStuffView.Node} (hx : HonestNode (stAt st (frontier st) e).nodes d x) :
    AbstractHotStuffView.TimelyStep (AbstractHotStuffView.proxy (stAt st (frontier st) e) x)
      (vtrAt crypto codec c0 st (rTr crypto codec tr qy).base tr.abs (frontier st)) := by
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
      have htimely := by
        unfold AbstractChain.TimelyAt at htf
        simp only [aTr] at htf
        rw [hb] at htf
        exact htf _ hni
      have hwl := wrapTransition_local crypto codec c0 st d0
        (ChainImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q ctx) l0 n hpres
      exact LiveLink.viewTimelyStep_at_frontierP pcall0 codec st hinv hfb q d0 ctx l0 n hn
        hctx (fun hep => htimely (Or.inr ⟨frontier st, Nat.le_refl _, hep⟩)) he _ rfl rfl
        (by simp [AbstractHotStuffView.proxy, stAt, nodesOverNat_eq hinv.2.2.2.1, viewNodes])
        rfl _ (by
          simp only [vtrAt]
          rw [Bridge.rTr_base_local crypto codec q hb, hwl])

theorem viewTimelyStep_vtrAtCore (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (c0 : JoinProgram.MapContext View HotStuffViewAPI.Context)
    {e : AbstractHotStuffView.ExtraState P}
    (hinv : ChainEdgeInvar pcall0 codec st) (hfb : FrontierBounded st)
    (hq : ProofBuilder.QueryValidity crypto codec
      ((cVx M P Nonce).Qyp crypto codec pcall0) st tr.base qy)
    (hls : AbstractChain.LiveStepCore (interpretPrivateCall pcall0 codec) crypto
      (istate codec st) (aTr pcall0 crypto codec st tr qy))
    (htf : AbstractChain.TimelyFrom (istate codec st) (aTr pcall0 crypto codec st tr qy))
    (he : st.extra (frontier st) = some e) {d : NodeID} {c l}
    (hvb : (vtrAt crypto codec c0 st (rTr crypto codec tr qy).base tr.abs
      (frontier st)).base = .local_ d c l)
    {x : AbstractHotStuffView.Node} (hx : HonestNode (stAt st (frontier st) e).nodes d x) :
    AbstractHotStuffView.TimelyStep (AbstractHotStuffView.proxy (stAt st (frontier st) e) x)
      (vtrAt crypto codec c0 st (rTr crypto codec tr qy).base tr.abs (frontier st)) :=
  viewTimelyStep_vtrAtP pcall0 crypto codec st tr qy c0 hinv hfb hq hls
    (LiveRegion.timelyFrom_toAt _ htf) he hvb hx

theorem viewTimelyStep_vtrAt (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (c0 : JoinProgram.MapContext View HotStuffViewAPI.Context)
    {e : AbstractHotStuffView.ExtraState P}
    (hinv : ChainEdgeInvar pcall0 codec st) (hfb : FrontierBounded st)
    (hq : ProofBuilder.QueryValidity crypto codec
      ((cVx M P Nonce).Qyp crypto codec pcall0) st tr.base qy)
    (hls : AbstractChain.LiveStep (interpretPrivateCall pcall0 codec) crypto
      (istate codec st) (aTr pcall0 crypto codec st tr qy))
    (htf : AbstractChain.TimelyFrom (istate codec st) (aTr pcall0 crypto codec st tr qy))
    (he : st.extra (frontier st) = some e) {d : NodeID} {c l}
    (hvb : (vtrAt crypto codec c0 st (rTr crypto codec tr qy).base tr.abs
      (frontier st)).base = .local_ d c l)
    {x : AbstractHotStuffView.Node} (hx : HonestNode (stAt st (frontier st) e).nodes d x) :
    AbstractHotStuffView.TimelyStep (AbstractHotStuffView.proxy (stAt st (frontier st) e) x)
      (vtrAt crypto codec c0 st (rTr crypto codec tr qy).base tr.abs (frontier st)) :=
  viewTimelyStep_vtrAtCore pcall0 crypto codec st tr qy c0 hinv hfb hq
    (LiveRegion.liveStepP_toCore (LiveRegion.liveStep_toP 0 hls)) htf he hvb hx

theorem regionExtraKept_of (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (htier : LiveRegion.RegionTier st)
    (hok : LiveRegion.StepOk pcall0 crypto codec st tr qy)
    (hls : AbstractChain.LiveStepCore (interpretPrivateCall pcall0 codec) crypto
      (istate codec st) (aTr pcall0 crypto codec st tr qy))
    (htw : AbstractChain.TimelyAt (frontier st) (istate codec st)
      (aTr pcall0 crypto codec st tr qy))
    (hlk : LacksCommit st (frontier st) (uncommitted st (frontier st))) :
    ∃ ex, (nextState pcall0 crypto codec st tr qy).extra (frontier st) = some ex ∧
      ex.committing = true ∧ ex.cstable = true ∧ ∃ v pf, ex.send = some (v, some pf) := by
  obtain ⟨hs, hy, hF, hR⟩ := htier
  obtain ⟨⟨ex, hex, hc, hcs, v, pf, hsend⟩, hquiet, -⟩ := hR
  cases hb : tr.base with
  | global g =>
    rw [KeptExtra.nextState_extra_global pcall0 crypto codec st qy hb]
    exact ⟨ex, hex, hc, hcs, v, pf, hsend⟩
  | local_ d ctx l =>
    rw [Bridge.nextState_extra_local pcall0 crypto codec st qy hb]
    obtain ⟨e', he', hcase⟩ :=
      joinExtra_at pcall0 crypto codec st (rTr crypto codec tr qy) (frontier st) ex hex
    refine ⟨e', he', ?_⟩
    rcases hcase with rfl | ⟨d', c, l', node, xz, hvb, hn, rfl⟩
    · exact ⟨hc, hcs, v, pf, hsend⟩
    have hT := viewTimelyStep_vtrAtP pcall0 crypto codec st tr qy (ctx0 M P Nonce) hok.1 hF
      hok.2.1 hls htw hex hvb hn
    replace hT : AbstractHotStuffView.TimelyStep _ (vtrAt crypto codec (ctx0 M P Nonce) st
        (rTr crypto codec tr qy).base (rTr crypto codec tr qy).abs (frontier st)) := hT
    have hnac := not_allCommitted_of pcall0 crypto codec st tr qy hok hlk ex
    generalize vtrAt crypto codec (ctx0 M P Nonce) st (rTr crypto codec tr qy).base
      (rTr crypto codec tr qy).abs (frontier st) = vtr at hvb hT ⊢
    have hguard : AbstractHotStuffView.NotStoppedOk node c ∧
        AbstractHotStuffView.MayVoteSend ex node c := by
      have hT' := hT
      unfold AbstractHotStuffView.TimelyStep at hT'
      rw [hvb] at hT'
      rcases hT' with ⟨hcc, -⟩ | ⟨-, hleft, hmv⟩
      · refine ⟨Or.inr hcc, ?_⟩
        rintro ⟨-, -, -, -, h5⟩
        exfalso
        rw [Option.isNone_iff_eq_none] at h5
        simp [AbstractHotStuffView.proxy, h5] at hcc
      · refine ⟨Or.inl ⟨fun hv => hquiet ?_, hleft⟩, hmv⟩
        have hn' := hn
        simp only [stAt, nodesOverNat_eq hok.1.2.2.2.1] at hn'
        exact existsSent_of hn' hv
    have hact : ((AbstractHotStuffView.proxy (stAt st (frontier st) ex) node).xz.active ||
        (!(AbstractHotStuffView.proxy (stAt st (frontier st) ex) node).xz.committed &&
          ex.committing)) = true := by
      simp [AbstractHotStuffView.proxy, AbstractHotStuffView.summarize, hnac, hc]
    refine ⟨?_, ?_, ?_⟩
    · simp only [AbstractHotStuffView.nextExtra, hvb, decide_eq_true_eq]
      exact Or.inr (Or.inl ⟨hs, hc, Or.inl hT⟩)
    · simp only [AbstractHotStuffView.nextExtra, hvb, decide_eq_true_eq]
      unfold AbstractHotStuffView.NextCommitProtocolStable
      rw [hvb]
      dsimp only
      rw [ite_cond_eq_true _ _ (eq_true ⟨hcs, hact, fun _ => hguard⟩)]
      exact Or.inl hs
    · simp [AbstractHotStuffView.nextExtra, hvb, AbstractHotStuffView.nextSend,
        AbstractHotStuffView.proxy, stAt, hsend]

theorem nextNodeLocal_receives (pc : AbstractHotStuffView.PrivateCall P)
    (crypto : Cryptosystem Nonce) (vcodec : Codec.Bytes M)
    (sp : AbstractHotStuffView.StateProxy P) (trk : AbstractHotStuffView.Transition P Nonce)
    {dest : NodeID} {ctx : HotStuffViewAPI.Context} {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : trk.base = .local_ dest ctx l)
    (hl : match l with | .message .. => True | _ => False)
    (h : AbstractHotStuffView.NewViewReceiveTransitionOk vcodec pc sp dest
          (EnumeratedNetwork.transitionEvent crypto trk.base) ctx.unseal_ ctx.checkEntry
          ctx.checkEarlierCertificate ∨
        AbstractHotStuffView.CommitReceiveTransitionOk vcodec pc sp dest
          (EnumeratedNetwork.transitionEvent crypto trk.base) ctx.unseal_) :
    (AbstractHotStuffView.nextNodeLocal pc crypto vcodec sp trk).ccert.isSome = true ∨
      (AbstractHotStuffView.nextNodeLocal pc crypto vcodec sp trk).nvrecv = true := by
  cases l with
  | message cr src msg ps =>
    rw [hb] at h
    unfold AbstractHotStuffView.nextNodeLocal
    simp only [hb]
    split_ifs <;> simp_all [EnumeratedNetwork.transitionEvent]
  | _ => exact hl.elim

theorem regionExtraKept_holds (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : LiveRegion.RegionExtraKept pcall0 crypto codec := by
  intro st tr qy w hNF
  obtain ⟨htier, hok, hp, -⟩ := hNF
  exact regionExtraKept_of pcall0 crypto codec st tr qy htier hok
    (LiveRegion.liveStepP_toCore (LiveRegion.liveStep_toP 0 hp.2.2.2.2.2.1))
    (LiveRegion.timelyFrom_toAt _ hp.2.2.2.2.2.2)
    (LiveRegion.uncommitted_lacks pcall0 crypto codec st tr qy w htier hp)

theorem fair_delivers_holds (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (atask : AbstractChain.Task) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query)
    (hpre : LiveRotate.Pre pcall0 params crypto codec st tr qy)
    (hnf : ¬ LiveRotate.Fair2 pcall0 params crypto codec atask st tr qy)
    (hs : st.stable = true) (hF : FrontierBounded st)
    (hcf : LiveRotate.ChildFair pcall0 crypto codec st tr qy
      (.extraF (frontier st, .terminateF (lagger st (frontier st))))) :
    ¬ Lacks (nextState pcall0 crypto codec st tr qy) (frontier st)
      (lagger st (frontier st)) := by
  have hap := LiveRegion.nf_premise _ _ _ _ hnf
  have hok : StepOk pcall0 crypto codec st tr qy := hpre
  have hinv := hok.1
  have hlive : LiveViews st := hinv.2.2.2.1
  have hgap : AbstractChain.NoGapFrom (st.nodes.map fun o => o.map interpretNode) (frontier st) := by
    rw [← istate_nodes codec st]
    exact hap.noGap.mono (LiveRegion.w_le_frontier codec st hF hap.someEntered)
  obtain ⟨ex, hex⟩ := Option.isSome_iff_exists.mp (hlive (frontier st)).1
  have hlg : Lacks st (frontier st) (lagger st (frontier st)) := by
    obtain ⟨id, n, hn, -⟩ := frontier_spec st hF
    have h1 : ∃ id, Lacks st (frontier st) id := ⟨id, LiveInvar.lacks_frontier st hF hgap id n hn⟩
    simp only [lagger, h1, dite_true]; exact Nat.find_spec h1
  obtain ⟨n, hn, hnv, hcc⟩ := hlg
  have hn' : st.nodes[lagger st (frontier st)]? = some (some n) := hn
  have hm : Dafny.IMap.Mem st.extra (frontier st) := by simp [Dafny.IMap.Mem, hex]
  have hv := hcf hm
  simp only [Dafny.IMap.get, hex] at hv
  have hxs : HonestNode (stAt st (frontier st) ex).nodes (lagger st (frontier st))
      (viewNode n (frontier st)) := by
    show (ProofBuilder.nodesOverNat st.nodes (frontier st))[_]? = _
    rw [nodesOverNat_eq hlive]
    simp [viewNodes, hn', viewNode]
  have hls := viewLiveStep_vtrAt pcall0 crypto codec st tr qy (ctx0 M P Nonce) hinv hF hok.2.1
    hap.liveStep hex
  have hv' : AbstractHotStuffView.Fair (pcallAt pcall0 codec (frontier st)) crypto
      (JoinProgram.codecAt codec (frontier st)) (.terminateF (lagger st (frontier st)))
      (stAt st (frontier st) ex)
      (vtrAt crypto codec (ctx0 M P Nonce) st (rTr crypto codec tr qy).base tr.abs
        (frontier st)) := hv
  have hstart : AbstractHotStuffView.SomeNodeStarted (stAt st (frontier st) ex).nodes := by
    obtain ⟨id, n0, hn0, he0⟩ := frontier_spec st hF
    have hn0' : st.nodes[id]? = some (some n0) := hn0
    refine ⟨id, viewNode n0 (frontier st), ?_, he0⟩
    show (ProofBuilder.nodesOverNat st.nodes (frontier st))[_]? = _
    rw [nodesOverNat_eq hlive]
    simp [viewNodes, hn0', viewNode]
  have hnhc : AbstractHotStuffView.NoHonestCommit (stAt st (frontier st) ex).nodes := by
    show AbstractHotStuffView.NoHonestCommit (ProofBuilder.nodesOverNat st.nodes (frontier st))
    rw [nodesOverNat_eq hlive]
    exact LiveInvar.noHonestCommit_frontier st hF hgap
  have hmatch := hv' _ hxs ⟨by simp [hnv], by simp [hcc], hstart, hnhc, hs, hls⟩
  generalize hvt : vtrAt crypto codec (ctx0 M P Nonce) st (rTr crypto codec tr qy).base tr.abs
    (frontier st) = vtr at hmatch
  split at hmatch
  case h_2 => exact hmatch.elim
  rename_i d' c cr src msg ps hb'
  obtain ⟨rfl, hrecv⟩ := hmatch
  have hb'' := hb'
  rw [← hvt] at hb''
  simp only [vtrAt] at hb''
  obtain ⟨c1, l1, hw⟩ := ProofStep.baseTransitionAt_dest codec _ _ _ c _ hb''
  have hr := wrapTransition_eq_local crypto codec (ctx0 M P Nonce) st _ _ c1 l1 n hn' hw
  rcases hb : tr.base with g | ⟨d0, ctx, l0⟩
  · rw [Bridge.rTr_base_global crypto codec qy hb] at hr; cases hr
  rintro ⟨n2, hn2, hnv2, hcc2⟩
  rw [Bridge.nextState_nodes_local pcall0 crypto codec st qy hb] at hn2
  obtain ⟨n0, hn0, rfl⟩ := joinNodes_honest_pre pcall0 crypto codec st _ _ n2 hn2
  obtain rfl := honest_unique hn0 hn
  cases hxw : n0 (frontier st) with
  | none =>
    obtain ⟨hlt0, hget⟩ := List.getElem?_eq_some_iff.mp hn0
    have := (hlive (frontier st)).2 _ hlt0 n0 (by simpa using hget)
    simp [hxw] at this
  | some x =>
  have hxv := InvarCtx.viewNode_of_some hxw
  rw [viewNode_joinNode pcall0 crypto codec st _ _ n0 (frontier st) x ex hxw hex] at hnv2 hcc2
  rw [hxv] at hxs hrecv
  have hlt : lagger st (frontier st) < (stAt st (frontier st) ex).nodes.length :=
    (List.getElem?_eq_some_iff.mp hxs).1
  have hrx := nextNodeLocal_receives _ crypto _ _ vtr hb' trivial hrecv
  have hnn : AbstractHotStuffView.nextNode (pcallAt pcall0 codec (frontier st)) crypto
      (JoinProgram.codecAt codec (frontier st)) (stAt st (frontier st) ex) vtr
      (lagger st (frontier st)) x =
      AbstractHotStuffView.nextNodeLocal (pcallAt pcall0 codec (frontier st)) crypto
        (JoinProgram.codecAt codec (frontier st))
        (AbstractHotStuffView.proxy (stAt st (frontier st) ex) x) vtr := by
    unfold AbstractHotStuffView.nextNode
    rw [hb']
    simp [hlt]
  have hvt' : vtrAt crypto codec (ctx0 M P Nonce) st (rTr crypto codec tr qy).base
      (rTr crypto codec tr qy).abs (frontier st) = vtr := hvt
  rw [hvt'] at hnv2 hcc2
  rw [hnn] at hnv2 hcc2
  rcases hrx with h | h
  · rw [hcc2] at h; cases h
  · rw [hnv2] at h; cases h

end LiveOpenD

end ChainRestriction
