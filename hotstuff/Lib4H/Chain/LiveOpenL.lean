import Lib4H.Chain.LiveOpenJ

open Runtime (NodeID Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction
namespace LiveOpenL
variable {M P Nonce : Type}

theorem nvrecv_rise (pc : AbstractHotStuffView.PrivateCall P) (crypto : Cryptosystem Nonce)
    (vcodec : Codec.Bytes M) (sp : AbstractHotStuffView.StateProxy P)
    (trk : AbstractHotStuffView.Transition P Nonce)
    {d : NodeID} {kc : HotStuffViewAPI.Context}
    {lw : EnumeratedNetwork.LocalTransition Nonce}
    (hk : trk.base = .local_ d kc lw) (h0 : sp.node.nvrecv = false)
    (h1 : (AbstractHotStuffView.nextNodeLocal pc crypto vcodec sp trk).nvrecv = true) :
    (∃ cr src msg ps, lw = .message cr src msg ps) ∧
    AbstractHotStuffView.NewViewReceiveTransitionOk vcodec pc sp d
      (EnumeratedNetwork.transitionEvent crypto trk.base) kc.unseal_ kc.checkEntry
      kc.checkEarlierCertificate := by
  have hm : ∃ cr src msg ps, lw = .message cr src msg ps := by
    by_contra hc
    push_neg at hc
    have := RefNodeChanged.nvrecv_nonmsg pc crypto vcodec sp trk hk hc
    rw [h0] at this; rw [this] at h1; cases h1
  refine ⟨hm, ?_⟩
  obtain ⟨cr, src, msg, ps, rfl⟩ := hm
  by_contra hNV
  simp only [AbstractHotStuffView.nextNodeLocal, hk] at h1
  split_ifs at h1 <;> (try split at h1) <;> (try split_ifs at h1) <;> simp_all

theorem viewChangeStep_of_nvr (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P) (q : Query) (r : ChainAPI.Reads)
    {d : NodeID} {evt : Event} {n : Node} {w : View} {e : AbstractHotStuffView.ExtraState P}
    (hqv : ChildQueryValid pcall0 crypto codec st d evt q) (hlive : LiveViews st)
    (hpv : ViewParams st) (hn : HonestNode st.nodes d n) (he : st.extra w = some e)
    (msg : Runtime.Message) (sigs : List Signature)
    (hmv : (interpretPrivateCall pcall0 codec).msgView msg = some w)
    (hnv : AbstractHotStuffView.NewViewReceiveTransitionOk (JoinProgram.codecAt codec w)
      (pcallAt pcall0 codec w) (AbstractHotStuffView.proxy (stAt st w e) (viewNode n w)) d
      (.message msg sigs) (ChainImplementation.unsealProposal r q w)
      (ChainImplementation.checkEntry q w) (ChainImplementation.checkEarlier q w)) :
    AbstractChain.ViewChangeStep (interpretPrivateCall pcall0 codec) (interpretPrivate st)
      r d (.message msg sigs) w := by
  have hl := viewChangeLocalized_of hqv hpv
  refine ⟨hmv, ?_⟩
  rw [unseal_eq hqv hl]
  change privateViewChange pcall0 codec w
      (ChainImplementation.unsealProposal r q w) (interpretPrivate st) d msg sigs = true
  unfold privateViewChange
  have he' : (interpretPrivate st).extra w = some e := he
  rw [he']
  simp only [decide_eq_true_eq]
  refine ⟨n, hn, ?_⟩
  rw [entryFuture_eq hqv hl, earlier_eq hqv]
  exact (newViewReceive_congr (JoinProgram.codecAt codec w)
      (pcallAt pcall0 codec w)
      (AbstractHotStuffView.proxy (viewState (interpretPrivate st) w e) (viewNode n w))
      (AbstractHotStuffView.proxy (stAt st w e) (viewNode n w)) d
      (.message msg sigs) (ChainImplementation.unsealProposal r q w)
      (ChainImplementation.checkEntry q w)
      (ChainImplementation.checkEarlier q w) rfl rfl
      (by simp only [AbstractHotStuffView.proxy, AbstractHotStuffView.summarize,
            stAt, viewState, interpretPrivate, nodesOverNat_eq hlive w]
          exact decide_eq_decide.mpr Iff.rfl)
      (by simp only [AbstractHotStuffView.proxy, AbstractHotStuffView.summarize,
            stAt, viewState, interpretPrivate, nodesOverNat_eq hlive w]
          exact decide_eq_decide.mpr Iff.rfl)).mpr hnv

open LiveRegion LivePending LiveOpenA

theorem heardViewChange_holds (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : LiveOpenJ.HeardViewChange pcall0 params crypto codec := by
  intro st tr qy w hps _hs _hy _hF hPd _hfr hH
  obtain ⟨_hW1, ⟨exc, exp, id, node, hexc, hexp, hlead, hn, hnv0, -⟩, -⟩ := hPd
  obtain ⟨hI, hQ, -⟩ := hps.1
  have hlive : LiveViews st := hI.2.2.2.1
  have hpv : ViewParams st := hI.2.2.2.2.params
  have hL : ∀ u, leaderAt (nextState pcall0 crypto codec st tr qy) u = leaderAt st u := by
    intro u
    have h1 := extra_params_next pcall0 crypto codec st tr qy hlive u
    have h2 := LiveStepInvar.nodes_length pcall0 crypto codec st tr qy
    unfold leaderAt
    rw [h2]
    cases h3 : (nextState pcall0 crypto codec st tr qy).extra u <;>
      cases h4 : st.extra u <;> simp_all
  have hH' := fun n' hn' => hH id n' (by rw [hL]; exact hlead) hn'
  obtain ⟨hlt0, hget⟩ := List.getElem?_eq_some_iff.mp hn
  cases hxw : node (frontier st - 1) with
  | none =>
    have := (hlive (frontier st - 1)).2 _ hlt0 node (by simpa using hget)
    simp [hxw] at this
  | some x =>
  have hxv := InvarCtx.viewNode_of_some hxw
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · have := hH' node (by rw [Bridge.nextState_nodes_global pcall0 crypto codec st qy hb]; exact hn)
    rw [hnv0] at this; cases this
  obtain ⟨n', hn'⟩ := joinNodes_honest_post pcall0 crypto codec st (rTr crypto codec tr qy) id node hn
  have hnext := hH' n' (by rw [Bridge.nextState_nodes_local pcall0 crypto codec st qy hb]; exact hn')
  obtain ⟨n0, hn0, rfl⟩ := joinNodes_honest_pre pcall0 crypto codec st _ _ n' hn'
  obtain rfl := honest_unique hn hn0
  rw [viewNode_joinNode pcall0 crypto codec st _ _ node (frontier st - 1) x exp hxw hexp] at hnext
  rw [hxv] at hnv0
  generalize hvt : vtrAt crypto codec (ctx0 M P Nonce) st (rTr crypto codec tr qy).base
    (rTr crypto codec tr qy).abs (frontier st - 1) = vtr at hnext
  unfold AbstractHotStuffView.nextNode at hnext
  split at hnext
  case h_2 => rw [hnv0] at hnext; cases hnext
  rename_i dest kc lw hvb
  split_ifs at hnext with hid
  swap
  · rw [hnv0] at hnext; cases hnext
  obtain ⟨⟨cr, src, msg, ps, rfl⟩, hNV⟩ := nvrecv_rise _ crypto _ _ vtr hvb
    (by simpa [AbstractHotStuffView.proxy] using hnv0) hnext
  obtain ⟨rfl, -⟩ := hid
  have hvb' := hvb
  rw [← hvt] at hvb'
  simp only [vtrAt] at hvb'
  obtain ⟨jctx, m, hw, hdec, hkc⟩ := baseTransitionAt_message codec _ _ _ _ _ _ _ _ hvb'
  have hr := wrapTransition_eq_local crypto codec (ctx0 M P Nonce) st _ _ jctx _ node hn hw
  have hdl : d = id ∧ l = .message cr src msg ps := by
    cases qy with
    | none =>
      rw [Bridge.rTr_base_local_none crypto codec hb] at hr
      simp only [EnumeratedNetwork.Transition.local_.injEq] at hr
      exact ⟨hr.1, hr.2.2⟩
    | some q =>
      rw [Bridge.rTr_base_local crypto codec q hb] at hr
      simp only [EnumeratedNetwork.Transition.local_.injEq] at hr
      exact ⟨hr.1, hr.2.2⟩
  obtain ⟨hdi, rfl⟩ := hdl
  subst hdi
  obtain ⟨q, rfl⟩ : ∃ q, qy = some q := by
    have := hQ.1
    rw [hb] at this
    have hs : (st.nodes[d]'hlt0).isSome = true := by rw [hget]; rfl
    simp only [hlt0, hs, getElem!_pos st.nodes d hlt0, and_self, true_iff] at this
    exact Option.isSome_iff_exists.mp this
  have hqv : ChildQueryValid pcall0 crypto codec st d
      (EnumeratedNetwork.transitionEvent crypto tr.base) q := by
    have := hQ.2 q rfl
    rw [hb] at this ⊢
    exact this
  rw [Bridge.rTr_base_local crypto codec q hb] at hr
  simp only [EnumeratedNetwork.Transition.local_.injEq] at hr
  obtain ⟨-, rfl, -⟩ := hr
  subst hkc
  rw [hvb, ChainRestriction.context_kctx] at hNV
  have hmv : (interpretPrivateCall pcall0 codec).msgView msg = some (frontier st - 1) := by
    simp [interpretPrivateCall, hdec]
  refine ⟨d, c, cr, src, msg, ps, node, rfl, hn, ?_, hmv, ?_⟩
  · simp only [leaderAt, hexc, Option.map_some, Option.some.injEq] at hlead
    rw [← hlead]
    simp only [AbstractChain.leader, AbstractHotStuffView.leader,
      hpv (frontier st) exc hexc, (hI.2.2.2.2.leaders (frontier st) exc hexc).symm]
  · exact viewChangeStep_of_nvr pcall0 crypto codec st q c.toReads hqv hlive hpv hn hexp msg _
      hmv (by rw [hxv]; exact hNV)

end LiveOpenL
end ChainRestriction
