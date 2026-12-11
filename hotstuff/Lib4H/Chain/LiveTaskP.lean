import Lib4H.Chain.LiveRotateP
import Lib4H.Chain.LiveClosed

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace LiveTaskP

variable {M P Nonce : Type}

open LiveRegion LivePending LiveOpenA LiveOpenD LiveRotateP

theorem measureP_le_three (codec : Codec.Bytes (View × M)) (p : NodeID)
    (atask : AbstractChain.Task) (st : State P) (hs : st.stable = true) (hy : SyncOk st) :
    (measureP codec p atask st).1.1 ≤ 3 := by
  unfold measureP
  simp only [hs, hy, not_true_eq_false, ↓reduceIte]
  split_ifs <;> simp

theorem unsyncP_ok (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (p : NodeID) (atask : AbstractChain.Task) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hlive : LiveViews st) (hs : st.stable = true) (hy : ¬ SyncOk st) :
    GoalP pcall0 crypto codec p atask st tr qy := by
  have hm : measureP codec p atask st = ((8, 0), .tickF) := by simp [measureP, hs, hy]
  have hs' := stable_nextState pcall0 crypto codec st tr qy hs
  unfold GoalP
  rw [hm]
  by_cases hy' : SyncOk (nextState pcall0 crypto codec st tr qy)
  · have := measureP_le_three codec p atask _ hs' hy'
    exact .inl (Or.inl (by simp only; omega))
  · have hm' : measureP codec p atask (nextState pcall0 crypto codec st tr qy) =
        ((8, 0), .tickF) := by simp [measureP, hs', hy']
    exact .inr ⟨fun hf => hy' (syncOk_tick pcall0 crypto codec st tr qy hlive hs hf),
      by rw [hm'], by rw [hm']⟩

theorem fair_deliversP (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (p : NodeID) (w : View) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query)
    (hpre : LiveRotate.Pre pcall0 params crypto codec st tr qy)
    (hap : LiveRegion.APremiseP (interpretPrivateCall pcall0 codec) crypto p w (istate codec st)
      (LiveRegion.aTr pcall0 crypto codec st tr qy))
    (hs : st.stable = true) (hF : FrontierBounded st)
    (hcf : LiveRotate.ChildFair pcall0 crypto codec st tr qy
      (.extraF (frontier st, .terminateF (lagger st (frontier st))))) :
    ¬ Lacks (nextState pcall0 crypto codec st tr qy) (frontier st)
      (lagger st (frontier st)) := by
  have hok : StepOk pcall0 crypto codec st tr qy := hpre
  have hinv := hok.1
  have hlive : LiveViews st := hinv.2.2.2.1
  have hgap : AbstractChain.NoGapFrom (st.nodes.map fun o => o.map interpretNode) (frontier st) := by
    rw [← istate_nodes codec st]
    exact hap.2.2.2.1.mono (LiveRegion.w_le_frontier codec st hF hap.2.2.1)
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
  have hls := viewLiveStep_vtrAtCore pcall0 crypto codec st tr qy (ctx0 M P Nonce) hinv hF hok.2.1
    (LiveRegion.liveStepP_toCore hap.2.2.2.2.2.2.1) hex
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

def ArrivePendingP (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ (p : NodeID) (w : View) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query),
    StepNFP pcall0 params crypto codec p w st tr qy →
    st.stable = true → SyncOk st → FrontierBounded st →
    ¬ RegionAt st (frontier st) → ¬ PendingRP st p (frontier st) →
    FrontierBounded (nextState pcall0 crypto codec st tr qy) →
    frontier (nextState pcall0 crypto codec st tr qy) = frontier st + 1 →
    PrimedP st p (frontier st) →
    RegionAt (nextState pcall0 crypto codec st tr qy) (frontier st + 1) ∨
      PendingR (nextState pcall0 crypto codec st tr qy) (frontier st + 1)

def RegionTierP (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ (p : NodeID) (w : View) (atask : AbstractChain.Task) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query),
    StepNFP pcall0 params crypto codec p w st tr qy →
    st.stable = true → SyncOk st → FrontierBounded st → RegionAt st (frontier st) →
    GoalP pcall0 crypto codec p atask st tr qy

def PendingTierP (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ (p : NodeID) (w : View) (atask : AbstractChain.Task) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query),
    StepNFP pcall0 params crypto codec p w st tr qy →
    st.stable = true → SyncOk st → FrontierBounded st → ¬ RegionAt st (frontier st) →
    PendingRP st p (frontier st) →
    GoalP pcall0 crypto codec p atask st tr qy

theorem rotateFactsP (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (hA : ArrivePendingP pcall0 params crypto codec)
    (p : NodeID) (w : View) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hN : StepNFP pcall0 params crypto codec p w st tr qy)
    (hs : st.stable = true) (hy : SyncOk st) (hF : FrontierBounded st)
    (hr : ¬ RegionAt st (frontier st)) (hp : ¬ PendingRP st p (frontier st)) :
    RotateFactsP st (nextState pcall0 crypto codec st tr qy) p
      (LiveRotate.ChildFair pcall0 crypto codec st tr qy
        (.extraF (frontier st, .terminateF (lagger st (frontier st))))) := by
  have hpre := hN.1
  have hap := hN.2.1
  have hP : RefAssemble.StepPremise pcall0 params crypto codec st tr qy := hpre
  have hng : AbstractChain.NoGapFrom (st.nodes.map fun o => o.map interpretNode)
      (frontier st) := by
    have h4 : AbstractChain.NoGapFrom (istate codec st).nodes (frontier st) :=
      hap.2.2.2.1.mono (LiveRegion.w_le_frontier codec st hF hap.2.2.1)
    rwa [istate_nodes] at h4
  have hgood := LiveDesignated.goodP_next pcall0 crypto codec st tr qy hP.1.2.2.2.1 p
  obtain ⟨np, hnp⟩ := hap.2.2.2.2.2.1
  obtain ⟨n0, hn0, -⟩ := LiveLink.honest_istate codec st hnp
  exact
    { stable' := stable_nextState pcall0 crypto codec st tr qy hs
      syncOk_kept := syncOk_kept pcall0 crypto codec st tr qy hP.1.2.2.2.1 hs hy
      nodesLen := LiveStepInvar.nodes_length pcall0 crypto codec st tr qy
      goodP_iff := hgood
      noGap := hng
      frontier_step := fun hF' => by
        obtain ⟨-, h1, h2⟩ := LiveStepInvar.frontier_step pcall0 params crypto codec st tr qy hP
          (LiveOpenC.votesEntered_holds pcall0 codec st hP.1) hF
          (LiveTask.entriesBounded_of _ hF')
        rcases Nat.eq_or_lt_of_le h1 with e | e
        · exact Or.inl e.symm
        · exact Or.inr (Nat.le_antisymm h2 e)
      lack_mono := fun id hl => by
        obtain ⟨n', hn', -⟩ := hl
        obtain ⟨n, hn⟩ := LiveStepInvar.honest_pre pcall0 crypto codec st tr qy id n' hn'
        exact LiveInvar.lacks_frontier st hF hng id n hn
      arrive_pending := fun hF' hfr hg => by
        rcases hA p w st tr qy hN hs hy hF hr hp hF' hfr
            (LiveDesignated.primedP_of_invar pcall0 codec st hP.1 hF p hg) with h | h
        · exact Or.inl h
        · exact Or.inr ⟨((hgood _).mpr hg).1, h⟩
      fair_delivers := fun hc _ _ =>
        fair_deliversP pcall0 params crypto codec p w st tr qy hpre hap hs hF hc
      togo_lt := LiveDesignated.togoP_lt_bound pcall0 codec st hP.1 p ⟨n0, hn0⟩ (frontier st) }

theorem taskP_at (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (hA : ArrivePendingP pcall0 params crypto codec)
    (hR : RegionTierP pcall0 params crypto codec)
    (hPd : PendingTierP pcall0 params crypto codec)
    (p : NodeID) (w : View) (atask : AbstractChain.Task) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hN : StepNFP pcall0 params crypto codec p w st tr qy) :
    GoalP pcall0 crypto codec p atask st tr qy := by
  have hap := hN.2.1
  have hinv : ChainEdgeInvar pcall0 codec st := hN.1.1
  by_cases hs : st.stable = true
  swap
  · exact absurd hap.2.2.2.2.1 hs
  by_cases hy : SyncOk st
  swap
  · exact unsyncP_ok pcall0 crypto codec p atask st tr qy hinv.2.2.2.1 hs hy
  by_cases hF : FrontierBounded st
  swap
  · obtain ⟨B, hB⟩ := hinv.2.2.2.2.entriesBounded
    exact (hF ⟨⟨_, LiveLink.someEnteredAt_of_istate codec st hap.2.2.1⟩,
      B, fun u ⟨id, n, hn, he⟩ => hB id n u hn he⟩).elim
  by_cases hRg : RegionAt st (frontier st)
  · exact hR p w atask st tr qy hN hs hy hF hRg
  by_cases hPd' : PendingRP st p (frontier st)
  · exact hPd p w atask st tr qy hN hs hy hF hRg hPd'
  exact rotateP_ok pcall0 crypto codec p atask st tr qy hs hy hF hRg hPd'
    (rotateFactsP pcall0 params crypto codec hA p w st tr qy hN hs hy hF hRg hPd')

end LiveTaskP

end ChainRestriction
