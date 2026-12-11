import Lib4H.Chain.LiveTaskP
import Lib4H.Chain.LiveArriveP
import Lib4H.Chain.PcommitCovers
import Lib4H.Chain.Final

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace LiveAdvance

variable {M P Nonce : Type}

open LiveRegion LivePending LiveOpenA LiveOpenD LiveRotateP LiveTaskP

def APremiseAdv {Pr : Type} (pcall : AbstractChain.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (w : View) (st : AbstractChain.State Pr)
    (tr : AbstractChain.Transition Pr Nonce) : Prop :=
  AbstractChain.SomeEntered st.nodes w ∧
  (∀ u, w < u → ¬ AbstractChain.SomeEntered st.nodes u) ∧
  AbstractChain.NoGapFrom st.nodes w ∧
  st.stable = true ∧
  AbstractChain.LiveStepCore pcall crypto st tr

def AConclusionAdv {Pr : Type} (pcall : AbstractChain.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (w : View) (st : AbstractChain.State Pr)
    (tr : AbstractChain.Transition Pr Nonce) : Prop :=
  match tr.base with
  | .local_ dest _ _ =>
    ∃ node, HonestNode st.nodes dest node ∧
    ∃ u, w < u ∧ (node.views u).entry = none ∧
      ((AbstractChain.nextNodeLocal pcall crypto st node tr).views u).entry.isSome = true
  | .global _ => False

def StepNFAdv (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (w : View) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) : Prop :=
  LiveRotate.Pre pcall0 params crypto codec st tr qy ∧
  APremiseAdv (interpretPrivateCall pcall0 codec) crypto w (istate codec st)
    (aTr pcall0 crypto codec st tr qy) ∧
  ¬ AConclusionAdv (interpretPrivateCall pcall0 codec) crypto w (istate codec st)
    (aTr pcall0 crypto codec st tr qy)

def GoalAdv (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) : Prop :=
  Orders.NatNat (measureAdv codec (nextState pcall0 crypto codec st tr qy)).1
      (measureAdv codec st).1 ∨
  (¬ LiveRotate.ChildFair pcall0 crypto codec st tr qy (measureAdv codec st).2 ∧
    (measureAdv codec st).1 = (measureAdv codec (nextState pcall0 crypto codec st tr qy)).1 ∧
    (measureAdv codec st).2 = (measureAdv codec (nextState pcall0 crypto codec st tr qy)).2)

def ArrivalAdv (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ (st : State P) tr qy (w : View),
    RefAssemble.StepPremise pcall0 params crypto codec st tr qy →
    ¬ SomeEnteredAt st (w + 1) →
    SomeEnteredAt (nextState pcall0 crypto codec st tr qy) (w + 1) →
    AConclusionAdv (interpretPrivateCall pcall0 codec) crypto w (istate codec st)
      (aTr pcall0 crypto codec st tr qy)

theorem someEntered_istate_of (codec : Codec.Bytes (View × M)) (st : State P) {u : View}
    (h : SomeEnteredAt st u) : AbstractChain.SomeEntered (istate codec st).nodes u := by
  obtain ⟨id, n, hn, he⟩ := h
  exact ⟨id, _, LiveLink.honest_istate_of codec st hn, he⟩

theorem frontier_eq (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P) {w : View}
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query)
    (hap : APremiseAdv (interpretPrivateCall pcall0 codec) crypto w (istate codec st)
      (aTr pcall0 crypto codec st tr qy)) :
    FrontierBounded st ∧ frontier st = w := by
  have h1 := LiveLink.someEnteredAt_of_istate codec st hap.1
  have hb : ∀ u, SomeEnteredAt st u → u ≤ w := fun u hu =>
    Nat.le_of_not_lt fun hlt => hap.2.1 u hlt (someEntered_istate_of codec st hu)
  have hF : FrontierBounded st := ⟨⟨w, h1⟩, w, hb⟩
  exact ⟨hF, Nat.le_antisymm (hb _ (frontier_spec st hF)) (frontier_greatest st hF w h1)⟩

theorem fair_deliversAdv (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query)
    (hpre : LiveRotate.Pre pcall0 params crypto codec st tr qy)
    (hgap0 : AbstractChain.NoGapFrom (istate codec st).nodes (frontier st))
    (hcore : AbstractChain.LiveStepCore (interpretPrivateCall pcall0 codec) crypto
      (istate codec st) (aTr pcall0 crypto codec st tr qy))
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
    exact hgap0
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
    hcore hex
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

theorem measureAdv_le_three (codec : Codec.Bytes (View × M)) (st : State P)
    (hs : st.stable = true) (hy : SyncOk st) : (measureAdv codec st).1.1 ≤ 3 := by
  unfold measureAdv
  simp only [hs, hy, not_true_eq_false, ↓reduceIte]
  split_ifs <;> simp

theorem unsyncAdv_ok (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hlive : LiveViews st) (hs : st.stable = true) (hy : ¬ SyncOk st) :
    GoalAdv pcall0 crypto codec st tr qy := by
  have hm : measureAdv codec st = ((8, 0), .tickF) := by simp [measureAdv, hs, hy]
  have hs' := stable_nextState pcall0 crypto codec st tr qy hs
  unfold GoalAdv
  rw [hm]
  by_cases hy' : SyncOk (nextState pcall0 crypto codec st tr qy)
  · have := measureAdv_le_three codec _ hs' hy'
    exact .inl (Or.inl (by simp only; omega))
  · have hm' : measureAdv codec (nextState pcall0 crypto codec st tr qy) =
        ((8, 0), .tickF) := by simp [measureAdv, hs', hy']
    exact .inr ⟨fun hf => hy' (syncOk_tick pcall0 crypto codec st tr qy hlive hs hf),
      by rw [hm'], by rw [hm']⟩

theorem frontier_stays (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (hA : ArrivalAdv pcall0 params crypto codec)
    (w : View) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hN : StepNFAdv pcall0 params crypto codec w st tr qy)
    (hF : FrontierBounded st) (hfw : frontier st = w)
    (hF' : FrontierBounded (nextState pcall0 crypto codec st tr qy)) :
    frontier (nextState pcall0 crypto codec st tr qy) = frontier st := by
  have hP : RefAssemble.StepPremise pcall0 params crypto codec st tr qy := hN.1
  obtain ⟨-, h1, h2⟩ := LiveStepInvar.frontier_step pcall0 params crypto codec st tr qy hP
    (LiveOpenC.votesEntered_holds pcall0 codec st hP.1) hF
    (LiveTask.entriesBounded_of _ hF')
  rcases Nat.eq_or_lt_of_le h1 with e | e
  · exact e.symm
  · exfalso
    have e2 : frontier (nextState pcall0 crypto codec st tr qy) = frontier st + 1 :=
      Nat.le_antisymm h2 e
    refine hN.2.2 (hA st tr qy w hP (fun h => ?_) ?_)
    · have := frontier_greatest st hF _ h
      rw [hfw] at this
      exact absurd this (Nat.not_succ_le_self w)
    · have := frontier_spec _ hF'
      rw [e2, hfw] at this
      exact this

open LiveRotate in
theorem advance_closed (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (hA : ArrivalAdv pcall0 params crypto codec)
    (w : View) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hN : StepNFAdv pcall0 params crypto codec w st tr qy) :
    GoalAdv pcall0 crypto codec st tr qy := by
  have hap := hN.2.1
  have hP : RefAssemble.StepPremise pcall0 params crypto codec st tr qy := hN.1
  have hinv : ChainEdgeInvar pcall0 codec st := hN.1.1
  have hs : st.stable = true := hap.2.2.2.1
  obtain ⟨hF, hfw⟩ := frontier_eq pcall0 crypto codec st tr qy hap
  by_cases hy : SyncOk st
  swap
  · exact unsyncAdv_ok pcall0 crypto codec st tr qy hinv.2.2.2.1 hs hy
  have hgap0 : AbstractChain.NoGapFrom (istate codec st).nodes (frontier st) := by
    rw [hfw]; exact hap.2.2.1
  have hng : AbstractChain.NoGapFrom (st.nodes.map fun o => o.map interpretNode)
      (frontier st) := by
    rwa [istate_nodes] at hgap0
  have hl : ∃ id, Lacks st (frontier st) id := by
    obtain ⟨id, n, hn, -⟩ := frontier_spec st hF
    exact ⟨id, LiveInvar.lacks_frontier st hF hng id n hn⟩
  have hfd := fun hc => fair_deliversAdv pcall0 params crypto codec st tr qy hN.1 hgap0
    hap.2.2.2.2 hs hF hc
  have hst := frontier_stays pcall0 params crypto codec hA w st tr qy hN hF hfw
  have hm : measureAdv codec st = ((3, lack st (frontier st)),
      .extraF (frontier st, .terminateF (lagger st (frontier st)))) := by
    simp [measureAdv, hs, hy, hF]
  have hs' := stable_nextState pcall0 crypto codec st tr qy hs
  have hy' := syncOk_kept pcall0 crypto codec st tr qy hP.1.2.2.2.1 hs hy
  have hn := LiveStepInvar.nodes_length pcall0 crypto codec st tr qy
  have hlm : ∀ id, Lacks (nextState pcall0 crypto codec st tr qy) (frontier st) id →
      Lacks st (frontier st) id := fun id hl => by
    obtain ⟨n', hn', -⟩ := hl
    obtain ⟨n, hn⟩ := LiveStepInvar.honest_pre pcall0 crypto codec st tr qy id n' hn'
    exact LiveInvar.lacks_frontier st hF hng id n hn
  unfold GoalAdv
  rw [hm]
  dsimp only
  generalize LiveRotate.ChildFair pcall0 crypto codec st tr qy
    (.extraF (frontier st, .terminateF (lagger st (frontier st)))) = cfair at hfd ⊢
  generalize nextState pcall0 crypto codec st tr qy = st' at hfd hst hs' hy' hn hlm ⊢
  by_cases hF' : FrontierBounded st'
  · have e := hst hF'
    have hm' : measureAdv codec st' = ((3, lack st' (frontier st)),
        .extraF (frontier st, .terminateF (lagger st' (frontier st)))) := by
      rw [← e]; simp [measureAdv, hs', hy', hF']
    rw [hm']
    have hle := lack_le_of st st' (frontier st) hn hlm
    by_cases hc : cfair
    · have hd := lack_lt_of st st' _ hn hlm _ (lagger_spec st _ hl) (hfd hc)
      left; exact Or.inr ⟨rfl, hd⟩
    · by_cases hlt : lack st' (frontier st) < lack st (frontier st)
      · left; exact Or.inr ⟨rfl, hlt⟩
      · have heq : lack st' (frontier st) = lack st (frontier st) := by omega
        right
        refine ⟨hc, by rw [heq], ?_⟩
        rw [lagger_congr st st' (frontier st)
          (lacks_iff_of_eq st st' (frontier st) hn hlm heq)]
  · left
    have h0 : measureAdv codec st' = ((0, 0), .stabilizeF) := by
      simp [measureAdv, hs', hy', hF']
    rw [h0]
    exact Or.inl (by simp)

theorem arrivalAdv_holds (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : ArrivalAdv pcall0 params crypto codec := by
  intro st tr qy w hP hnot hnext
  have hok : LiveRegion.StepOk pcall0 crypto codec st tr qy := hP
  obtain ⟨id, n', hn', hep⟩ := hnext
  cases hb : tr.base with
  | global g =>
    rw [Bridge.nextState_nodes_global pcall0 crypto codec st qy hb] at hn'
    exact absurd ⟨id, n', hn', hep⟩ hnot
  | local_ d ctx l =>
    rw [Bridge.nextState_nodes_local pcall0 crypto codec st qy hb] at hn'
    obtain ⟨n, hn, rfl⟩ := joinNodes_honest_pre pcall0 crypto codec st _ id n' hn'
    have hpre : ((interpretNode n).views (w + 1)).entry = none := by
      cases h : ((interpretNode n).views (w + 1)).entry with
      | none => rfl
      | some q => exact absurd ⟨id, n, hn, by
          show (viewNode n (w + 1)).eproof.isSome = true
          have h' : (viewNode n (w + 1)).eproof = some q := h
          rw [h']; rfl⟩ hnot
    have hpost : ((AbstractChain.nextNode (interpretPrivateCall pcall0 codec) crypto
        (istate codec st) (aTr pcall0 crypto codec st tr qy) id (interpretNode n)).views
        (w + 1)).entry.isSome = true := by
      rw [← LiveOpenG.post_interp pcall0 crypto codec st tr qy hok hb id n hn]; exact hep
    have hab : (aTr pcall0 crypto codec st tr qy).base = .local_ d ctx l := hb
    unfold AbstractChain.nextNode at hpost
    rw [hab] at hpost
    dsimp only at hpost
    by_cases hc : id = d ∧ id < (istate codec st).nodes.length
    swap
    · rw [if_neg hc, hpre] at hpost; exact absurd hpost (by simp)
    rw [if_pos hc] at hpost
    obtain ⟨rfl, -⟩ := hc
    unfold AConclusionAdv
    rw [hab]
    exact ⟨interpretNode n, LiveLink.honest_istate_of codec st hn, w + 1,
      Nat.lt_succ_self w, hpre, hpost⟩

theorem advance_closed' (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (w : View) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hN : StepNFAdv pcall0 params crypto codec w st tr qy) :
    GoalAdv pcall0 crypto codec st tr qy :=
  advance_closed pcall0 params crypto codec (arrivalAdv_holds pcall0 params crypto codec)
    w st tr qy hN

theorem newTaskCond_holds (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : LiveTask.NewTaskCond pcall0 params crypto codec := by
  intro atask st tr qy hne
  cases atask with
  | decideF w => exact absurd rfl (hne w)
  | decideP w p =>
    intro hpre
    by_cases hf : AbstractChain.Fair (interpretPrivateCall pcall0 codec) crypto (.decideP w p)
        (istate codec st) (aTr pcall0 crypto codec st tr qy)
    · exact Or.inl hf
    · have hN : LiveRotateP.StepNFP pcall0 params crypto codec p w st tr qy :=
        ⟨hpre, Classical.byContradiction fun h => hf (fun hp => absurd hp h),
          fun hc => hf (fun _ => hc)⟩
      exact Or.inr (LiveArriveP.liveP_closed pcall0 params crypto codec p w (.decideP w p)
        st tr qy hN)
  | advanceF w =>
    intro hpre
    by_cases hf : AbstractChain.Fair (interpretPrivateCall pcall0 codec) crypto (.advanceF w)
        (istate codec st) (aTr pcall0 crypto codec st tr qy)
    · exact Or.inl hf
    · have hN : StepNFAdv pcall0 params crypto codec w st tr qy :=
        ⟨hpre, Classical.byContradiction fun h => hf (fun hp => absurd hp h),
          fun hc => hf (fun _ => hc)⟩
      exact Or.inr (advance_closed' pcall0 params crypto codec w st tr qy hN)

end LiveAdvance

namespace LiveClosed

variable {M P Nonce : Type}

theorem liveOpenFinal_holds (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) :
    LiveOpenFinal pcall0 params crypto codec :=
  ⟨LiveAdvance.newTaskCond_holds pcall0 params crypto codec,
    PcommitCovers.precommitVotersKept_of pcall0 params crypto codec
      (StaticLawsThms.invarKept_of_view pcall0 params crypto codec)⟩

theorem proof_ok_final [DecidableEq M] :
    ProofBuilder.EdgeOk (proof (M := M) (P := P) (Nonce := Nonce)) :=
  proof_ok_closed fun pcall0 crypto _ codec params _ =>
    liveOpenFinal_holds pcall0 params crypto codec

theorem proof_from_final [DecidableEq M] :
    ProofBuilderImplementation.EdgeFrom ChainFrom ViewsJoinFrom
      (proof (M := M) (P := P) (Nonce := Nonce)) :=
  proof_from_closed fun pcall0 crypto _ codec params _ =>
    liveOpenFinal_holds pcall0 params crypto codec

end LiveClosed

end ChainRestriction
