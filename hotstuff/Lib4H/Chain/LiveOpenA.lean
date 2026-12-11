import Lib4H.Chain.LiveTask

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace LiveOpenA

variable {M P Nonce : Type}

theorem tickpAt_holds : LiveRegion.TickpAt M P Nonce := by
  intro st w e ht he
  have h0 : Dafny.IMap.Mem st.extra w := by simp [Dafny.IMap.Mem, he]
  have := ht w h0
  have hg : Dafny.IMap.get st.extra w h0 = e := by
    simp [Dafny.IMap.get, he]
  rw [hg] at this
  exact this

theorem joinNodes_honest_post (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P) tr (id : NodeID) (n : Node)
    (h : HonestNode st.nodes id n) :
    ∃ n', HonestNode (joinNodes pcall0 crypto codec st tr) id n' := by
  have hi : id < st.nodes.length := (List.getElem?_eq_some_iff.mp h).1
  have hl : id < (joinNodes pcall0 crypto codec st tr).length := by
    rw [joinNodes_length]; exact hi
  have hn : st.nodes[id] = some n := by
    have := (List.getElem?_eq_some_iff.mp h).2; exact this
  refine ⟨ProofBuilder.treeOverNatVertexNode
        (AbstractHotStuffView.spec (Private := P) (Message := M)
          (Nonce := Nonce)) crypto codec pcall0 st tr id n, ?_⟩
  show (joinNodes pcall0 crypto codec st tr)[id]? = _
  rw [List.getElem?_eq_getElem hl, joinNodes_getElem pcall0 crypto codec st tr id hi, hn]
  rfl

theorem extra_params_next (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hlive : LiveViews st) (u : View) :
    ((nextState pcall0 crypto codec st tr qy).extra u).map (·.params) =
      (st.extra u).map (·.params) := by
  cases hb : tr.base with
  | global g => rw [KeptExtra.nextState_extra_global pcall0 crypto codec st qy hb]
  | local_ d ctx l =>
    rw [Bridge.nextState_extra_local pcall0 crypto codec st qy hb]
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (hlive u).1
    have hs := joinExtra_live pcall0 crypto codec st (rTr crypto codec tr qy) u (hlive u).1
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hs
    have he'' : joinExtra pcall0 crypto codec st (rTr crypto codec tr qy) u = some e' := he'
    rw [he'', he, Option.map_some, Option.map_some,
      joinExtra_params pcall0 crypto codec st _ u e e' he he'']

theorem good_iff_next (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hlive : LiveViews st) (g : View) :
    Good (nextState pcall0 crypto codec st tr qy) g ↔ Good st g := by
  have hL : ∀ u, leaderAt (nextState pcall0 crypto codec st tr qy) u = leaderAt st u := by
    intro u
    have h1 := extra_params_next pcall0 crypto codec st tr qy hlive u
    have h2 := LiveStepInvar.nodes_length pcall0 crypto codec st tr qy
    unfold leaderAt
    rw [h2]
    cases h3 : (nextState pcall0 crypto codec st tr qy).extra u <;>
      cases h4 : st.extra u <;> simp_all
  have hH : ∀ id, (∃ n, HonestNode (nextState pcall0 crypto codec st tr qy).nodes id n) ↔
      ∃ n, HonestNode st.nodes id n := by
    intro id
    constructor
    · rintro ⟨n', hn'⟩; exact LiveStepInvar.honest_pre pcall0 crypto codec st tr qy id n' hn'
    · rintro ⟨n, hn⟩
      rcases (LivePending.nextState_shape pcall0 crypto codec st tr qy).2 with h | h
      · rw [h]; exact ⟨n, hn⟩
      · rw [h]; exact joinNodes_honest_post pcall0 crypto codec st _ id n hn
  have hU : ∀ u, honestLeader (nextState pcall0 crypto codec st tr qy) u ↔ honestLeader st u := by
    intro u; unfold honestLeader; simp only [hL, hH]
  unfold Good; rw [hU, hU]

noncomputable abbrev ctx0 (M P Nonce : Type) :=
  ({ iter := [], kctx := ProofBuilder.overNatContext0
      (AbstractHotStuffView.spec (Private := P) (Message := M) (Nonce := Nonce)) } :
    JoinProgram.MapContext Nat _)

theorem viewNode_joinNode (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P) ctr (id : NodeID) (n : Node)
    (w : View) (x : AbstractHotStuffView.Node) (e : AbstractHotStuffView.ExtraState P)
    (hx : n w = some x) (he : st.extra w = some e) :
    viewNode (joinNode pcall0 crypto codec st ctr id n) w =
      AbstractHotStuffView.nextNode (pcallAt pcall0 codec w) crypto
          (JoinProgram.codecAt codec w) (stAt st w e)
          (LiveRegion.vtrAt crypto codec (ctx0 M P Nonce) st ctr.base ctr.abs w) id x := by
  have hme : Dafny.IMap.Mem st.extra w := by simp [Dafny.IMap.Mem, he]
  have hmn : Dafny.IMap.Mem n w := by simp [Dafny.IMap.Mem, hx]
  have hge : Dafny.IMap.get st.extra w hme = e := by simp [Dafny.IMap.get, he]
  have hgx : Dafny.IMap.get n w hmn = x := by simp [Dafny.IMap.get, hx]
  have hm : Dafny.IMap.Mem st.extra w ∧ Dafny.IMap.Mem n w := ⟨hme, hmn⟩
  simp only [viewNode, joinNode, ProofBuilder.treeOverNatVertexNode, hm, hge, hgx]
  rw [dite_eq_left_of_eq_true (by simp), Option.getD_some]
  unfold ProofBuilder.treeOverNatVertexNodeKey
  simp only [LiveRegion.vtrAt, JoinNetwork.transitionAt]
  generalize JoinNetwork.baseTransitionAt codec _ w = b
  split
  · rfl
  · rfl

theorem nextNode_ccert_cases (pc : AbstractHotStuffView.PrivateCall P) (crypto : Cryptosystem Nonce)
    (vcodec : Codec.Bytes M) (stv : AbstractHotStuffView.State P)
    (trk : AbstractHotStuffView.Transition P Nonce) (id : NodeID) (x : AbstractHotStuffView.Node) :
    (AbstractHotStuffView.nextNode pc crypto vcodec stv trk id x).ccert = x.ccert ∨
    ((AbstractHotStuffView.nextNode pc crypto vcodec stv trk id x).ccert.isSome = true ∧
      match trk.base with
      | .local_ dest ctx (.message ..) => dest = id ∧
        AbstractHotStuffView.CommitReceiveTransitionOk vcodec pc
          (AbstractHotStuffView.proxy stv x) dest
          (EnumeratedNetwork.transitionEvent crypto trk.base) ctx.unseal_
      | _ => False) := by
  unfold AbstractHotStuffView.nextNode
  rcases hb : trk.base with g | ⟨d, kc, lw⟩
  · left; rfl
  · dsimp only
    by_cases h : id = d ∧ id < stv.nodes.length
    swap
    · left; rw [if_neg h]
    rw [if_pos h]
    rw [RefNodeFix.nextNodeLocal_ccert pc crypto vcodec _ trk hb]
    by_cases hc : AbstractHotStuffView.CommitReceiveTransitionOk vcodec pc
        (AbstractHotStuffView.proxy stv x) d
        (EnumeratedNetwork.transitionEvent crypto trk.base) kc.unseal_
    swap
    · left; rw [if_neg hc]; rfl
    rw [if_pos hc]
    right
    rw [hb] at hc ⊢
    cases lw with
    | message src msg ps => exact ⟨rfl, h.1.symm, hc⟩
    | _ => exact absurd hc (by simp [AbstractHotStuffView.CommitReceiveTransitionOk,
        EnumeratedNetwork.transitionEvent])

open LiveRegion in
def CommitDeliversAt (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (w : View) : Prop :=
  ∀ c0 (e : AbstractHotStuffView.ExtraState P) node,
    st.extra (frontier st) = some e →
    HonestNode (stAt st (frontier st) e).nodes (uncommitted st (frontier st)) node →
    (let vtr := vtrAt crypto codec c0 st (rTr crypto codec tr qy).base tr.abs
        (frontier st)
     match vtr.base with
     | .local_ dest ctx (.message ..) =>
       dest = uncommitted st (frontier st) ∧
       AbstractHotStuffView.CommitReceiveTransitionOk
         (JoinProgram.codecAt codec (frontier st)) (pcallAt pcall0 codec (frontier st))
         (AbstractHotStuffView.proxy (stAt st (frontier st) e) node) dest
         (EnumeratedNetwork.transitionEvent crypto vtr.base) ctx.unseal_
     | _ => False) →
    AConclusion (interpretPrivateCall pcall0 codec) crypto w (istate codec st)
      (aTr pcall0 crypto codec st tr qy)

theorem ccert_step_of (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (w : View) (htier : LiveRegion.RegionTier st)
    (hok : LiveRegion.StepOk pcall0 crypto codec st tr qy)
    (hcd : CommitDeliversAt pcall0 crypto codec st tr qy w)
    (hnc : ¬ LiveRegion.AConclusion (interpretPrivateCall pcall0 codec) crypto w
      (istate codec st) (LiveRegion.aTr pcall0 crypto codec st tr qy))
    (id : NodeID) (n' : Node)
    (hn' : HonestNode (nextState pcall0 crypto codec st tr qy).nodes id n') :
    ∃ n, HonestNode st.nodes id n ∧
      ((viewNode n (frontier st)).ccert.isSome = true →
        (viewNode n' (frontier st)).ccert.isSome = true) ∧
      (id = uncommitted st (frontier st) → (viewNode n (frontier st)).ccert = none →
        (viewNode n' (frontier st)).ccert = none) := by
  have hlive : LiveViews st := hok.1.2.2.2.1
  cases hb : tr.base with
  | global g =>
    rw [Bridge.nextState_nodes_global pcall0 crypto codec st qy hb] at hn'
    exact ⟨n', hn', fun h => h, fun _ h => h⟩
  | local_ d ctx l =>
    rw [Bridge.nextState_nodes_local pcall0 crypto codec st qy hb] at hn'
    obtain ⟨n, hn, rfl⟩ := joinNodes_honest_pre pcall0 crypto codec st _ id n' hn'
    refine ⟨n, hn, ?_⟩
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (hlive (frontier st)).1
    have hid : id < st.nodes.length := (List.getElem?_eq_some_iff.mp hn).1
    have hget : st.nodes[id] = some n := by
      have h0 : st.nodes[id]? = some (some n) := hn
      rw [List.getElem?_eq_getElem hid] at h0; simpa using h0
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ((hlive (frontier st)).2 id hid n hget)
    have hv : viewNode n (frontier st) = x := by simp [viewNode, hx]
    rw [viewNode_joinNode pcall0 crypto codec st _ id n (frontier st) x e hx he, hv]
    rcases nextNode_ccert_cases (pcallAt pcall0 codec (frontier st)) crypto
      (JoinProgram.codecAt codec (frontier st)) (stAt st (frontier st) e)
      (LiveRegion.vtrAt crypto codec (ctx0 M P Nonce) st (rTr crypto codec tr qy).base
        (rTr crypto codec tr qy).abs (frontier st)) id x with h | ⟨hs, hm⟩
    · rw [h]; exact ⟨fun h => h, fun _ h => h⟩
    · refine ⟨fun _ => hs, fun hx0 _ => ?_⟩
      exfalso
      apply hnc
      have hhx : HonestNode (stAt st (frontier st) e).nodes
          (uncommitted st (frontier st)) x := by
        rw [← hx0]; exact honestNode_nodesOverNat st.nodes id n _ x hn hx
      refine hcd (ctx0 M P Nonce) e x he hhx ?_
      rw [Bridge.rTr_abs] at hm
      simp only at hm ⊢
      generalize (LiveRegion.vtrAt crypto codec (ctx0 M P Nonce) st (rTr crypto codec tr qy).base
        tr.abs (frontier st)).base = b at hm ⊢
      rcases b with g | ⟨d', c', l'⟩
      · exact hm.elim
      · cases l' with
        | message src msg ps => exact ⟨hm.1.trans hx0, hm.2⟩
        | _ => exact hm.elim

theorem honest_post (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (id : NodeID) (n : Node) (hn : HonestNode st.nodes id n) :
    ∃ n', HonestNode (nextState pcall0 crypto codec st tr qy).nodes id n' := by
  rcases (LivePending.nextState_shape pcall0 crypto codec st tr qy).2 with h | h
  · rw [h]; exact ⟨n, hn⟩
  · rw [h]; exact joinNodes_honest_post pcall0 crypto codec st _ id n hn

theorem honest_unique {nodes : List (Option Node)} {id : NodeID} {n m : Node}
    (hn : HonestNode nodes id n) (hm : HonestNode nodes id m) : n = m := by
  have h1 : nodes[id]? = some (some n) := hn
  have h2 : nodes[id]? = some (some m) := hm
  rw [h1] at h2; cases h2; rfl

theorem uncommittedKept_of (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (w : View) (htier : LiveRegion.RegionTier st)
    (hok : LiveRegion.StepOk pcall0 crypto codec st tr qy)
    (hlx : LacksCommit st (frontier st) (uncommitted st (frontier st)))
    (hcd : CommitDeliversAt pcall0 crypto codec st tr qy w)
    (hnc : ¬ LiveRegion.AConclusion (interpretPrivateCall pcall0 codec) crypto w
      (istate codec st) (LiveRegion.aTr pcall0 crypto codec st tr qy)) :
    uncommitted (nextState pcall0 crypto codec st tr qy) (frontier st) =
      uncommitted st (frontier st) := by
  have hex : ∃ id, LacksCommit st (frontier st) id := ⟨_, hlx⟩
  have hfind : uncommitted st (frontier st) = Nat.find hex := by
    simp only [uncommitted, hex, dif_pos]
  have hmin0 : ∀ id, id < uncommitted st (frontier st) → ¬ LacksCommit st (frontier st) id := by
    intro id hid; rw [hfind] at hid; exact Nat.find_min hex hid
  have hstep := ccert_step_of pcall0 crypto codec st tr qy w htier hok hcd hnc
  generalize uncommitted st (frontier st) = x at hlx hmin0 hstep ⊢
  obtain ⟨n, hn, hcn⟩ := hlx
  obtain ⟨n', hn'⟩ := honest_post pcall0 crypto codec st tr qy x n hn
  obtain ⟨n0, hn0, -, h2⟩ := hstep x n' hn'
  cases honest_unique hn hn0
  have hL' : LacksCommit (nextState pcall0 crypto codec st tr qy) (frontier st) x :=
    ⟨n', hn', h2 rfl hcn⟩
  have hmin : ∀ id, id < x →
      ¬ LacksCommit (nextState pcall0 crypto codec st tr qy) (frontier st) id := by
    rintro id hid ⟨m', hm', hc'⟩
    obtain ⟨m, hm, h1, -⟩ := hstep id m' hm'
    apply hmin0 id hid
    refine ⟨m, hm, ?_⟩
    cases hc : (viewNode m (frontier st)).ccert with
    | none => rfl
    | some c =>
      have := h1 (by simp [hc])
      rw [hc'] at this; cases this
  unfold uncommitted
  rw [dif_pos ⟨x, hL'⟩]
  exact (Nat.find_eq_iff _).2 ⟨hL', hmin⟩

theorem uncommittedKept_holds (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : LiveRegion.UncommittedKept pcall0 crypto codec := by
  intro st tr qy w hN
  exact uncommittedKept_of pcall0 crypto codec st tr qy w hN.1 hN.2.1
    (LiveRegion.uncommitted_lacks pcall0 crypto codec st tr qy w hN.1 hN.2.2.1)
    (fun c0 e x he hx hm => LiveRegion.childCommitDelivers pcall0 crypto codec st tr qy w c0 e x
      hN.1 hN.2.1 hN.2.2.1 he hx hm) hN.2.2.2

theorem good_iff_holds (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) :
    ∀ (atask : AbstractChain.Task) (st : State P)
      (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
      (qy : Option Query),
      LiveRotate.Pre pcall0 params crypto codec st tr qy →
      ¬ LiveRotate.Fair2 pcall0 params crypto codec atask st tr qy →
      st.stable = true → SyncOk st → FrontierBounded st →
      ¬ RegionAt st (frontier st) → ¬ PendingR st (frontier st) →
      ∀ g, Good (nextState pcall0 crypto codec st tr qy) g ↔ Good st g := by
  intro atask st tr qy hpre _ _ _ _ _ _ g
  have hP : RefAssemble.StepPremise pcall0 params crypto codec st tr qy := hpre
  exact good_iff_next pcall0 crypto codec st tr qy hP.1.2.2.2.1 g

end LiveOpenA

end ChainRestriction
