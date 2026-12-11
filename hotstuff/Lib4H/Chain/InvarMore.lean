import Lib4H.Chain.RefStep
import Lib4H.Chain.JoinKey
import Lib4H.Chain.ProofStep
import Lib4H.Chain.RefQuery
import Framework.Link.ParamsProof
import Framework.HonestNodeProof

open Runtime (NodeID)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

theorem nodesOverNat_present (nodes : List (Option Node)) (w : View)
    (d : NodeID) (x : AbstractHotStuffView.Node)
    (h : HonestNode (ProofBuilder.nodesOverNat nodes w) d x) :
    ∃ hd : d < nodes.length, (nodes[d]'hd).isSome = true := by
  have hl : d < (ProofBuilder.nodesOverNat nodes w).length :=
    (List.getElem?_eq_some_iff.mp h).1
  have hd : d < nodes.length := by simpa [ProofBuilder.nodesOverNat] using hl
  refine ⟨hd, ?_⟩
  have h' : (ProofBuilder.nodesOverNat nodes w)[d]? = some (some x) := h
  simp only [ProofBuilder.nodesOverNat, Dafny.Seq.gen, List.getElem?_ofFn] at h'
  cases hn : nodes[d] with
  | none => simp [hd, hn] at h'
  | some m => rfl

theorem liveRecord {P : Type} {st : State P} (hlive : LiveViews st)
    {id : NodeID} {n : Node} (hn : HonestNode st.nodes id n) (w : View) :
    ∃ x, n w = some x ∧ viewNode n w = x := by
  have hid : id < st.nodes.length := (List.getElem?_eq_some_iff.mp hn).1
  have hget : st.nodes[id] = some n := by
    have hn' : st.nodes[id]? = some (some n) := hn
    rw [List.getElem?_eq_getElem hid] at hn'; simpa using hn'
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ((hlive w).2 id hid n hget)
  exact ⟨x, hx, by simp [viewNode, hx]⟩

theorem wrap_local_eq {M C NN AS AN : Type} (crypto : Cryptosystem NN)
    (codec : Codec.Bytes M) (ctx0 : C)
    (st : ProofBuilder.AbstractState (Nat → Option AS) (Nat → Option AN))
    (d : NodeID) (c : C) (l : EnumeratedNetwork.LocalTransition NN) :
    ProofBuilder.wrapTransition crypto codec ctx0 st (.local_ d c l) =
      .local_ d (if h : d < st.nodes.length then
        (if (st.nodes[d]'h).isSome then c else ctx0) else ctx0) l := by
  unfold ProofBuilder.wrapTransition
  by_cases h : d < st.nodes.length
  · by_cases hs : (st.nodes[d]'h).isSome = true
    · simp only [h, hs, dite_true, ite_true]; cases l <;> rfl
    · simp only [h, hs, dite_true]; cases l <;> rfl
  · simp only [h, dite_false]; cases l <;> rfl

section Step

variable {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)

def ClocksAgree {P : Type} (st : State P) : Prop :=
  ∀ id n, HonestNode st.nodes id n → ∀ w, (viewNode n w).time = (viewNode n 0).time

noncomputable def stepClock {C NN : Type} (b : EnumeratedNetwork.Transition C NN) (now : Runtime.Time)
    (id : NodeID) (t : Runtime.Time) : Runtime.Time :=
  match b with
  | .local_ d _ (.timeout lt) =>
    if id = d then (if lt ≤ now then max lt t else t) else t
  | _ => t

theorem joinNode_time (id : NodeID) (n : Node) (w : View)
    (x : AbstractHotStuffView.Node) (hlive : (st.extra w).isSome = true)
    (hx : n w = some x) (hid : id < st.nodes.length) :
    (viewNode (joinNode pcall0 crypto codec st tr id n) w).time =
      stepClock tr.base st.time id x.time := by
  have hm : Dafny.IMap.Mem st.extra w ∧ Dafny.IMap.Mem n w :=
    ⟨hlive, by simp [Dafny.IMap.Mem, hx]⟩
  have hgx : Dafny.IMap.get n w hm.2 = x := by simp [Dafny.IMap.get, hx]
  simp only [viewNode, joinNode, ProofBuilder.treeOverNatVertexNode, hm,
    and_self, dite_true, Option.getD_some]
  unfold ProofBuilder.treeOverNatVertexNodeKey
  simp only [hgx]
  have hlen : (ProofBuilder.nodesOverNat st.nodes w).length = st.nodes.length := by
    simp [ProofBuilder.nodesOverNat]
  split
  · rename_i hnoop
    cases hb : tr.base with
    | global g => rfl
    | local_ d c l =>
      cases l with
      | timeout lt =>
        exfalso
        rw [hb] at hnoop
        simp only [JoinNetwork.transitionAt, ProofBuilder.wrapTransition] at hnoop
        split at hnoop <;> (try split at hnoop) <;>
          simp [JoinNetwork.baseTransitionAt] at hnoop
      | _ => rfl
  · simp only [AbstractHotStuffView.spec, ProofBuilder.Vertex.build]
    rw [RefStep.viewNextNode_time]
    simp only [JoinNetwork.transitionAt]
    cases hb : tr.base with
    | global g =>
      simp [ProofBuilder.wrapTransition, JoinNetwork.baseTransitionAt, stepClock]
    | local_ d c l =>
      rw [wrap_local_eq]
      generalize (if h : d < st.nodes.length then _ else _) = c'
      rcases ProofStep.baseTransitionAt_local_cases codec d c' l w with
        h1 | ⟨t, ht, h1⟩ | ⟨_, _, _, _, _, hl, -, -, h1⟩ | h1
      · rw [h1]
        cases l with
        | timeout t => simp [JoinNetwork.baseTransitionAt] at h1
        | _ => rfl
      · subst ht; rw [h1]; simp [stepClock, hlen, hid]
      · subst hl; rw [h1]; rfl
      · rw [h1]
        cases l with
        | timeout t => simp [JoinNetwork.baseTransitionAt] at h1
        | _ => rfl

theorem clocksAgree_joinStep (hlive : LiveViews st) (h : ClocksAgree st) :
    ClocksAgree ({ st with extra := joinExtra pcall0 crypto codec st tr,
                           nodes := joinNodes pcall0 crypto codec st tr } :
      State P) := by
  intro id n' hn' w
  obtain ⟨n, hn, rfl⟩ :=
    joinNodes_honest_pre pcall0 crypto codec st tr id n' hn'
  have hid : id < st.nodes.length := (List.getElem?_eq_some_iff.mp hn).1
  obtain ⟨xw, hxw, hvw⟩ := liveRecord hlive hn w
  obtain ⟨x0, hx0, hv0⟩ := liveRecord hlive hn 0
  rw [joinNode_time pcall0 crypto codec st tr id n w xw (hlive w).1 hxw hid,
    joinNode_time pcall0 crypto codec st tr id n 0 x0 (hlive 0).1 hx0 hid]
  have := h id n hn w
  rw [hvw, hv0] at this
  rw [this]

theorem joinExtra_params (w : View) (e e' : AbstractHotStuffView.ExtraState P)
    (he : st.extra w = some e)
    (he' : joinExtra pcall0 crypto codec st tr w = some e') :
    e'.params = e.params := by
  have hm : Dafny.IMap.Mem st.extra w := by simp [Dafny.IMap.Mem, he]
  simp only [joinExtra, ProofBuilder.treeOverNatVertexExtra, hm, dite_true,
    Option.some.injEq] at he'
  subst he'
  have hge : Dafny.IMap.get st.extra w hm = e := by simp [Dafny.IMap.get, he]
  unfold ProofBuilder.treeOverNatVertexExtraKey
  simp only [hge]
  split
  · rfl
  · simp only [AbstractHotStuffView.spec, ProofBuilder.Vertex.build]
    unfold AbstractHotStuffView.nextBase
    split
    · rfl
    · unfold ifHonest
      split
      · unfold AbstractHotStuffView.nextExtra
        split <;> rfl
      · rfl

theorem viewParams_joinStep (h : ViewParams st) (nodes' : List (Option Node)) :
    ViewParams ({ st with extra := joinExtra pcall0 crypto codec st tr,
                          nodes := nodes' } : State P) := by
  intro w e' he'
  have hm : Dafny.IMap.Mem st.extra w := by
    have he'' : joinExtra pcall0 crypto codec st tr w = some e' := he'
    simp only [joinExtra, ProofBuilder.treeOverNatVertexExtra] at he''
    split at he''
    · assumption
    · cases he''
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hm
  rw [joinExtra_params pcall0 crypto codec st tr w e e' he he']
  exact h w e he

open AbstractHotStuffView in
theorem nextBase_pcerts (pc : PrivateCall P) (crypto : Cryptosystem Nonce)
    (codecw : Codec.Bytes M) (stk : AbstractHotStuffView.State P)
    (trk : AbstractHotStuffView.Transition P Nonce) :
    ∀ p ∈ (nextBase pc crypto codecw stk trk).pcerts, p ∈ stk.extra.pcerts ∨
      ∃ (dest : NodeID) (ctx : HotStuffViewAPI.Context)
        (l : EnumeratedNetwork.LocalTransition Nonce) (x : AbstractHotStuffView.Node),
        trk.base = .local_ dest ctx l ∧ HonestNode stk.nodes dest x ∧
        checkCertificate (anyCertx pc) ctx.checkEarlierCertificate
          stk.extra.params.view stk.extra.priv p.1 = some p.2 := by
  intro p hp
  unfold nextBase at hp
  cases hb : trk.base with
  | global g => simp only [hb] at hp; left; exact hp
  | local_ dest ctx l =>
    simp only [hb] at hp
    unfold ifHonest at hp
    cases hn : stk.nodes[dest]? with
    | none => simp only [hn] at hp; left; exact hp
    | some o =>
      cases o with
      | none => simp only [hn] at hp; left; exact hp
      | some x =>
        simp only [hn] at hp
        unfold nextExtra nextPrepareCertificates at hp
        simp only [hb] at hp
        cases l with
        | message cr src msg ps =>
          simp only at hp
          split at hp
          · split at hp
            · rename_i hif
              rcases Finset.mem_union.mp hp with hp | hp
              · left; exact hp
              · right
                refine ⟨dest, ctx, _, x, rfl, hn, ?_⟩
                rw [Finset.mem_singleton] at hp
                subst hp
                exact (Option.some_get! _ hif.2).symm ▸ rfl
            · left; exact hp
          · left; exact hp
        | _ => left; exact hp

theorem joinExtra_pcerts (w : View) (e e' : AbstractHotStuffView.ExtraState P)
    (he : st.extra w = some e)
    (he' : joinExtra pcall0 crypto codec st tr w = some e') :
    ∀ p ∈ e'.pcerts, p ∈ e.pcerts ∨
      ∃ (d : NodeID) (jctx : JoinProgram.MapContext View HotStuffViewAPI.Context)
        (l : EnumeratedNetwork.LocalTransition Nonce),
        tr.base = .local_ d jctx l ∧
        AbstractHotStuffView.checkCertificate
          (AbstractHotStuffView.anyCertx (pcallAt pcall0 codec w))
          (jctx.kctx w).checkEarlierCertificate e.params.view e.priv p.1 =
          some p.2 := by
  have hm : Dafny.IMap.Mem st.extra w := by simp [Dafny.IMap.Mem, he]
  simp only [joinExtra, ProofBuilder.treeOverNatVertexExtra, hm, dite_true,
    Option.some.injEq] at he'
  subst he'
  have hge : Dafny.IMap.get st.extra w hm = e := by simp [Dafny.IMap.get, he]
  intro p hp
  unfold ProofBuilder.treeOverNatVertexExtraKey at hp
  simp only [hge] at hp
  split at hp
  · left; exact hp
  · rcases nextBase_pcerts (pcallAt pcall0 codec w) crypto
        (JoinProgram.codecAt codec w) _ _ p hp with
      hp | ⟨dest, ctx, l, x, hb, hx, hcc⟩
    · left; exact hp
    · right
      obtain ⟨hd, hs⟩ := nodesOverNat_present st.nodes w dest x hx
      simp only [JoinNetwork.transitionAt] at hb
      obtain ⟨c0, l0, hw⟩ := ProofStep.baseTransitionAt_dest codec _ w dest ctx
        l hb
      obtain ⟨c1, l1, htb⟩ := ProofStep.wrap_dest crypto codec _ st tr.base
        dest c0 l0 hw
      rw [htb, ProofStep.wrap_local crypto codec _ st dest c1 l1 hd hs] at hb
      have hctx := ProofStep.baseTransitionAt_ctx codec dest c1 l1 w dest ctx l hb
      subst hctx
      exact ⟨dest, c1, l1, htb, hcc⟩

theorem pcertsConsistent_joinStep
    (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query)
    (nodes' : List (Option Node))
    (h : PcertsConsistent pcall0 codec st) (hpv : ViewParams st)
    (hchain : ∀ dest (jctx : JoinProgram.MapContext View HotStuffViewAPI.Context) l,
      tr.base = .local_ dest jctx l → ∃ ctx : ChainAPI.Context, ∀ w,
      jctx.kctx w = { ChainImplementation.viewReads ctx.toReads qy w with
        interrupt := ChainImplementation.viewInterrupt ctx w })
    (hq : CheckAnyAgrees pcall0 codec qy st)
    (hstab : ∀ c v, routedAt pcall0 codec (interpretPrivate st) c = some v →
      routedAt pcall0 codec (interpretPrivate
        ({ st with extra := joinExtra pcall0 crypto codec st tr,
                   nodes := nodes' } : State P)) c = some v) :
    PcertsConsistent pcall0 codec
      ({ st with extra := joinExtra pcall0 crypto codec st tr,
                 nodes := nodes' } : State P) := by
  intro w e' he' q hqm
  have he'' : joinExtra pcall0 crypto codec st tr w = some e' := he'
  have hm : Dafny.IMap.Mem st.extra w := by
    simp only [joinExtra, ProofBuilder.treeOverNatVertexExtra] at he''
    split at he''
    · assumption
    · cases he''
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hm
  apply hstab
  rcases joinExtra_pcerts pcall0 crypto codec st tr w e e' he he'' q hqm with
    hq' | ⟨d, jctx, l, hb, hcc⟩
  · exact h w e he q hq'
  · rw [hpv w e he] at hcc
    simp only [AbstractHotStuffView.checkCertificate] at hcc
    split_ifs at hcc with hv
    · simp only [routedAt, privateCheckAny, checkAt, interpretPrivate, hv, he]
      exact hcc
    · obtain ⟨ctx, hk⟩ := hchain d jctx l hb
      rw [hk w] at hcc
      simp only [ChainImplementation.viewReads, ChainImplementation.checkEarlier,
        hv, ↓reduceIte] at hcc
      exact hq _ _ hcc

theorem pcertsConsistent_joinStep'
    (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query)
    (h : PcertsConsistent pcall0 codec st) (hpv : ViewParams st)
    (hlive : LiveViews st) (hvc : ViewChecksVoted pcall0 codec st)
    (hnc : NodeCertsChecked pcall0 codec st)
    (hvc' : ViewChecksVoted pcall0 codec
      ({ st with extra := joinExtra pcall0 crypto codec st tr,
                 nodes := joinNodes pcall0 crypto codec st tr } : State P))
    (hchain : ∀ dest (jctx : JoinProgram.MapContext View HotStuffViewAPI.Context) l,
      tr.base = .local_ dest jctx l → ∃ ctx : ChainAPI.Context, ∀ w,
      jctx.kctx w = { ChainImplementation.viewReads ctx.toReads qy w with
        interrupt := ChainImplementation.viewInterrupt ctx w })
    (hq : CheckAnyAgrees pcall0 codec qy st) :
    PcertsConsistent pcall0 codec
      ({ st with extra := joinExtra pcall0 crypto codec st tr,
                 nodes := joinNodes pcall0 crypto codec st tr } : State P) := by
  have hnc' := joinNodes_certsChecked pcall0 crypto codec st tr hlive hnc
  exact pcertsConsistent_joinStep pcall0 crypto codec st tr qy _ h hpv hchain hq
    (fun c v hc => checkAny_stable pcall0 crypto codec st _ tr rfl (Or.inr rfl)
      hvc hnc hvc' hnc' c v hc)

end Step

section Init

variable {MPP M P Nonce : Type} (pcall0 : PrePrivateCall M P)

theorem clocksAgree_init (pgen : Nat → MPP → HotStuffViewAPI.Parameters)
    (params : List (Option MPP)) (st : State P)
    (h : ProofBuilder.TreeOverNatInit pgen
      (AbstractHotStuffView.spec (Private := P) (Message := M)
        (Nonce := Nonce)) pcall0 params st) :
    ClocksAgree st := by
  have hrec := initRecords_of_init (Nonce := Nonce) pgen pcall0 params st h
  intro id n hn w
  rw [hrec id n w hn, hrec id n 0 hn]

theorem pcertsConsistent_init (codec : Codec.Bytes (View × M))
    (pgen : Nat → MPP → HotStuffViewAPI.Parameters)
    (params : List (Option MPP)) (st : State P)
    (h : ProofBuilder.TreeOverNatInit pgen
      (AbstractHotStuffView.spec (Private := P) (Message := M)
        (Nonce := Nonce)) pcall0 params st) :
    PcertsConsistent pcall0 codec st := by
  intro w e he q hq
  obtain ⟨hm, _, _, hinit⟩ := h w
  have hge : Dafny.IMap.get st.extra w hm = e := by
    have := Dafny.IMap.get_eq st.extra w hm
    rw [he] at this
    exact (Option.some.inj this).symm
  have hempty : e.pcerts = ∅ := by rw [← hge]; exact hinit.2.2.2.1
  rw [hempty] at hq
  simp at hq

theorem viewParams_init (cparams : List (Option ChainAPI.Parameters))
    (st : State P)
    (hhon : EnumeratedNetwork.honestNodes st.nodes =
      EnumeratedNetwork.honestNodes cparams)
    (h : ProofBuilder.TreeOverNatInit ChainImplementation.pp
      (AbstractHotStuffView.spec (Private := P) (Message := M)
        (Nonce := Nonce)) pcall0 cparams st) :
    ViewParams st := by
  intro w e he
  obtain ⟨hm, _, hpub, hinit⟩ := h w
  have hge : Dafny.IMap.get st.extra w hm = e := by
    have := Dafny.IMap.get_eq st.extra w hm
    rw [he] at this
    exact (Option.some.inj this).symm
  obtain ⟨i, hi, hv⟩ := exists_true_of_count_pos _ hinit.2.1
  have hi' : i < st.nodes.length := by
    simpa [EnumeratedNetwork.honestNodes, ProofBuilder.nodesOverNat] using hi
  have hsome : (st.nodes[i]'hi').isSome = true := by
    simp only [EnumeratedNetwork.honestNodes, ProofBuilder.nodesOverNat,
      Dafny.Seq.gen, List.getElem_map, List.getElem_ofFn] at hv
    revert hv
    cases st.nodes[i] <;> simp
  obtain ⟨p, hp⟩ : ∃ p, cparams[i]? = some (some p) := by
    have h2 : (EnumeratedNetwork.honestNodes cparams)[i]? = some true := by
      rw [← hhon]; simp [EnumeratedNetwork.honestNodes, hi', hsome]
    simp only [EnumeratedNetwork.honestNodes, List.getElem?_map] at h2
    cases hci : cparams[i]? with
    | none => rw [hci] at h2; cases h2
    | some o =>
      cases o with
      | none => rw [hci] at h2; simp at h2
      | some p => exact ⟨p, rfl⟩
  have hq : HonestNode (JoinNetwork.computeParams cparams ChainImplementation.pp w)
      i (ChainImplementation.pp w p) := by
    rw [ProofBuilder.Params.computeParams_map]
    exact honestNode_map.2 ⟨p, hp, rfl⟩
  have h0 := hpub i _ hq
  rw [hge] at h0
  have h1 := congrArg HotStuffViewAPI.PublicParameters.view h0
  simpa [ChainImplementation.pp] using h1.symm

end Init

end ChainRestriction
