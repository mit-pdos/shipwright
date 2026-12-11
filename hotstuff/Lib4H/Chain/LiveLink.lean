import Lib4H.Chain.LiveDefs
import Lib4H.Chain.RefParams
import Lib4H.Chain.RefQuery
import Lib4H.Chain.ProofStep
import Lib4H.Chain.ContextLink
import Framework.Pbftaux.AbstractProtocolImplementation

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace LiveLink

variable {M P Nonce : Type}

theorem honest_istate (codec : Codec.Bytes (View × M)) (st : State P)
    {id : NodeID} {node : AbstractChain.Node}
    (h : HonestNode (istate codec st).nodes id node) :
    ∃ n, HonestNode st.nodes id n ∧ node = interpretNode n := by
  unfold HonestNode at h
  simp only [istate, ProofBuilder.semiInterpretStateExtra] at h
  rw [AbstractProtocolImplementation.semiInterpretNodes_getElem?] at h
  cases hn : st.nodes[id]? with
  | none => simp [hn] at h
  | some o =>
    cases o with
    | none => simp [hn] at h
    | some n =>
      simp [hn] at h
      exact ⟨n, hn, h.symm⟩

theorem honest_istate_of (codec : Codec.Bytes (View × M)) (st : State P)
    {id : NodeID} {n : Node} (h : HonestNode st.nodes id n) :
    HonestNode (istate codec st).nodes id (interpretNode n) := by
  unfold HonestNode at h ⊢
  simp only [istate, ProofBuilder.semiInterpretStateExtra]
  rw [AbstractProtocolImplementation.semiInterpretNodes_getElem?, h]; rfl

theorem someEnteredAt_of_istate (codec : Codec.Bytes (View × M)) (st : State P)
    {u : View} (h : AbstractChain.SomeEntered (istate codec st).nodes u) :
    SomeEnteredAt st u := by
  obtain ⟨id, node, hh, he⟩ := h
  obtain ⟨n, hn, rfl⟩ := honest_istate codec st hh
  exact ⟨id, n, hn, he⟩

theorem curView_le_frontier (codec : Codec.Bytes (View × M)) (st : State P)
    (hfb : FrontierBounded st) {r : ChainAPI.Reads}
    (h : AbstractChain.CurReached (istate codec st) r) :
    r.curView () ≤ frontier st := by
  obtain ⟨u, hle, hu⟩ := h
  exact Nat.le_trans hle (frontier_greatest st hfb u (someEnteredAt_of_istate codec st hu))

theorem context_kctx (codec : Codec.Bytes (View × M)) (evt : Event) (q : Query)
    (ctx : ChainAPI.Context) (w : View) :
    (ChainImplementation.context codec evt q ctx).kctx w =
      { ChainImplementation.viewReads ctx.toReads q w with
        interrupt := ChainImplementation.viewInterrupt ctx w } := by
  cases evt with
  | message emsg _ =>
    simp only [ChainImplementation.context]
    split <;> rfl
  | _ => rfl

theorem left_false_at_frontier (codec : Codec.Bytes (View × M)) (evt : Event)
    (q : Query) (ctx : ChainAPI.Context) {W : View} (hle : ctx.curView () ≤ W) :
    ¬ ((ChainImplementation.context codec evt q ctx).kctx W).left () = true := by
  rw [context_kctx]
  simp only [ChainImplementation.viewReads, decide_eq_true_eq]
  exact Nat.not_lt.mpr hle

theorem failures_le_view (codec : Codec.Bytes (View × M)) (evt : Event)
    (q : Query) (ctx : ChainAPI.Context) {W : View}
    {e : AbstractHotStuffView.ExtraState P} (hview : e.params.view = W)
    (hf : ctx.failures () ≤ ctx.curView ()) (hle : ctx.curView () ≤ W) :
    ((ChainImplementation.context codec evt q ctx).kctx W).failures () ≤
      e.params.view := by
  rw [context_kctx, hview]
  exact Nat.le_trans hf hle

theorem mayVoteSend_at (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) (evt : Event) (q : Query)
    (ctx : ChainAPI.Context) (w : View) {e : AbstractHotStuffView.ExtraState P}
    (he : st.extra w = some e) (hsend : InvarCtx.SendOk pcall0 codec st) (n : Node)
    (hmv : AbstractChain.MayVoteSend (istate codec st) (interpretNode n)
      ctx.toReads) (hcw : ctx.curView () ≤ w)
    (hmax : ∀ u', w < u' → ¬ AbstractChain.SomeEntered (istate codec st).nodes u') :
    AbstractHotStuffView.MayVoteSend e (viewNode n w)
      ((ChainImplementation.context codec evt q ctx).kctx w) := by
  intro ⟨hs, hpf, hpv, hlk, hcc⟩
  cases hse : e.send with
  | none => simp [hse] at hs
  | some vp =>
    obtain ⟨v, opf⟩ := vp
    cases opf with
    | none => simp [hse] at hpf
    | some pf =>
      obtain ⟨p, rq, hdec, -, -⟩ := hsend w e v pf he hse
      have hex : (istate codec st).extra.send w = some (v, some pf) := by
        simp [istate, ProofBuilder.semiInterpretStateExtra, interpretExtra, he, hse]
      have h := hmv w v pf p hcw hmax hex hdec
        (by simpa [interpretNode, interpretViewNode] using hpv)
        (by simpa [interpretNode, interpretViewNode] using hlk)
        (by simpa [interpretNode, interpretViewNode] using hcc)
      rw [context_kctx]
      simp only [Option.get!_some, ChainImplementation.viewReads, hdec]
      exact h

theorem viewLiveContext_at_frontier (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (hinv : ChainEdgeInvar pcall0 codec st) (hfb : FrontierBounded st)
    {pcall : AbstractChain.PrivateCall (Private P)} {id : NodeID}
    {evt : Event} (q : Query) (ctx : ChainAPI.Context) (n : Node)
    {e : AbstractHotStuffView.ExtraState P} (he : st.extra (frontier st) = some e)
    (hctx : AbstractChain.LiveContextCore pcall (istate codec st)
      (interpretNode n) id evt ctx) :
    AbstractHotStuffView.LiveContextAt e (viewNode n (frontier st))
      ((ChainImplementation.context codec evt q ctx).kctx (frontier st)) := by
  obtain ⟨hf, hcur, -, hmv, -⟩ := hctx
  have hle := curView_le_frontier codec st hfb hcur
  refine Or.inr ⟨left_false_at_frontier codec evt q ctx hle,
    failures_le_view codec evt q ctx (hinv.2.2.2.2.params _ e he) hf hle, ?_⟩
  exact mayVoteSend_at pcall0 codec st evt q ctx _ he hinv.2.2.2.2.sendOk n hmv hle
    (fun u' hlt hse => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt
      (frontier_greatest st hfb u' (someEnteredAt_of_istate codec st hse))))

theorem honest_view {st : State P} (hlive : LiveViews st) {w : View} {d : NodeID}
    {x : AbstractHotStuffView.Node}
    (h : HonestNode (ProofBuilder.nodesOverNat st.nodes w) d x) :
    ∃ n, HonestNode st.nodes d n ∧ x = viewNode n w := by
  rw [nodesOverNat_eq hlive] at h
  unfold HonestNode viewNodes at h
  rw [List.getElem?_map] at h
  cases hn : st.nodes[d]? with
  | none => simp [hn] at h
  | some o =>
    cases o with
    | none => simp [hn] at h
    | some n =>
      simp [hn] at h
      exact ⟨n, hn, by rw [← h]; rfl⟩

theorem viewLiveStep_at_frontier (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (hinv : ChainEdgeInvar pcall0 codec st) (hfb : FrontierBounded st)
    {pcall : AbstractChain.PrivateCall (Private P)}
    {evt : Event} (q : Query) (d : NodeID) (ctx : ChainAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hlive : ∀ node, HonestNode (istate codec st).nodes d node →
      AbstractChain.LiveContextCore pcall (istate codec st) node d evt ctx)
    {e : AbstractHotStuffView.ExtraState P} (he : st.extra (frontier st) = some e)
    (vtr : AbstractHotStuffView.Transition P Nonce)
    (hb : vtr.base = JoinNetwork.baseTransitionAt codec
      (.local_ d (ChainImplementation.context codec evt q ctx) l) (frontier st)) :
    AbstractHotStuffView.LiveStep (stAt st (frontier st) e) vtr := by
  unfold AbstractHotStuffView.LiveStep
  split
  · rename_i d' c l' hb'
    rw [hb'] at hb
    obtain ⟨c0, l0, h0⟩ := ProofStep.baseTransitionAt_dest codec _ _ d' c l' hb.symm
    simp only [EnumeratedNetwork.Transition.local_.injEq] at h0
    obtain ⟨rfl, -, -⟩ := h0
    have hc := ProofStep.baseTransitionAt_ctx codec d _ l (frontier st) d c l' hb.symm
    subst hc
    intro x hx
    obtain ⟨n, hn, rfl⟩ := honest_view hinv.2.2.2.1 hx
    exact viewLiveContext_at_frontier pcall0 codec st hinv hfb q ctx n he
      (hlive _ (honest_istate_of codec st hn))
  · trivial

theorem istate_nodes_length (codec : Codec.Bytes (View × M)) (st : State P) :
    (istate codec st).nodes.length = st.nodes.length := by
  simp [istate, ProofBuilder.semiInterpretStateExtra,
    ProofBuilder.semiInterpretNodes]

theorem viewTimelyStep_at_frontierP (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (hinv : ChainEdgeInvar pcall0 codec st) (hfb : FrontierBounded st)
    {pcall : AbstractChain.PrivateCall (Private P)}
    {evt : Event} (q : Query) (d : NodeID) (ctx : ChainAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (n : Node)
    (hn : HonestNode st.nodes d n)
    (hctx : AbstractChain.LiveContextCore pcall (istate codec st)
      (interpretNode n) d evt ctx)
    (htimely : (viewNode n (frontier st)).eproof.isSome = true →
      AbstractChain.DelayOk (istate codec st).delay
      (ProtocolDefinitions.duration (istate codec st).extra.params.duration0
        (istate codec st).nodes.length (ctx.failures ())))
    {e : AbstractHotStuffView.ExtraState P} (he : st.extra (frontier st) = some e)
    (sp : AbstractHotStuffView.StateProxy P)
    (hspe : sp.extra = e) (hspd : sp.delay = st.delay)
    (hsps : sp.size = st.nodes.length) (hspn : sp.node = viewNode n (frontier st))
    (vtr : AbstractHotStuffView.Transition P Nonce)
    (hb : vtr.base = JoinNetwork.baseTransitionAt codec
      (.local_ d (ChainImplementation.context codec evt q ctx) l) (frontier st)) :
    AbstractHotStuffView.TimelyStep sp vtr := by
  have hlc := viewLiveContext_at_frontier pcall0 codec st hinv hfb q ctx n he hctx
  rcases hlc with ⟨hcc, hleft⟩ | ⟨hleft, -, hmv⟩
  · exact absurd hleft (by
      obtain ⟨-, hcur, -⟩ := hctx
      exact left_false_at_frontier codec evt q ctx (curView_le_frontier codec st hfb hcur))
  unfold AbstractHotStuffView.TimelyStep
  split
  · rename_i d' c l' hb'
    rw [hb'] at hb
    have hc := ProofStep.baseTransitionAt_ctx codec d _ l (frontier st) d' c l' hb.symm
    subst hc
    refine Or.inr ⟨fun hep => ?_, hleft, by rw [hspe, hspn]; exact hmv⟩
    have htimely := htimely (by rw [hspn] at hep; exact hep)
    obtain ⟨e0, he0⟩ := Option.isSome_iff_exists.mp (hinv.2.2.2.1 0).1
    have hd0 := hinv.2.2.2.2.durations _ e e0 he he0
    rw [hspd, hsps, hspe, hd0, context_kctx]
    rw [istate_nodes_length] at htimely
    simpa [istate, ProofBuilder.semiInterpretStateExtra, interpretExtra, he0,
      ChainImplementation.viewReads, AbstractHotStuffView.DelayOk,
      AbstractChain.DelayOk, AbstractChain.delayLowerBound,
      AbstractHotStuffView.delayLowerBound, AbstractChain.synchronizationTolerance,
      AbstractHotStuffView.synchronizationTolerance] using htimely
  · trivial

theorem viewTimelyStep_at_frontier (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (hinv : ChainEdgeInvar pcall0 codec st) (hfb : FrontierBounded st)
    {pcall : AbstractChain.PrivateCall (Private P)}
    {evt : Event} (q : Query) (d : NodeID) (ctx : ChainAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (n : Node)
    (hn : HonestNode st.nodes d n)
    (hctx : AbstractChain.LiveContextCore pcall (istate codec st)
      (interpretNode n) d evt ctx)
    (htimely : AbstractChain.DelayOk (istate codec st).delay
      (ProtocolDefinitions.duration (istate codec st).extra.params.duration0
        (istate codec st).nodes.length (ctx.failures ())))
    {e : AbstractHotStuffView.ExtraState P} (he : st.extra (frontier st) = some e)
    (sp : AbstractHotStuffView.StateProxy P)
    (hspe : sp.extra = e) (hspd : sp.delay = st.delay)
    (hsps : sp.size = st.nodes.length) (hspn : sp.node = viewNode n (frontier st))
    (vtr : AbstractHotStuffView.Transition P Nonce)
    (hb : vtr.base = JoinNetwork.baseTransitionAt codec
      (.local_ d (ChainImplementation.context codec evt q ctx) l) (frontier st)) :
    AbstractHotStuffView.TimelyStep sp vtr :=
  viewTimelyStep_at_frontierP pcall0 codec st hinv hfb q d ctx l n hn hctx
    (fun _ => htimely) he sp hspe hspd hsps hspn vtr hb

end LiveLink

end ChainRestriction
