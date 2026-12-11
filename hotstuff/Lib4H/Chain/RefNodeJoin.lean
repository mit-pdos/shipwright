import Lib4H.Chain.RefNodeFix
import Lib4H.Chain.RefQuery
import Lib4H.Chain.RefNodeChanged
import Lib4H.Chain.PrecommitCorr

open Runtime (NodeID Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace RefNodeJoin

variable {P M Nonce : Type}

open AbstractHotStuffView

theorem viewNode_eq (a b : AbstractChain.ViewNode)
    (h1 : a.start = b.start) (h2 : a.entry = b.entry)
    (h3 : a.accepted = b.accepted) (h4 : a.voted = b.voted)
    (h5 : a.prepared = b.prepared) (h6 : a.locked = b.locked)
    (h7 : a.commit = b.commit) (h8 : a.left = b.left)
    (h9 : a.payload = b.payload) (h10 : a.changed = b.changed)
    (h11 : a.vote = b.vote) : a = b := by
  cases a; cases b; simp_all

theorem commit_step_evt {Pr : Type} (pc : PrivateCall P)
    (apc : AbstractChain.PrivateCall Pr) (crypto : Cryptosystem Nonce)
    (vcodec : Codec.Bytes M) (sp : StateProxy P)
    (trk : AbstractHotStuffView.Transition P Nonce)
    (cst : AbstractChain.State Pr) (time : Runtime.Time)
    (tr : AbstractChain.Transition Pr Nonce) (w : View)
    {d : NodeID} {ctx : ChainAPI.Context} {kc : HotStuffViewAPI.Context}
    {l lw : EnumeratedNetwork.LocalTransition Nonce}
    (ht : tr.base = .local_ d ctx l) (hk : trk.base = .local_ d kc lw)
    (hmsg : ∀ cr src msg ps, lw = .message cr src msg ps →
      l = lw ∧ apc.msgView msg = some w)
    (htime : ∀ t, lw = .timeout t → l = lw)
    (hsee : lw = .interrupt → AbstractChain.SeesInterrupt apc ctx l w)
    (hun : kc.unseal_ = AbstractChain.unsealAt apc cst.extra.priv ctx.toReads w)
    (hrec : ∀ u msg sigs, apc.commit w u cst.extra.priv d msg sigs =
      pc.commit (HotStuffRoundAPI.checkViewProof u) sp.extra.priv d msg sigs)
    (hview : sp.extra.params.view = w)
    (hcorr : ∀ msg sigs,
      EnumeratedNetwork.transitionEvent crypto tr.base = .message msg sigs →
      apc.msgView msg = some w →
      (AbstractChain.CommitStep apc cst.extra ctx.toReads
          (interpretViewNode sp.node) d (.message msg sigs) w ↔
        CommitReceiveTransitionOk vcodec pc sp d (.message msg sigs)
          (AbstractChain.unsealAt apc cst.extra.priv ctx.toReads w))) :
    (interpretViewNode (nextNodeLocal pc crypto vcodec sp trk)).commit =
      (AbstractChain.nextViewNode apc crypto cst time tr w
        (interpretViewNode sp.node)).commit := by
  have ht0 := ht
  rw [RefNodeFix.nextViewNode_commit apc crypto cst time tr w _ ht]
  show (nextNodeLocal pc crypto vcodec sp trk).ccert = _
  rw [RefNodeFix.nextNodeLocal_ccert pc crypto vcodec sp trk hk, hk, ht]
  have hoff : ∀ evt, (∀ msg sigs, evt = .message msg sigs →
        apc.msgView msg ≠ some w) →
      ¬ AbstractChain.CommitStep apc cst.extra ctx.toReads
        (interpretViewNode sp.node) d evt w := by
    intro evt hne hc
    obtain ⟨-, -, ⟨qc, hqc, -⟩, -⟩ := hc
    cases evt with
    | message msg sigs =>
      simp [AbstractChain.commitCert, hne msg sigs rfl] at hqc
    | _ => simp [AbstractChain.commitCert] at hqc
  cases lw with
  | timeout t =>
    have hl := htime t rfl
    subst hl
    rw [if_neg (hoff _ (by simp [EnumeratedNetwork.transitionEvent]))]
    simp [CommitReceiveTransitionOk, EnumeratedNetwork.transitionEvent,
      interpretViewNode]
  | interrupt =>
    have hs := hsee rfl
    rw [if_neg (hoff _ ?_)]
    · simp [CommitReceiveTransitionOk, EnumeratedNetwork.transitionEvent,
        interpretViewNode]
    · intro msg sigs hev hmv
      cases l with
      | message cr src msg' ps =>
        simp only [EnumeratedNetwork.transitionEvent, Runtime.Event.message.injEq] at hev
        obtain ⟨rfl, -⟩ := hev
        simp [AbstractChain.SeesInterrupt, hmv] at hs
      | _ => simp [EnumeratedNetwork.transitionEvent] at hev
  | message cr src msg ps =>
    obtain ⟨hl, hmv⟩ := hmsg cr src msg ps rfl
    subst hl
    have hev : EnumeratedNetwork.transitionEvent crypto
        (EnumeratedNetwork.Transition.local_ d ctx
          (EnumeratedNetwork.LocalTransition.message cr src msg ps)) =
        .message msg (EnumeratedNetwork.signMessages crypto ps src) := rfl
    have hevk : EnumeratedNetwork.transitionEvent crypto
        (EnumeratedNetwork.Transition.local_ d kc
          (EnumeratedNetwork.LocalTransition.message cr src msg ps)) =
        .message msg (EnumeratedNetwork.signMessages crypto ps src) := rfl
    have hc := hcorr msg (EnumeratedNetwork.signMessages crypto ps src)
      (by rw [ht0]; rfl) hmv
    rw [hev, hevk]
    generalize EnumeratedNetwork.signMessages crypto ps src = sigs at hc ⊢
    rw [← hun] at hc
    by_cases hv : CommitReceiveTransitionOk vcodec pc sp d (.message msg sigs)
        kc.unseal_
    · rw [if_pos hv, if_pos (hc.mpr hv)]
      obtain ⟨-, -, ⟨qc, hqc, -⟩, -⟩ := hc.mpr hv
      obtain ⟨-, -, -, hsome, hval, -, -⟩ := hv
      obtain ⟨c, hcs⟩ := Option.isSome_iff_exists.mp hsome
      rw [hcs] at hval
      simp only [AbstractChain.commitCert, hmv, ite_true, hrec, ← hun, hcs] at hqc ⊢
      split_ifs at hqc ⊢ with hex
      simp only [Option.get!_some, hview, ← hval]
    · rw [if_neg hv, if_neg (fun h => hv (hc.mp h))]
      rfl

theorem viewStep_proxy {Pr : Type} (pc : PrivateCall P)
    (apc : AbstractChain.PrivateCall Pr) (crypto : Cryptosystem Nonce)
    (vcodec : Codec.Bytes M) (sp : StateProxy P)
    (trk : AbstractHotStuffView.Transition P Nonce)
    (cst : AbstractChain.State Pr) (time : Runtime.Time)
    (tr : AbstractChain.Transition Pr Nonce) (w : View)
    {d : NodeID} {ctx : ChainAPI.Context} {kc : HotStuffViewAPI.Context}
    {l lw : EnumeratedNetwork.LocalTransition Nonce}
    (ht : tr.base = .local_ d ctx l) (hk : trk.base = .local_ d kc lw)
    (hmsg : ∀ cr src msg ps, lw = .message cr src msg ps →
      l = lw ∧ apc.msgView msg = some w)
    (htime : ∀ t, lw = .timeout t → l = lw)
    (hsee : lw = .interrupt → AbstractChain.SeesInterrupt apc ctx l w)
    (hun : kc.unseal_ = AbstractChain.unsealAt apc cst.extra.priv ctx.toReads w)
    (hprop : ∀ u msg sigs, apc.proposal w u cst.extra.priv d msg sigs =
      messageViewProof pc u false sp.extra.priv d msg sigs)
    (hpprop : ∀ u msg sigs, apc.pproof w u cst.extra.priv d msg sigs =
      pc.pproof u sp.extra.priv d msg sigs)
    (hint : kc.interrupt = ChainImplementation.viewInterrupt ctx w)
    (hsize : d < sp.size)
    (hdec : ProofDecodes sp.node)
    (hdec' : ProofDecodes (nextNodeLocal pc crypto vcodec sp trk))
    (hrecP : ∀ u msg sigs, apc.prepare w u cst.extra.priv d msg sigs =
      pc.prepare (HotStuffRoundAPI.checkViewProof u) sp.extra.priv d msg sigs)
    (hchkP : ∀ c : ValueCertificate, c.view = w →
      apc.checkPrepare cst.extra.priv c = pc.pcertx sp.extra.priv c)
    (hrecL : ∀ u msg sigs, apc.precommit w u cst.extra.priv d msg sigs =
      pc.precommit (HotStuffRoundAPI.checkViewProof u) sp.extra.priv d msg sigs)
    (hchkL : ∀ c : ValueCertificate, c.view = w →
      apc.checkPrecommit cst.extra.priv c = pc.pccertx sp.extra.priv c)
    (hview : sp.extra.params.view = w)
    (hpq : kc.getPrepareCertificate () = ctx.prepareQC ())
    (hleft : kc.left () = AbstractChain.leftAt ctx.toReads w)
    (htm : time = sp.node.time)
    (hent : ∀ msg sigs, apc.entry w cst.extra.priv d msg sigs =
      pc.eproof sp.extra.priv d msg sigs)
    (hchkE : ∀ p, kc.checkEntry p () = apc.checkEntry cst.extra.priv w p)
    (hvpr : ∀ u msg sigs, apc.vproof w u cst.extra.priv d msg sigs =
      pc.vproof u sp.extra.priv d msg sigs)
    (hprepW : ∀ cr src msg ps, l = .message cr src msg ps →
      apc.msgView msg = some w →
      tr.abs.prepared = (nextNodeLocal pc crypto vcodec sp trk).pcert.isSome)
    (hdecm : ∀ cr src msg ps, lw = .message cr src msg ps →
      (vcodec.dec msg).isSome = true)
    (hnvc : ∀ msg sigs,
      EnumeratedNetwork.transitionEvent crypto tr.base = .message msg sigs →
      apc.msgView msg = some w →
      (AbstractChain.ViewChangeStep apc cst.extra.priv ctx.toReads d
          (.message msg sigs) w ↔
        NewViewReceiveTransitionOk vcodec pc sp d (.message msg sigs) kc.unseal_
          kc.checkEntry kc.checkEarlierCertificate))
    (hsend : cst.extra.send w = sp.extra.send)
    (hpcs : ∀ c v, pc.pccertx sp.extra.priv c = some v → sp.xz.pcsend = some v)
    (hpcd : cst.extra.precommitted w = sp.xz.pcsend.isSome)
    (henter : ∀ cr src msg ps, l = .message cr src msg ps →
      apc.msgView msg = some w →
      tr.abs.enter = decide
        ((nextNodeLocal pc crypto vcodec sp trk).eproof.isSome = true ∧
          (nextNodeLocal pc crypto vcodec sp trk).eproof =
            AbstractChain.voteEntry apc cst.extra.priv d
              (EnumeratedNetwork.transitionEvent crypto tr.base) w))
    (hvoted : sp.node.pvote = none →
      tr.abs.voted w = (nextNodeLocal pc crypto vcodec sp trk).pvote.isSome)
    (hleave : tr.abs.leave w = (nextNodeLocal pc crypto vcodec sp trk).vcsent)
    (hchangedW : tr.abs.changed w = (nextNodeLocal pc crypto vcodec sp trk).nvrecv)
    (hvc : sp.node.nvrecv = false →
      (nextNodeLocal pc crypto vcodec sp trk).nvrecv = true →
      AbstractChain.ViewChangeStep apc cst.extra.priv ctx.toReads d
        (EnumeratedNetwork.transitionEvent crypto tr.base) w)
    (hrec : ∀ u msg sigs, apc.commit w u cst.extra.priv d msg sigs =
      pc.commit (HotStuffRoundAPI.checkViewProof u) sp.extra.priv d msg sigs)
    (hcorr : ∀ msg sigs,
      EnumeratedNetwork.transitionEvent crypto tr.base = .message msg sigs →
      apc.msgView msg = some w →
      (AbstractChain.CommitStep apc cst.extra ctx.toReads
          (interpretViewNode sp.node) d (.message msg sigs) w ↔
        CommitReceiveTransitionOk vcodec pc sp d (.message msg sigs)
          (AbstractChain.unsealAt apc cst.extra.priv ctx.toReads w))) :
    interpretViewNode (nextNodeLocal pc crypto vcodec sp trk) =
      AbstractChain.nextViewNode apc crypto cst time tr w
        (interpretViewNode sp.node) := by
  have hvoteE : ∀ cr src msg ps, lw = .message cr src msg ps →
      (VoteEntersOnStep pc crypto sp trk ↔
        (interpretViewNode sp.node).entry.isNone = true ∧
        AbstractChain.EntryVoteStep apc cst.extra.priv d
          (EnumeratedNetwork.transitionEvent crypto tr.base) w) := by
    intro cr src msg ps hl
    obtain ⟨hl', hmv⟩ := hmsg cr src msg ps hl
    subst hl
    subst hl'
    simp only [VoteEntersOnStep, hk, ht, EnumeratedNetwork.transitionEvent,
      AbstractChain.EntryVoteStep, AbstractChain.voteEntry, hmv, if_true, hent,
      interpretViewNode]
    cases he : pc.eproof sp.extra.priv d msg
        (EnumeratedNetwork.signMessages crypto ps src) <;> simp [hchkE]
  have hacc := RefNode.accepted_step pc apc crypto vcodec sp trk cst time tr w
    ht hk hmsg htime hsee hvoteE hun hprop hint hsize hdec hleft hvpr
  have hcommit := commit_step_evt pc apc crypto vcodec sp trk cst time tr w
    ht hk hmsg htime hsee hun hrec hview hcorr
  have hentry := RefNodeFix.entry_step' pc apc crypto vcodec sp trk cst time tr
    w ht hk hmsg htime hsee hun hprop hent hchkE hint hdec henter
  have hstart := RefNodeMore.start_step pc apc crypto vcodec sp trk cst time tr
    w ht hk htm hentry
  have hvot : (interpretViewNode (nextNodeLocal pc crypto vcodec sp trk)).voted =
      (AbstractChain.nextViewNode apc crypto cst time tr w
        (interpretViewNode sp.node)).voted := by
    cases hpv : sp.node.pvote with
    | none =>
      exact RefNodeMore.voted_step pc apc crypto vcodec sp trk cst time tr w
        ht hk hmsg htime hsee hleft hun hpprop hdec' hacc (hvoted hpv)
    | some v =>
      rw [RefNodeMore.nextViewNode_voted apc crypto cst time tr w _ ht]
      have hkeep := fun e => ViewStep.nextPrepareVote_keep pc e sp trk
        (nextNodeViewProof pc crypto sp trk) hpv
      simp [interpretViewNode, ViewStep.nextNodeLocal_pvote, hk, hkeep, hpv]
  have hprep := RefNode.prepared_step pc apc crypto vcodec sp trk cst time tr w
    ht hk hmsg hun hrecP hchkP hview hprepW
  have hlockW := PrecommitCorr.lockWit_of pc apc crypto vcodec sp trk cst time tr w
    ht hk hmsg htime hsee hun hrecL hchkL hview hdecm hdec' hacc hcorr hnvc hsend
    hpcs hpcd
  have hlock := RefNode.locked_step pc apc crypto vcodec sp trk cst time tr w
    ht hk hmsg hun hrecL hchkL hview hlockW
  have hlp := RefNode.left_step pc apc crypto vcodec sp trk cst time tr w
    ht hk hmsg htime hpq hleave (by
      intro h
      rw [← hentry]
      simpa [interpretViewNode] using h)
  have hchg := RefNodeChanged.changed_step pc apc crypto vcodec sp trk cst time tr
    w ht hk hmsg hchangedW hvc
  have hvote := RefNodeMore.vote_step pc apc crypto vcodec sp trk cst time tr w
    ht hk hmsg hun hpprop hvot
  exact viewNode_eq _ _ hstart hentry hacc hvot hprep hlock hcommit hlp.1 hlp.2 hchg
    hvote

open RefStep

noncomputable def postState (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P) (ctr : ChildTr M P Nonce) (id : NodeID) : State P :=
  { st with extra := joinExtra pcall0 crypto codec st ctr,
            nodes := st.nodes.map fun o =>
              o.map (joinNode pcall0 crypto codec st ctr id) }

noncomputable def absTr (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P) (ctr : ChildTr M P Nonce) (tr : ParentTr P Nonce)
    (id : NodeID) : AbstractChain.Transition (Private P) Nonce :=
  { base := tr.base,
    abs := interpretTransition pcall0 crypto codec st
      (postState pcall0 crypto codec st ctr id) tr }

def ViewStepAt (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P) (ctr : ChildTr M P Nonce)
    (tr : ParentTr P Nonce) (d : NodeID) (n : Node) (w : View) : Prop :=
  interpretViewNode (viewNode (joinNode pcall0 crypto codec st ctr d n) w) =
    AbstractChain.nextViewNode (interpretPrivateCall pcall0 codec) crypto (ast st)
      (interpretNode n).time (absTr pcall0 crypto codec st ctr tr d) w
      ((interpretNode n).views w)

def ViewChangeCorr (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (View × M))
    (st : State P) (id : NodeID) (r : ChainAPI.Reads) (qy : Query)
    (evt : Runtime.Event) : Prop :=
  ∀ n, HonestNode st.nodes id n → ∀ msg sigs w e, evt = .message msg sigs →
    (interpretPrivateCall pcall0 codec).msgView msg = some w →
    st.extra w = some e →
    AbstractHotStuffView.NewViewReceiveTransitionOk (JoinProgram.codecAt codec w)
      (pcallAt pcall0 codec w) (AbstractHotStuffView.proxy (stAt st w e) (viewNode n w))
      id (.message msg sigs) (ChainImplementation.unsealProposal r qy w)
      (ChainImplementation.checkEntry qy w) (ChainImplementation.checkEarlier qy w) →
    AbstractChain.ViewChangeStep (interpretPrivateCall pcall0 codec)
      (interpretPrivate st) r id (.message msg sigs) w

theorem nodeStepOk_of_views (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P) (ctr : ChildTr M P Nonce) (tr : ParentTr P Nonce)
    (d : NodeID) (n : Node) (x : AbstractHotStuffView.Node)
    (hlive : (st.extra 0).isSome = true) (hx : n 0 = some x)
    {cctx : ChainRestriction.Context} {ctx : ChainAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : ctr.base = .local_ d cctx l) (hbp : tr.base = .local_ d ctx l)
    (hd : d < st.nodes.length) (hs : (st.nodes[d]'hd).isSome = true)
    (hviews : ∀ w, ViewStepAt pcall0 crypto codec st ctr tr d n w) :
    NodeStepOk pcall0 crypto codec st ctr tr d n := by
  have htime := node_time pcall0 crypto codec st ctr tr
    (absTr pcall0 crypto codec st ctr tr d).abs d n x hlive hx hb hbp hd hs
  have hl : (ast st).nodes.length = st.nodes.length := by simp [ast]
  have hnext : ∀ T : AbstractChain.Transition (Private P) Nonce, T.base = tr.base →
      AbstractChain.nextNode (interpretPrivateCall pcall0 codec) crypto (ast st)
        T d (interpretNode n) =
      AbstractChain.nextNodeLocal (interpretPrivateCall pcall0 codec) crypto
        (ast st) (interpretNode n) T := by
    intro T hT
    simp [AbstractChain.nextNode, hT, hbp, hl, hd]
  have hmk : ∀ a b : AbstractChain.Node, a.time = b.time → a.views = b.views →
      a = b := by
    intro a b h1 h2; cases a; cases b; simp_all
  unfold NodeStepOk
  simp only
  rw [hnext _ rfl] at htime ⊢
  refine hmk _ _ htime ?_
  funext w
  have hv := hviews w
  unfold ViewStepAt at hv
  simp only [AbstractChain.nextNodeLocal, hbp]
  simp only [absTr, postState, hbp] at hv
  exact hv

noncomputable abbrev nextAt (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (ctr : ChildTr M P Nonce) (w : View) (sp : StateProxy P) :
    AbstractHotStuffView.Node :=
  nextNodeLocal (pcallAt pcall0 codec w) crypto (JoinProgram.codecAt codec w) sp
    (JoinNetwork.transitionAt codec ctr w)

theorem baseAt_local {C : Type} (codec : Codec.Bytes (View × M))
    (w : View) (d : NodeID) (c : JoinProgram.MapContext View C)
    (l : EnumeratedNetwork.LocalTransition Nonce) :
    JoinNetwork.baseTransitionAt codec (.local_ d c l) w = .global .noop ∨
      ∃ c' l', JoinNetwork.baseTransitionAt codec (.local_ d c l) w = .local_ d c' l' := by
  cases l <;> simp only [JoinNetwork.baseTransitionAt] <;> (repeat' split) <;>
    first | (left; rfl) | (right; exact ⟨_, _, rfl⟩)

theorem joinNode_cases_at' (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P) (ctr : ChildTr M P Nonce)
    (id : NodeID) (n : Node) (hn : HonestNode st.nodes id n) (w : View)
    (x' : AbstractHotStuffView.Node)
    (h : joinNode pcall0 crypto codec st ctr id n w = some x') :
    ∃ x e, n w = some x ∧ st.extra w = some e ∧
      ((x' = x ∧ ∀ c l, ctr.base = .local_ id c l →
          JoinNetwork.baseTransitionAt codec ctr.base w = .global .noop) ∨
        (id < (proxy (stAt st w e) x).size ∧
        (∃ c l, JoinNetwork.baseTransitionAt codec ctr.base w = .local_ id c l) ∧
        x' = nextAt pcall0 crypto codec ctr w (proxy (stAt st w e) x))) := by
  change ProofBuilder.treeOverNatVertexNode
      (AbstractHotStuffView.spec (Private := P) (Message := M) (Nonce := Nonce))
      crypto codec pcall0 st ctr id n w = some x' at h
  unfold ProofBuilder.treeOverNatVertexNode at h
  split at h
  · rename_i hm
    obtain ⟨hme, hmn⟩ := hm
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hme
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hmn
    refine ⟨x, e, hx, he, ?_⟩
    simp only [Option.some.injEq] at h
    subst h
    have hge : Dafny.IMap.get st.extra w hme = e := by
      simp [Dafny.IMap.get, he]
    have hgx : Dafny.IMap.get n w hmn = x := by
      simp [Dafny.IMap.get, hx]
    obtain ⟨hlt, hs⟩ := ProofStep.honest_present st.nodes id n hn
    have hW : ∀ c0' c l,
        ctr.base = .local_ id c l →
        ProofBuilder.wrapTransition crypto codec c0' st ctr.base = ctr.base :=
      fun c0' c l hb => by
        rw [hb]; exact ProofStep.wrap_local crypto codec c0' st id c l hlt hs
    unfold ProofBuilder.treeOverNatVertexNodeKey
    simp only [hge, hgx]
    split
    · rename_i hno
      left
      refine ⟨rfl, fun c l hb => ?_⟩
      simp only [JoinNetwork.transitionAt] at hno
      rw [hW _ c l hb] at hno
      exact hno
    · rename_i hnn
      simp only [AbstractHotStuffView.spec, ProofBuilder.Vertex.build,
        AbstractHotStuffView.nextNode]
      split
      · rename_i dest c l hb
        split
        · rename_i hid
          right
          simp only [JoinNetwork.transitionAt] at hb
          obtain ⟨c0, l0, hw⟩ := ProofStep.baseTransitionAt_dest codec _ w dest c l hb
          obtain ⟨c1, l1, htb⟩ := ProofStep.wrap_dest crypto codec _ st ctr.base dest
            c0 l0 hw
          obtain ⟨hide, hsz⟩ := hid
          subst hide
          rw [hW _ c1 l1 htb] at hb
          refine ⟨hsz, ⟨c, l, hb⟩, ?_⟩
          rw [hW _ c1 l1 htb]
          rfl
        · rename_i hid
          left
          refine ⟨rfl, fun c' l' hb' => ?_⟩
          exfalso
          simp only [JoinNetwork.transitionAt] at hb
          obtain ⟨c0, l0, hw⟩ := ProofStep.baseTransitionAt_dest codec _ w dest c l hb
          obtain ⟨c1, l1, htb⟩ := ProofStep.wrap_dest crypto codec _ st ctr.base dest
            c0 l0 hw
          rw [hb'] at htb
          cases htb
          apply hid
          refine ⟨rfl, ?_⟩
          simpa [ProofBuilder.nodesOverNat, Dafny.Seq.gen] using hlt
      · rename_i hnl
        left
        refine ⟨rfl, fun c' l' hb' => ?_⟩
        exfalso
        simp only [JoinNetwork.transitionAt] at hnn hnl
        rw [hW _ c' l' hb'] at hnn hnl
        rw [hb'] at hnn hnl
        rcases baseAt_local codec w id c' l' with h0 | ⟨c2, l2, h2⟩
        · exact hnn h0
        · rw [hnl] at h2; cases h2
  · cases h

theorem viewStepAt_of_links (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P) (ctr : ChildTr M P Nonce) (tr : ParentTr P Nonce)
    (d : NodeID) (n : Node) (hn : HonestNode st.nodes d n) (w : View)
    (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query) (ctx : ChainAPI.Context)
    (jctx : JoinProgram.MapContext View HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : ctr.base = .local_ d jctx l) (hbp : tr.base = .local_ d ctx l)
    (hk : ∀ w, jctx.kctx w =
      { ChainImplementation.viewReads ctx.toReads qy w with
        interrupt := ChainImplementation.viewInterrupt ctx w })
    (hold : ∀ w, ProofDecodes (viewNode n w))
    (hctx : ∀ dest (jctx : JoinProgram.MapContext View HotStuffViewAPI.Context) l,
      ctr.base = .local_ dest jctx l → ∀ w,
      (∀ p, ((jctx.kctx w).unseal_ p ()).isSome = true →
        (AbstractChain.proposalBlock p).isSome = true) ∧
      (∀ val pay oc, (jctx.kctx w).interrupt () = .propose val pay oc →
        (AbstractChain.proposalBlock pay).isSome = true))
    (hnone : joinNode pcall0 crypto codec st ctr d n w = none →
      ViewStepAt pcall0 crypto codec st ctr tr d n w)
    (hsame : ∀ x, n w = some x → joinNode pcall0 crypto codec st ctr d n w = some x →
      JoinNetwork.baseTransitionAt codec ctr.base w = .global .noop →
      ViewStepAt pcall0 crypto codec st ctr tr d n w)
    (hsee : JoinNetwork.baseTransitionAt codec ctr.base w =
        .local_ d (jctx.kctx w) .interrupt →
      AbstractChain.SeesInterrupt (interpretPrivateCall pcall0 codec) ctx l w)
    (hun : (jctx.kctx w).unseal_ = AbstractChain.unsealAt
      (interpretPrivateCall pcall0 codec) (ast st).extra.priv ctx.toReads w)
    (hchkE : ∀ p, (jctx.kctx w).checkEntry p () =
      (interpretPrivateCall pcall0 codec).checkEntry (ast st).extra.priv w p)
    (htm : ∀ x, n w = some x → (interpretNode n).time = x.time)
    (hpriv : ∀ e, st.extra w = some e →
      (∀ u msg sigs, (interpretPrivateCall pcall0 codec).proposal w u
          (ast st).extra.priv d msg sigs =
        messageViewProof (pcallAt pcall0 codec w) u false e.priv d msg sigs) ∧
      (∀ u msg sigs, (interpretPrivateCall pcall0 codec).prepare w u
          (ast st).extra.priv d msg sigs =
        (pcallAt pcall0 codec w).prepare (HotStuffRoundAPI.checkViewProof u)
          e.priv d msg sigs) ∧
      (∀ c : ValueCertificate, c.view = w →
        (interpretPrivateCall pcall0 codec).checkPrepare (ast st).extra.priv c =
          (pcallAt pcall0 codec w).pcertx e.priv c) ∧
      (∀ u msg sigs, (interpretPrivateCall pcall0 codec).precommit w u
          (ast st).extra.priv d msg sigs =
        (pcallAt pcall0 codec w).precommit (HotStuffRoundAPI.checkViewProof u)
          e.priv d msg sigs) ∧
      (∀ c : ValueCertificate, c.view = w →
        (interpretPrivateCall pcall0 codec).checkPrecommit (ast st).extra.priv c =
          (pcallAt pcall0 codec w).pccertx e.priv c) ∧
      (∀ msg sigs, (interpretPrivateCall pcall0 codec).entry w
          (ast st).extra.priv d msg sigs =
        (pcallAt pcall0 codec w).eproof e.priv d msg sigs) ∧
      e.params.view = w)
    (hwit : ∀ sp, sp.node = viewNode n w → joinNode pcall0 crypto codec st ctr d n w =
        some (nextAt pcall0 crypto codec ctr w sp) →
      let T := absTr pcall0 crypto codec st ctr tr d
      let x' := nextAt pcall0 crypto codec ctr w sp
      (∀ cr src msg ps, l = .message cr src msg ps →
        (interpretPrivateCall pcall0 codec).msgView msg = some w →
        T.abs.accept = (interpretViewNode x').accepted.isSome ∧
        T.abs.prepared = x'.pcert.isSome ∧
        T.abs.locked = x'.lock.isSome ∧
        T.abs.enter = decide (x'.eproof.isSome = true ∧
          x'.eproof = AbstractChain.voteEntry (interpretPrivateCall pcall0 codec)
            (ast st).extra.priv d (EnumeratedNetwork.transitionEvent crypto T.base) w)) ∧
      (sp.node.pvote = none → T.abs.voted w = x'.pvote.isSome) ∧
      T.abs.leave w = x'.vcsent ∧ T.abs.changed w = x'.nvrecv)
    (hrecC : ∀ e, st.extra w = some e → ∀ u msg sigs,
      (interpretPrivateCall pcall0 codec).commit w u (ast st).extra.priv d msg sigs =
        (pcallAt pcall0 codec w).commit (HotStuffRoundAPI.checkViewProof u)
          e.priv d msg sigs)
    (hcc : CommitCorr pcall0 codec st d
      (EnumeratedNetwork.transitionEvent crypto tr.base))
    (hvcc : ViewChangeCorr pcall0 codec st d ctx.toReads qy
      (EnumeratedNetwork.transitionEvent crypto tr.base))
    (hvcr : PrecommitCorr.ViewChangeRev pcall0 codec st d ctx.toReads qy
      (EnumeratedNetwork.transitionEvent crypto tr.base))
    (hpl : PrecommitCorr.PrecommitLinks pcall0 codec st) :
    ViewStepAt pcall0 crypto codec st ctr tr d n w := by
  cases hj : joinNode pcall0 crypto codec st ctr d n w with
  | none => exact hnone hj
  | some x' =>
    obtain ⟨x, e, hx, he, hc⟩ :=
      joinNode_cases_at' pcall0 crypto codec st ctr d n hn w x' hj
    rcases hc with ⟨hc, hno⟩ | ⟨hsize, ⟨c0, l0, hloc0⟩, hc⟩
    · subst hc; exact hsame x' hx hj (hno _ _ hb)
    · generalize hspd : proxy (stAt st w e) x = sp at hsize hc
      have hsp : sp.node = x := by rw [← hspd]; rfl
      have hse : sp.extra = e := by rw [← hspd]; rfl
      have hj' : joinNode pcall0 crypto codec st ctr d n w =
          some (nextAt pcall0 crypto codec ctr w sp) := by rw [hj, hc]
      have htb : (JoinNetwork.transitionAt codec ctr w).base =
          JoinNetwork.baseTransitionAt codec ctr.base w := by
        simp only [JoinNetwork.transitionAt]
      have hdecs := ProofStep.joinNode_proofDecodes pcall0 crypto codec st ctr d n
        hn hctx hold
      have hdec : ProofDecodes sp.node := by
        have := hold w; simp only [viewNode, hx, Option.getD_some] at this
        rw [hsp]; exact this
      have hdec' : ProofDecodes (nextAt pcall0 crypto codec ctr w sp) := by
        have := hdecs w
        rw [show ProofBuilder.treeOverNatVertexNode _ crypto codec pcall0 st ctr d n
            = joinNode pcall0 crypto codec st ctr d n from rfl, viewNode, hj,
          Option.getD_some, hc] at this
        exact this
      obtain ⟨hprop, hrecP, hchkP, hrecL, hchkL, hent, hview⟩ := hpriv e he
      obtain ⟨hwm, hvot, hleave, hchgW⟩ := hwit sp (by simp [viewNode, hx, hsp]) hj'
      have hpre : (interpretNode n).views w = interpretViewNode sp.node := by
        simp [interpretNode, viewNode, hx, hsp]
      have hbt := ProofStep.baseTransitionAt_local_cases codec d jctx l w
      rw [← hb] at hbt
      obtain h0 | hloc := hbt
      · rw [h0] at hloc0; cases hloc0
      have hloc' : ∃ lw, (JoinNetwork.transitionAt codec ctr w).base =
            .local_ d (jctx.kctx w) lw ∧
          (∀ cr src msg ps, lw = .message cr src msg ps →
            l = lw ∧ (interpretPrivateCall pcall0 codec).msgView msg = some w) ∧
          (∀ t, lw = .timeout t → l = lw) ∧
          (lw = .interrupt → AbstractChain.SeesInterrupt
            (interpretPrivateCall pcall0 codec) ctx l w) := by
        rcases hloc with ⟨t, hl, h0⟩ | ⟨cr, src, msg, ps, kmsg, hl, hdm, hkw, h0⟩ | h0
        · refine ⟨.timeout t, by rw [htb, h0], ?_, ?_, ?_⟩
          · intro _ _ _ _ h; cases h
          · intro t' h; rw [hl, h]
          · intro h; cases h
        · refine ⟨l, by rw [htb, h0], ?_, ?_, ?_⟩
          · intro cr' src' msg' ps' h
            refine ⟨rfl, ?_⟩
            rw [hl] at h; cases h
            simp [interpretPrivateCall, hdm, hkw]
          · intro t' h; rfl
          · intro h; rw [hl] at h; cases h
        · refine ⟨.interrupt, by rw [htb, h0], ?_, ?_, fun _ => hsee (by rw [h0])⟩
          · intro _ _ _ _ h; cases h
          · intro _ h; cases h
      obtain ⟨lw, hkb, hmsg, htime, hsee'⟩ := hloc'
      have hdecm : ∀ cr src msg ps, lw = .message cr src msg ps →
          ((JoinProgram.codecAt codec w).dec msg).isSome = true := by
        intro cr src msg ps hlw
        obtain ⟨hll, -⟩ := hmsg cr src msg ps hlw
        rcases hloc with ⟨t, hl1, -⟩ | ⟨cr', src', msg', ps', kmsg, hl1, hdm, hkw, -⟩ | h0
        · rw [hll, hlw] at hl1; cases hl1
        · rw [hll, hlw] at hl1
          cases hl1
          obtain ⟨k, m⟩ := kmsg
          simp only at hkw
          subst hkw
          simp [JoinProgram.codecAt, JoinProgram.decoderAt, hdm]
        · rw [htb, h0, hlw] at hkb; cases hkb
      have hvx : viewNode n w = x := by simp [viewNode, hx]
      have hnvcL : ∀ msg sigs, EnumeratedNetwork.transitionEvent crypto
            (absTr pcall0 crypto codec st ctr tr d).base = .message msg sigs →
          (interpretPrivateCall pcall0 codec).msgView msg = some w →
          (AbstractChain.ViewChangeStep (interpretPrivateCall pcall0 codec)
              (ast st).extra.priv ctx.toReads d (.message msg sigs) w ↔
            NewViewReceiveTransitionOk (JoinProgram.codecAt codec w)
              (pcallAt pcall0 codec w) sp d (.message msg sigs)
              (jctx.kctx w).unseal_ (jctx.kctx w).checkEntry
              (jctx.kctx w).checkEarlierCertificate) := by
        intro msg sigs hev hmv
        rw [hk w, ← hspd, ← hvx]
        exact ⟨hvcr n hn msg sigs w e hev he, hvcc n hn msg sigs w e hev hmv he⟩
      unfold ViewStepAt
      rw [hpre]
      simp only [viewNode, hj, Option.getD_some]
      rw [hc]
      have hT : (absTr pcall0 crypto codec st ctr tr d).base = .local_ d ctx l := hbp
      exact viewStep_proxy (pcallAt pcall0 codec w) (interpretPrivateCall pcall0 codec)
        crypto (JoinProgram.codecAt codec w) sp (JoinNetwork.transitionAt codec ctr w)
        (ast st) (interpretNode n).time (absTr pcall0 crypto codec st ctr tr d) w
        hT hkb hmsg htime hsee' hun (by rw [hse]; exact hprop)
        (by
          rw [hse]; intro u msg sigs
          simp [interpretPrivateCall, privatePProof, ast, interpretExtra,
            interpretPrivate, he])
        (by rw [hk w]) hsize hdec hdec'
        (by rw [hse]; exact hrecP) (by rw [hse]; exact hchkP)
        (by rw [hse]; exact hrecL) (by rw [hse]; exact hchkL) (by rw [hse]; exact hview)
        (by rw [hk w]; rfl) (by rw [hk w]; rfl) (by rw [hsp]; exact htm x hx)
        (by rw [hse]; exact hent) hchkE
        (by
          rw [hse]; intro u msg sigs
          simp [interpretPrivateCall, privateVProof, ast, interpretExtra,
            interpretPrivate, he])
        (fun cr src msg ps h1 h2 => (hwm cr src msg ps h1 h2).2.1)
        hdecm hnvcL (by rw [← hspd]; exact (hpl w e he x).1)
        (by rw [← hspd]; exact (hpl w e he x).2.1)
        (by rw [← hspd]; exact (hpl w e he x).2.2)
        (fun cr src msg ps h1 h2 => (hwm cr src msg ps h1 h2).2.2.2)
        hvot hleave hchgW (by
          intro h0 h1
          obtain ⟨⟨cr, src, msg, ps, hlw⟩, hnv⟩ := RefNodeChanged.nvrecv_rise_msg
            (pcallAt pcall0 codec w) crypto (JoinProgram.codecAt codec w) sp
            (JoinNetwork.transitionAt codec ctr w) hkb h0 h1
          obtain ⟨hl, hmv⟩ := hmsg cr src msg ps hlw
          have hev2 : EnumeratedNetwork.transitionEvent crypto
                (JoinNetwork.transitionAt codec ctr w).base =
              EnumeratedNetwork.transitionEvent crypto
                (absTr pcall0 crypto codec st ctr tr d).base := by
            rw [hT, hkb, hl, hlw] <;> simp [EnumeratedNetwork.transitionEvent]
          rw [hev2] at hnv
          generalize hE : EnumeratedNetwork.transitionEvent crypto
            (absTr pcall0 crypto codec st ctr tr d).base = E at hnv ⊢
          cases E with
          | message msg' sigs =>
            have hmm : msg' = msg := by
              rw [hT, hl, hlw] at hE
              simp [EnumeratedNetwork.transitionEvent] at hE
              exact hE.1.symm
            subst hmm
            rw [hk w, ← hspd] at hnv
            have hvx : viewNode n w = x := by simp [viewNode, hx]
            rw [← hvx] at hnv
            exact hvcc n hn msg' sigs w e hE hmv he hnv
          | _ => simp [AbstractHotStuffView.NewViewReceiveTransitionOk] at hnv)
        (by rw [hse]; exact hrecC e he) (by
          intro msg sigs hev hmv
          have h := hcc n hn msg sigs w e ctx.toReads hev
            (by simpa [interpretPrivateCall] using hmv) he
          rw [← hspd, ← hev]
          simp only [viewNode, hx, Option.getD_some] at h
          exact h)

theorem pre_views (nodes : List (Option Node)) (d : NodeID) (n : Node)
    (hn : HonestNode nodes d n) : destViews nodes d = (interpretNode n).views := by
  have hn' : nodes[d]? = some (some n) := hn
  simp [destViews, hn']

theorem post_views (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P) (ctr : ChildTr M P Nonce) (d : NodeID) (n : Node)
    (hn : HonestNode st.nodes d n) (w : View) :
    destViews (postState pcall0 crypto codec st ctr d).nodes d w =
      interpretViewNode (viewNode (joinNode pcall0 crypto codec st ctr d n) w) := by
  have hn' : st.nodes[d]? = some (some n) := hn
  simp [destViews, postState, hn', interpretNode]

theorem witnesses_of (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P) (ctr : ChildTr M P Nonce) (tr : ParentTr P Nonce)
    (d : NodeID) (n : Node) (hn : HonestNode st.nodes d n) (w : View)
    {ctx : ChainAPI.Context} {l : EnumeratedNetwork.LocalTransition Nonce}
    (hbp : tr.base = .local_ d ctx l) (x : AbstractHotStuffView.Node)
    (sp : StateProxy P) (hx : n w = some x) (hsp : sp.node = x)
    (hj : joinNode pcall0 crypto codec st ctr d n w =
      some (nextAt pcall0 crypto codec ctr w sp)) :
    let T := absTr pcall0 crypto codec st ctr tr d
    let x' := nextAt pcall0 crypto codec ctr w sp
    (∀ cr src msg ps, l = .message cr src msg ps →
      (interpretPrivateCall pcall0 codec).msgView msg = some w →
      T.abs.accept = (interpretViewNode x').accepted.isSome ∧
      T.abs.prepared = x'.pcert.isSome ∧
      T.abs.locked = x'.lock.isSome ∧
      T.abs.enter = decide (x'.eproof.isSome = true ∧
        x'.eproof = AbstractChain.voteEntry (interpretPrivateCall pcall0 codec)
          (ast st).extra.priv d (EnumeratedNetwork.transitionEvent crypto T.base) w)) ∧
    (sp.node.pvote = none → T.abs.voted w = x'.pvote.isSome) ∧
    T.abs.leave w = x'.vcsent ∧ T.abs.changed w = x'.nvrecv := by
  have hpost := post_views pcall0 crypto codec st ctr d n hn w
  simp only [viewNode, hj, Option.getD_some] at hpost
  have hpre := pre_views st.nodes d n hn
  intro T x'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro cr src msg ps hl hmv
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [T, absTr, interpretTransition, hbp, hl,
        EnumeratedNetwork.transitionEvent, AbstractChain.msgViewOf, hmv]
      rw [hpost]
      try rfl
  · intro hpv
    simp only [T, absTr, interpretTransition, hbp, hpre, hpost]
    simp [interpretNode, viewNode, hx, interpretViewNode, ← hsp, hpv]
    rfl
  · simp only [T, absTr, interpretTransition, hbp, hpost]
    rfl
  · simp only [T, absTr, interpretTransition, hbp, hpost]
    rfl

theorem nodeStepOk_of_links (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P) (ctr : ChildTr M P Nonce) (tr : ParentTr P Nonce)
    (d : NodeID) (n : Node) (hn : HonestNode st.nodes d n)
    (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query) (ctx : ChainAPI.Context)
    (jctx : JoinProgram.MapContext View HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : ctr.base = .local_ d jctx l) (hbp : tr.base = .local_ d ctx l)
    (hk : ∀ w, jctx.kctx w =
      { ChainImplementation.viewReads ctx.toReads qy w with
        interrupt := ChainImplementation.viewInterrupt ctx w })
    (x0 : AbstractHotStuffView.Node) (hx0 : n 0 = some x0)
    (hlive : (st.extra 0).isSome = true)
    (hold : ∀ w, ProofDecodes (viewNode n w))
    (hctx : ∀ dest (jctx : JoinProgram.MapContext View HotStuffViewAPI.Context) l,
      ctr.base = .local_ dest jctx l → ∀ w,
      (∀ p, ((jctx.kctx w).unseal_ p ()).isSome = true →
        (AbstractChain.proposalBlock p).isSome = true) ∧
      (∀ val pay oc, (jctx.kctx w).interrupt () = .propose val pay oc →
        (AbstractChain.proposalBlock pay).isSome = true))
    (hnone : ∀ w, joinNode pcall0 crypto codec st ctr d n w = none →
      ViewStepAt pcall0 crypto codec st ctr tr d n w)
    (hsame : ∀ w x, n w = some x → joinNode pcall0 crypto codec st ctr d n w = some x →
      JoinNetwork.baseTransitionAt codec ctr.base w = .global .noop →
      ViewStepAt pcall0 crypto codec st ctr tr d n w)
    (hsee : ∀ w, JoinNetwork.baseTransitionAt codec ctr.base w =
        .local_ d (jctx.kctx w) .interrupt →
      AbstractChain.SeesInterrupt (interpretPrivateCall pcall0 codec) ctx l w)
    (hun : ∀ w, (jctx.kctx w).unseal_ = AbstractChain.unsealAt
      (interpretPrivateCall pcall0 codec) (ast st).extra.priv ctx.toReads w)
    (hchkE : ∀ w p, (jctx.kctx w).checkEntry p () =
      (interpretPrivateCall pcall0 codec).checkEntry (ast st).extra.priv w p)
    (htm : ∀ w x, n w = some x → (interpretNode n).time = x.time)
    (hpriv : ∀ w e, st.extra w = some e →
      (∀ u msg sigs, (interpretPrivateCall pcall0 codec).proposal w u
          (ast st).extra.priv d msg sigs =
        messageViewProof (pcallAt pcall0 codec w) u false e.priv d msg sigs) ∧
      (∀ u msg sigs, (interpretPrivateCall pcall0 codec).prepare w u
          (ast st).extra.priv d msg sigs =
        (pcallAt pcall0 codec w).prepare (HotStuffRoundAPI.checkViewProof u)
          e.priv d msg sigs) ∧
      (∀ c : ValueCertificate, c.view = w →
        (interpretPrivateCall pcall0 codec).checkPrepare (ast st).extra.priv c =
          (pcallAt pcall0 codec w).pcertx e.priv c) ∧
      (∀ u msg sigs, (interpretPrivateCall pcall0 codec).precommit w u
          (ast st).extra.priv d msg sigs =
        (pcallAt pcall0 codec w).precommit (HotStuffRoundAPI.checkViewProof u)
          e.priv d msg sigs) ∧
      (∀ c : ValueCertificate, c.view = w →
        (interpretPrivateCall pcall0 codec).checkPrecommit (ast st).extra.priv c =
          (pcallAt pcall0 codec w).pccertx e.priv c) ∧
      (∀ msg sigs, (interpretPrivateCall pcall0 codec).entry w
          (ast st).extra.priv d msg sigs =
        (pcallAt pcall0 codec w).eproof e.priv d msg sigs) ∧
      e.params.view = w)
    (hrecC : ∀ w e, st.extra w = some e → ∀ u msg sigs,
      (interpretPrivateCall pcall0 codec).commit w u (ast st).extra.priv d msg sigs =
        (pcallAt pcall0 codec w).commit (HotStuffRoundAPI.checkViewProof u)
          e.priv d msg sigs)
    (hcc : CommitCorr pcall0 codec st d
      (EnumeratedNetwork.transitionEvent crypto tr.base))
    (hvcc : ViewChangeCorr pcall0 codec st d ctx.toReads qy
      (EnumeratedNetwork.transitionEvent crypto tr.base))
    (hvcr : PrecommitCorr.ViewChangeRev pcall0 codec st d ctx.toReads qy
      (EnumeratedNetwork.transitionEvent crypto tr.base))
    (hpl : PrecommitCorr.PrecommitLinks pcall0 codec st) :
    NodeStepOk pcall0 crypto codec st ctr tr d n := by
  obtain ⟨hd, hs⟩ := ProofStep.honest_present st.nodes d n hn
  refine nodeStepOk_of_views pcall0 crypto codec st ctr tr d n x0 hlive hx0 hb hbp
    hd hs fun w => ?_
  refine viewStepAt_of_links pcall0 crypto codec st ctr tr d n hn w qy ctx jctx l
    hb hbp hk hold hctx (hnone w) (hsame w) (hsee w) (hun w) (hchkE w)
    (htm w) (hpriv w) ?_ (hrecC w) hcc hvcc hvcr hpl
  intro sp hspn hj
  cases hxw : n w with
  | none =>
    exfalso
    obtain ⟨x, -, hx, -, -⟩ := joinNode_cases_at' pcall0 crypto codec st
      ctr d n hn w _ hj
    rw [hxw] at hx; cases hx
  | some x =>
    have hsp : sp.node = x := by simp [hspn, viewNode, hxw]
    exact witnesses_of pcall0 crypto codec st ctr tr d n hn w hbp x sp hxw hsp hj

theorem hun_of {crypto : Cryptosystem Nonce} {pcall0 : PrePrivateCall M P}
    {codec : Codec.Bytes (View × M)} {st : State P} {id : NodeID}
    {evt : Runtime.Event} {qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query}
    (h : ChildQueryValid pcall0 crypto codec st id evt qy)
    (hl : ViewChangeLocalized pcall0 codec st qy) (ctx : ChainAPI.Context)
    (jctx : JoinProgram.MapContext View HotStuffViewAPI.Context)
    (hk : ∀ w, jctx.kctx w =
      { ChainImplementation.viewReads ctx.toReads qy w with
        interrupt := ChainImplementation.viewInterrupt ctx w }) (w : View) :
    (jctx.kctx w).unseal_ = AbstractChain.unsealAt
      (interpretPrivateCall pcall0 codec) (ast st).extra.priv ctx.toReads w := by
  rw [hk w]
  exact (unseal_eq h hl ctx.toReads w).symm

end RefNodeJoin

end ChainRestriction
