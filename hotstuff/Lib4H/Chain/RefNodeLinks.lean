import Lib4H.Chain.RefNodeJoin
import Lib4H.Chain.RefParams
import Lib4H.Chain.RefNodeSame

open Runtime (NodeID Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace RefNodeLinks

variable {P M Nonce : Type}

open AbstractHotStuffView RefStep RefNodeJoin

theorem htm_of {st : State P} (hc : ClocksAgree st) {d : NodeID} {n : Node}
    (hn : HonestNode st.nodes d n) :
    ∀ w x, n w = some x → (interpretNode n).time = x.time := by
  intro w x hx
  have h := hc d n hn w
  simp only [viewNode, hx, Option.getD_some] at h
  show (viewNode n 0).time = x.time
  rw [h]; rfl

theorem hpriv_of (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (View × M))
    {st : State P} (hpv : ViewParams st) (d : NodeID) :
    ∀ w e, st.extra w = some e →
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
      e.params.view = w := by
  intro w e he
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hpv w e he⟩
  · intro u msg sigs
    simp [interpretPrivateCall, privateProposal, ast, interpretExtra,
      interpretPrivate, he]
  · intro u msg sigs
    simp [interpretPrivateCall, privatePhase, ast, interpretExtra,
      interpretPrivate, he]
  · intro c hc; subst hc
    simp [interpretPrivateCall, privateCheckPhase, checkAt, ast, interpretExtra,
      interpretPrivate, he]
  · intro u msg sigs
    simp [interpretPrivateCall, privatePhase, ast, interpretExtra,
      interpretPrivate, he]
  · intro c hc; subst hc
    simp [interpretPrivateCall, privateCheckPhase, checkAt, ast, interpretExtra,
      interpretPrivate, he]
  · intro msg sigs
    simp [interpretPrivateCall, privateEntry, ast, interpretExtra,
      interpretPrivate, he]

theorem hrecC_of (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (View × M))
    (st : State P) (d : NodeID) :
    ∀ w e, st.extra w = some e → ∀ u msg sigs,
      (interpretPrivateCall pcall0 codec).commit w u (ast st).extra.priv d msg sigs =
        (pcallAt pcall0 codec w).commit (HotStuffRoundAPI.checkViewProof u)
          e.priv d msg sigs := by
  intro w e he u msg sigs
  simp [interpretPrivateCall, privateCommit, ast, interpretExtra,
    interpretPrivate, he]

theorem hchkE_of {crypto : Cryptosystem Nonce} {pcall0 : PrePrivateCall M P}
    {codec : Codec.Bytes (View × M)} {st : State P} {id : NodeID}
    {evt : Runtime.Event} {qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query}
    (h : ChildQueryValid pcall0 crypto codec st id evt qy)
    (hpv : ViewParams st) (ctx : ChainAPI.Context)
    (jctx : JoinProgram.MapContext View HotStuffViewAPI.Context)
    (hk : ∀ w, jctx.kctx w =
      { ChainImplementation.viewReads ctx.toReads qy w with
        interrupt := ChainImplementation.viewInterrupt ctx w }) :
    ∀ w p, (jctx.kctx w).checkEntry p () =
      (interpretPrivateCall pcall0 codec).checkEntry (ast st).extra.priv w p := by
  intro w p
  rw [hk w]
  exact checkEntry_agrees h (viewChangeLocalized_of h hpv) w p

theorem joinNode_some (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) {st : State P} (ctr : ChildTr M P Nonce)
    (hlive : LiveViews st) {d : NodeID} {n : Node} (hn : HonestNode st.nodes d n)
    (w : View) : joinNode pcall0 crypto codec st ctr d n w ≠ none := by
  obtain ⟨hid, -⟩ := ProofStep.honest_present st.nodes d n hn
  have hn' : st.nodes[d]? = some (some n) := hn
  rw [List.getElem?_eq_getElem hid] at hn'
  have hnw : (n w).isSome = true :=
    (hlive w).2 d hid n (by simpa using hn')
  have hew : (st.extra w).isSome = true := (hlive w).1
  unfold joinNode ProofBuilder.treeOverNatVertexNode
  rw [dite_eq_left_of_eq_true (eq_true ⟨hew, hnw⟩)]
  simp

theorem hk_of (codec : Codec.Bytes (View × M)) (evt : Runtime.Event)
    (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query) (ctx : ChainAPI.Context)
    (jctx : JoinProgram.MapContext View HotStuffViewAPI.Context)
    (hjc : jctx = ChainImplementation.context codec evt qy ctx) :
    ∀ w, jctx.kctx w =
      { ChainImplementation.viewReads ctx.toReads qy w with
        interrupt := ChainImplementation.viewInterrupt ctx w } := by
  intro w
  subst hjc
  unfold ChainImplementation.context
  cases evt with
  | message emsg _ => simp only []; split <;> rfl
  | _ => rfl

theorem hsee_of (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query) (ctx : ChainAPI.Context)
    (d : NodeID) (l : EnumeratedNetwork.LocalTransition Nonce)
    (jctx : JoinProgram.MapContext View HotStuffViewAPI.Context)
    (hjc : jctx = ChainImplementation.context codec
      (EnumeratedNetwork.transitionEvent crypto (.local_ d ctx l)) qy ctx) :
    ∀ w, JoinNetwork.baseTransitionAt codec (.local_ d jctx l) w =
        .local_ d (jctx.kctx w) .interrupt →
      AbstractChain.SeesInterrupt (interpretPrivateCall pcall0 codec) ctx l w := by
  intro w h
  subst hjc
  cases l with
  | timeout t => simp [JoinNetwork.baseTransitionAt] at h
  | interrupt =>
    simp only [AbstractChain.SeesInterrupt]
    simp only [JoinNetwork.baseTransitionAt, EnumeratedNetwork.transitionEvent,
      ChainImplementation.context] at h
    by_contra hw
    split_ifs at h <;> simp_all
  | message cr src msg ps =>
    simp only [AbstractChain.SeesInterrupt, interpretPrivateCall]
    simp only [JoinNetwork.baseTransitionAt, EnumeratedNetwork.transitionEvent,
      ChainImplementation.context] at h
    cases hd : codec.dec msg with
    | none => simp_all
    | some km =>
      simp only [hd] at h ⊢
      split_ifs at h with h1 h2 h3 <;> simp_all <;>
        (have h1' : w ≠ km.1 := fun e => h1 e.symm) <;> tauto

theorem hctx_of (ctr : ChildTr M P Nonce) (d : NodeID)
    (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query) (ctx : ChainAPI.Context)
    (jctx : JoinProgram.MapContext View HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : ctr.base = .local_ d jctx l)
    (hk : ∀ w, jctx.kctx w =
      { ChainImplementation.viewReads ctx.toReads qy w with
        interrupt := ChainImplementation.viewInterrupt ctx w }) :
    ∀ dest (jctx : JoinProgram.MapContext View HotStuffViewAPI.Context) l,
      ctr.base = .local_ dest jctx l → ∀ w,
      (∀ p, ((jctx.kctx w).unseal_ p ()).isSome = true →
        (AbstractChain.proposalBlock p).isSome = true) ∧
      (∀ val pay oc, (jctx.kctx w).interrupt () = .propose val pay oc →
        (AbstractChain.proposalBlock pay).isSome = true) := by
  intro dest jctx' l' h w
  rw [hb] at h
  injection h with _ hj _
  subst hj
  rw [hk w]
  constructor
  · intro p hp
    unfold AbstractChain.proposalBlock
    cases hdp : HotStuffBlock.decodeProposal p with
    | none =>
      simp [ChainImplementation.viewReads, ChainImplementation.unsealProposal, hdp,
        RuntimeLibrary.futureNone] at hp
    | some _ => rfl
  · intro val pay oc hi
    simp only [ChainImplementation.viewInterrupt] at hi
    split at hi
    · split_ifs at hi
      cases hi
      simp [AbstractChain.proposalBlock, HotStuffBlock.decodeProposal_encodeProposal]
    · split_ifs at hi
    · cases hi

theorem viewChangeCorr_of {pcall0 : PrePrivateCall M P} {crypto : Cryptosystem Nonce}
    {codec : Codec.Bytes (View × M)} {st : State P} {d : NodeID}
    {evt : Runtime.Event} {q : Query} (r : ChainAPI.Reads)
    (hqv : ChildQueryValid pcall0 crypto codec st d evt q) (hlive : LiveViews st)
    (hpv : ViewParams st) :
    ViewChangeCorr pcall0 codec st d r q evt := by
  intro n hn msg sigs w e hev hmv he hnv
  subst hev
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

theorem nodeStepOk_of_invar (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P) (ctr : ChildTr M P Nonce) (tr : ParentTr P Nonce)
    (d : NodeID) (n : Node) (hn : HonestNode st.nodes d n)
    (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query) (ctx : ChainAPI.Context)
    (jctx : JoinProgram.MapContext View HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : ctr.base = .local_ d jctx l) (hbp : tr.base = .local_ d ctx l)
    (hjc : jctx = ChainImplementation.context codec
      (EnumeratedNetwork.transitionEvent crypto (.local_ d ctx l)) qy ctx)
    (hinv : ChainEdgeInvar pcall0 codec st)
    (hq : ChildQueryValid pcall0 crypto codec st d
      (EnumeratedNetwork.transitionEvent crypto (.local_ d ctx l)) qy) :
    NodeStepOk pcall0 crypto codec st ctr tr d n := by
  have hlive : LiveViews st := hinv.2.2.2.1
  have hmore : ChainMoreInvar pcall0 codec st := hinv.2.2.2.2
  have hk := hk_of codec _ qy ctx jctx hjc
  obtain ⟨hid, -⟩ := ProofStep.honest_present st.nodes d n hn
  have hn' : st.nodes[d]? = some (some n) := hn
  rw [List.getElem?_eq_getElem hid] at hn'
  obtain ⟨x0, hx0⟩ := Option.isSome_iff_exists.mp
    ((hlive 0).2 d hid n (by simpa using hn'))
  have hcc := commitCorr_of hq hlive hmore.params hinv.2.1 hinv.2.2.1
    hmore.decodes
  refine nodeStepOk_of_links pcall0 crypto codec st ctr tr d n hn qy ctx jctx l
    hb hbp hk x0 hx0 (hlive 0).1 (hmore.decodes d n hn)
    (hctx_of ctr d qy ctx jctx l hb hk)
    (fun w h => absurd h (joinNode_some pcall0 crypto codec ctr hlive hn w))
    (fun w x hx hj hno => RefNodeSame.hsame_of pcall0 crypto codec st ctr (ast st)
      (absTr pcall0 crypto codec st ctr tr d) d n w x
      (EnumeratedNetwork.transitionEvent crypto (.local_ d ctx l)) qy
      (by rw [hb, hjc]) hbp (fun h => by subst h; rfl)
      (fun cr src msg ps h => by subst h; exact ⟨_, rfl⟩) hno hx hj)
    ?_ (hun_of hq (viewChangeLocalized_of hq hmore.params) ctx jctx hk)
    (hchkE_of hq hmore.params ctx jctx hk) (htm_of hmore.clocks hn)
    (hpriv_of pcall0 codec hmore.params d) (hrecC_of pcall0 codec st d)
    (by rw [hbp]; exact hcc)
    (by rw [hbp]; exact viewChangeCorr_of ctx.toReads hq hlive hmore.params)
    (by rw [hbp]; exact (PrecommitCorr.viewChangeStep_newViewReceive ctx.toReads
          hq hlive hmore.params))
    (PrecommitCorr.precommitLinks_of (viewChecksVoted hq hlive) hlive)
  intro w h
  rw [hb] at h
  exact hsee_of pcall0 crypto codec qy ctx d l jctx hjc w h

end RefNodeLinks

end ChainRestriction
