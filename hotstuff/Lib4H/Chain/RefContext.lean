import Lib4H.Chain.RefProof
import Lib4H.Chain.RefQuery
import Lib4H.Chain.ProofStep

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace RefContext

def HeldUnseal {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) (r : ChainAPI.Reads)
    (w : View) : Prop :=
  ∀ id n, HonestNode st.nodes id n → (viewNode n w).vproof.isSome = true →
    (AbstractChain.unsealAt (interpretPrivateCall pcall0 codec)
      (interpretPrivate st) r w (viewNode n w).vproof.get!.1 ()).isSome = true

def EntryChecked {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) : Prop :=
  ∀ id n w, HonestNode st.nodes id n → (viewNode n w).eproof.isSome = true →
    privateCheckEntry pcall0 codec (interpretPrivate st) w
      (viewNode n w).eproof.get! = true

def PayloadChecked {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) : Prop :=
  ∀ id n w e, HonestNode st.nodes id n → st.extra w = some e →
    (viewNode n w).vcsent = true ∧ (viewNode n w).payload.isSome = true →
    AbstractHotStuffView.checkCertificate
      (AbstractHotStuffView.anyCertx (pcallAt pcall0 codec w))
      (earlierAt pcall0 codec (interpretPrivate st) w) w e.priv
      (viewNode n w).payload.get!.1 = some (viewNode n w).payload.get!.2

def SendUnseals {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) (r : ChainAPI.Reads)
    (w : View) : Prop :=
  ∀ e, st.extra w = some e →
    AbstractHotStuffView.ValidContextExtra e
      (AbstractChain.unsealAt (interpretPrivateCall pcall0 codec)
        (interpretPrivate st) r w)

structure ViewClauses {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) (r : ChainAPI.Reads)
    (w : View) : Prop where
  held : HeldUnseal pcall0 codec st r w
  entry : EntryChecked pcall0 codec st
  payload : PayloadChecked pcall0 codec st
  send : SendUnseals pcall0 codec st r w

def ProposalOk {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) (w : View)
    (pay : ViewProof) (rq : ViewProof) : Prop :=
  ∃ p, HotStuffBlock.decodeProposal pay = some p ∧
    AbstractChain.extendsHighQC w p.block p.highQC = true ∧
    p.block.request = some rq ∧
    privateCheckEntry pcall0 codec (interpretPrivate st) w p.entry = true ∧
    AbstractChain.parentOkAt (interpretPrivateCall pcall0 codec)
      (interpretPrivate st) p.block p.highQC = true

theorem unseal_some_of {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) (r : ChainAPI.Reads)
    (w : View) (pay : ViewProof) (rq : ViewProof)
    (h : ProposalOk pcall0 codec st w pay rq)
    (hr : (r.checkRequest rq ()).isSome = true) :
    (AbstractChain.unsealAt (interpretPrivateCall pcall0 codec)
      (interpretPrivate st) r w pay ()).isSome = true := by
  obtain ⟨p, hd, hx, hq, he, hp⟩ := h
  simp only [AbstractChain.unsealAt, hd, hx, Bool.not_true, Bool.false_eq_true,
    ite_false]
  have he' : (interpretPrivateCall pcall0 codec).checkEntry (interpretPrivate st)
      w p.entry = true := he
  have hr' : (RuntimeLibrary.futureOptionBool (r.checkRequest rq)).force () =
      true := hr
  split
  · rename_i hq'; rw [hq] at hq'; cases hq'
  · rename_i rq' hq'
    rw [hq] at hq'; cases hq'
    show (if _ then _ else _ : Option _).isSome = true
    simp [he', hr', hp]

def ProgClauses {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) (q : Query)
    (r : ChainAPI.Reads) (w : View) : Prop :=
  ∀ e, st.extra w = some e →
    AbstractHotStuffView.ValidContextNodes (pcallAt pcall0 codec w) e.priv
      (ProofBuilder.nodesOverNat st.nodes w)
      (ChainImplementation.viewReads r q w) e.params.view ∧
    AbstractHotStuffView.ValidContextExtra e
      (ChainImplementation.unsealProposal r q w)

theorem present_of_honest_overNat {P : Type} (st : State P) (w : View)
    (d : NodeID) (x : AbstractHotStuffView.Node)
    (h : HonestNode (ProofBuilder.nodesOverNat st.nodes w) d x) :
    d < st.nodes.length ∧ st.nodes[d]!.isSome = true := by
  simp only [HonestNode, ProofBuilder.nodesOverNat, Dafny.Seq.gen,
    List.getElem?_ofFn] at h
  by_cases hd : d < st.nodes.length
  · refine ⟨hd, ?_⟩
    rw [getElem!_pos st.nodes d hd]
    simp only [hd] at h
    rcases hn : st.nodes[d] with _ | m
    · simp only [Fin.getElem_fin, hn] at h
      simp at h
    · rfl
  · simp [hd] at h

theorem unsealProposal_decodes (r : ChainAPI.Reads)
    (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query) (w : View)
    (pay : ViewProof)
    (h : (ChainImplementation.unsealProposal r qy w pay ()).isSome = true) :
    (HotStuffBlock.decodeProposal pay).isSome = true := by
  unfold ChainImplementation.unsealProposal at h
  cases hd : HotStuffBlock.decodeProposal pay with
  | none => simp [hd, RuntimeLibrary.futureNone] at h
  | some p => rfl

theorem viewInterrupt_decodes (c : ChainAPI.Context) (w : View)
    (val : ViewValue) (pay : ViewProof) (oc : Option ValueCertificate)
    (h : ChainImplementation.viewInterrupt c w () = .propose val pay oc) :
    (HotStuffBlock.decodeProposal pay).isSome = true := by
  unfold ChainImplementation.viewInterrupt at h
  split at h
  · split at h
    · cases h; simp [HotStuffBlock.decodeProposal_encodeProposal]
    · cases h
  · split at h <;> cases h
  · cases h

theorem context_of_prog {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (hstep : ∀ (st : State P)
      (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
      (q : Query) (d : NodeID) (c : ChainAPI.Context)
      (l : EnumeratedNetwork.LocalTransition Nonce),
      tr.base = .local_ d c l →
      d < st.nodes.length → st.nodes[d]!.isSome = true →
      ChainEdgeInvar pcall0 codec st →
      (cVx M P Nonce).Qyp crypto codec pcall0 st d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q →
      aCond crypto codec pcall0
        (ProofBuilder.semiInterpretStateExtra codec
          (refinement pcall0 params crypto).refst
          (refinement pcall0 params crypto).refn st)
        { base := tr.base,
          abs := (refinement pcall0 params crypto).reftr crypto codec st tr
            (some q) } →
      ∀ w, ProgClauses pcall0 codec st q c.toReads w) :
    ProofBuilder.TransparentSemiReducedConditionsContext crypto codec
      (cVx M P Nonce).ctx0 ChainImplementation.context
      (refinement pcall0 params crypto).Invar
      (refinement pcall0 params crypto).refst
      (refinement pcall0 params crypto).refn
      (refinement pcall0 params crypto).reftr
      ((cVx M P Nonce).Qyp crypto codec pcall0)
      (cCond crypto codec pcall0)
      (aCond crypto codec pcall0) := by
  intro st tr qy
  dsimp only [ProofBuilder.TransparentSemiReducedConditionsContextAt]
  rintro ⟨hI, hqv, hA⟩
  dsimp only [cCond, childContextStep, ProofBuilder.treeOverNatContextStep,
    AbstractHotStuffView.contextStep, ProofBuilder.ContextStepAt,
    ProofBuilder.TreeOverNatContextStepAt]
  intro w hm
  unfold AbstractHotStuffView.ContextStep
  rcases htb : (JoinNetwork.transitionAt codec
      { base := ProofBuilder.wrapTransition crypto codec
          { iter := [], kctx := ProofBuilder.overNatContext0 (viewSpec M P Nonce).vx }
          st (ProofBuilder.restrictTransition ChainImplementation.context crypto
            codec (cVx M P Nonce).ctx0 qy tr.base),
        abs := tr.abs } w).base with g | ⟨d', c', l'⟩
  · exact trivial
  rintro ⟨x, hx⟩
  have hpres := present_of_honest_overNat st w d' x hx
  obtain ⟨c0, l0, hw⟩ := ProofStep.baseTransitionAt_dest codec _ w d' c' l' htb
  obtain ⟨c1, l1, hr⟩ := ProofStep.wrap_dest crypto codec _ st _ d' c0 l0 hw
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · rw [hb] at hr; simp [ProofBuilder.restrictTransition] at hr
  rw [hb] at hr hqv hA
  have hdd : d = d' := by
    simp only [ProofBuilder.restrictTransition] at hr
    exact (EnumeratedNetwork.Transition.local_.injEq _ _ _ _ _ _ ▸ hr).1
  subst hdd
  obtain ⟨q, rfl⟩ : ∃ q, qy = some q :=
    Option.isSome_iff_exists.mp (hqv.1.mp hpres)
  have hq := hqv.2 q rfl
  have hres : ProofBuilder.restrictTransition ChainImplementation.context crypto
      codec (cVx M P Nonce).ctx0 (some q) (.local_ d c l) =
      .local_ d (ChainImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto (.local_ d c l)) q c) l := rfl
  rw [hb, hres] at htb
  have hs : (st.nodes[d]'hpres.1).isSome = true := by
    rw [← getElem!_pos st.nodes d hpres.1]; exact hpres.2
  rw [ProofStep.wrap_local crypto codec _ st d _ l hpres.1 hs] at htb
  have hc := ProofStep.baseTransitionAt_ctx codec d _ l w d c' l' htb
  rw [ProofStep.context_kctx] at hc
  subst hc
  obtain ⟨e, he⟩ : ∃ e, st.extra w = some e := Option.isSome_iff_exists.mp hm
  have hget : Dafny.IMap.get st.extra w hm = e := by
    have := Dafny.IMap.get_eq st.extra w hm; rw [he] at this; cases this; rfl
  have hcl := hstep st tr q d c l hb hpres.1 hpres.2 hI (by rw [hb]; exact hq)
    (by rw [hb]; exact hA) w e he
  simp only [hget]
  refine ⟨hcl.1, hcl.2, fun pay hpay => unsealProposal_decodes _ _ _ pay hpay,
    fun val pay oc hpay => viewInterrupt_decodes _ _ val pay oc hpay⟩

def HeldProposalOk {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) (r : ChainAPI.Reads)
    (w : View) : Prop :=
  ∀ id n, HonestNode st.nodes id n → (viewNode n w).vproof.isSome = true →
    ∃ rq, ProposalOk pcall0 codec st w (viewNode n w).vproof.get!.1 rq ∧
      (r.checkRequest rq ()).isSome = true

theorem heldUnseal_of {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) (r : ChainAPI.Reads)
    (w : View) (h : HeldProposalOk pcall0 codec st r w) :
    HeldUnseal pcall0 codec st r w := by
  intro id n hn hv
  obtain ⟨rq, hp, hr⟩ := h id n hn hv
  exact unseal_some_of pcall0 codec st r w _ rq hp hr

theorem viewCtx_of_clauses {M P Nonce : Type} {pcall0 : PrePrivateCall M P}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (View × M)}
    {st : State P} {id : NodeID} {evt : Event} {q : Query}
    (h : ChildQueryValid pcall0 crypto codec st id evt q)
    (hl : ViewChangeLocalized pcall0 codec st q) (hlive : LiveViews st)
    (hvp : ViewParams st) (r : ChainAPI.Reads) (w : View)
    (hc : ViewClauses pcall0 codec st r w) :
    ProgClauses pcall0 codec st q r w := by
  intro e he
  rw [nodesOverNat_eq hlive, hvp w e he]
  refine ⟨?_, ?_⟩
  · intro id' x hx
    obtain ⟨n, hn, rfl⟩ := honest_map hx
    refine ⟨?_, ?_, ?_⟩
    · intro hv
      have := hc.held id' n hn hv
      rw [unseal_eq h hl r w] at this
      exact this
    · intro hE
      exact (checkEntry_agrees h hl w _).trans (hc.entry id' n w hn hE)
    · intro hP
      have := hc.payload id' n w e hn he hP
      rw [earlier_eq h w] at this
      exact this
  · have := hc.send e he
    rw [unseal_eq h hl r w] at this
    exact this

theorem context_of_clauses {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (hstep : ∀ (st : State P)
      (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
      (q : Query) (d : NodeID) (c : ChainAPI.Context)
      (l : EnumeratedNetwork.LocalTransition Nonce),
      tr.base = .local_ d c l →
      d < st.nodes.length → st.nodes[d]!.isSome = true →
      ChainEdgeInvar pcall0 codec st →
      (cVx M P Nonce).Qyp crypto codec pcall0 st d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q →
      aCond crypto codec pcall0
        (ProofBuilder.semiInterpretStateExtra codec
          (refinement pcall0 params crypto).refst
          (refinement pcall0 params crypto).refn st)
        { base := tr.base,
          abs := (refinement pcall0 params crypto).reftr crypto codec st tr
            (some q) } →
      ViewChangeLocalized pcall0 codec st q ∧ ViewParams st ∧
      ∀ w, ViewClauses pcall0 codec st c.toReads w) :
    ProofBuilder.TransparentSemiReducedConditionsContext crypto codec
      (cVx M P Nonce).ctx0 ChainImplementation.context
      (refinement pcall0 params crypto).Invar
      (refinement pcall0 params crypto).refst
      (refinement pcall0 params crypto).refn
      (refinement pcall0 params crypto).reftr
      ((cVx M P Nonce).Qyp crypto codec pcall0)
      (cCond crypto codec pcall0)
      (aCond crypto codec pcall0) :=
  context_of_prog pcall0 params crypto codec
    (fun st tr q d c l hb hd hs hI hq hA w => by
      obtain ⟨hl, hvp, hcl⟩ := hstep st tr q d c l hb hd hs hI hq hA
      exact viewCtx_of_clauses (id := d) hq hl hI.2.2.2.1 hvp c.toReads w
        (hcl w))

end RefContext

end ChainRestriction
