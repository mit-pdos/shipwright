import Lib4H.Chain.RefQuery
import Lib4H.Chain.CommitVoteStep

open Runtime (NodeID Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

theorem context_kctx {M : Type} (codec : Codec.Bytes (View × M)) (evt : Event)
    (qy : Query) (ctx : ChainAPI.Context) (w : View) :
    (ChainImplementation.context codec evt qy ctx).kctx w =
      { ChainImplementation.viewReads ctx.toReads qy w with
        interrupt := ChainImplementation.viewInterrupt ctx w } := by
  unfold ChainImplementation.context
  cases evt with
  | message emsg sigs =>
    simp only
    split <;> rfl
  | _ => rfl

theorem certEntersCorr_chain {M P Nonce : Type} {pcall0 : PrePrivateCall M P}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (View × M)}
    {st : State P} {qy : Query}
    (base : EnumeratedNetwork.Transition
      (JoinProgram.MapContext View HotStuffViewAPI.Context) Nonce)
    {id : NodeID} {n : Node} (ctx : ChainAPI.Context)
    (h : ChildQueryValid pcall0 crypto codec st id
      (EnumeratedNetwork.transitionEvent crypto base) qy)
    (hlive : LiveViews st) (hpv : ViewParams st)
    (hv : VotesInvar pcall0 codec st) (hnc : NodeCertsChecked pcall0 codec st)
    (hdec : ∀ id n, HonestNode st.nodes id n → ∀ w, ProofDecodes (viewNode n w))
    (hn : HonestNode st.nodes id n)
    (hctx : ∀ dest jctx l, base = .local_ dest jctx l →
      jctx = ChainImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto base) qy ctx) :
    CertEntersCorr pcall0 crypto codec st base id n
      (ChainEntersNext pcall0 codec st ctx.toReads n id
        (EnumeratedNetwork.transitionEvent crypto base)) := by
  intro w x e jctx created src msg presigs hx he hb hent
  have hl := viewChangeLocalized_of h hpv
  have hjc := hctx id jctx _ hb
  generalize hevt : EnumeratedNetwork.transitionEvent crypto base = evt at *
  have hevt' : evt = .message msg
      (EnumeratedNetwork.signMessages crypto presigs src) := by
    rw [← hevt, hb]; rfl
  subst hjc
  rw [context_kctx]
  have hxv : x = viewNode n w := by simp [viewNode, hx]
  subst hxv
  have hjs : joinViewState st e w = stAt st w e := rfl
  rw [hjs]
  rcases hent with hc | hvc
  ·
    left
    have hmw : (codec.dec msg).map (·.1) = some w := by
      obtain ⟨-, -, ⟨qc, hcc, -⟩, -⟩ := hc
      rw [hevt'] at hcc
      simp only [AbstractChain.commitCert] at hcc
      by_contra hne
      rw [if_neg (by simpa [interpretPrivateCall] using hne)] at hcc
      cases hcc
    have := (commitCorr_of h hlive hpv hv hnc hdec n hn msg _ w e ctx.toReads
      hevt' hmw he).mp hc
    rw [unseal_eq h hl] at this
    exact this
  ·
    right
    rw [hevt'] at hvc ⊢
    obtain ⟨-, hstep⟩ := hvc
    rw [unseal_eq h hl] at hstep
    change privateViewChange pcall0 codec w
      (ChainImplementation.unsealProposal ctx.toReads qy w) (interpretPrivate st)
      id msg _ = true at hstep
    unfold privateViewChange at hstep
    have he' : (interpretPrivate st).extra w = some e := he
    rw [he'] at hstep
    simp only [decide_eq_true_eq] at hstep
    obtain ⟨n', hn', hnv⟩ := hstep
    rw [entryFuture_eq h hl, earlier_eq h] at hnv
    have := HonestNode.unique hn hn'
    subst this
    exact (newViewReceive_congr (JoinProgram.codecAt codec w)
      (pcallAt pcall0 codec w)
      (AbstractHotStuffView.proxy (viewState (interpretPrivate st) w e)
        (viewNode n w))
      (AbstractHotStuffView.proxy (stAt st w e) (viewNode n w)) id
      (.message msg _) (ChainImplementation.unsealProposal ctx.toReads qy w)
      (ChainImplementation.checkEntry qy w)
      (ChainImplementation.checkEarlier qy w) rfl rfl
      (by simp only [AbstractHotStuffView.proxy, AbstractHotStuffView.summarize,
            stAt, viewState, interpretPrivate, nodesOverNat_eq hlive w]
          exact decide_eq_decide.mpr Iff.rfl)
      (by simp only [AbstractHotStuffView.proxy, AbstractHotStuffView.summarize,
            stAt, viewState, interpretPrivate, nodesOverNat_eq hlive w]
          exact decide_eq_decide.mpr Iff.rfl)).mp hnv

end ChainRestriction
