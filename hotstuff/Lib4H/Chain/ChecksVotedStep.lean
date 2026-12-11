import Lib4H.Chain.EdgeStepAll

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace ChecksVotedStep

open EdgeStepAll

section Step

variable {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)

def NewChecksVoted : Prop :=
  ∀ w e e', st.extra w = some e → joinExtra pcall0 crypto codec st tr w = some e' →
    let pc := pcallAt pcall0 codec w
    let ns' := viewNodes (joinNodes pcall0 crypto codec st tr) w
    (∀ c, (pc.pcertx e.priv c).isSome = false → (pc.pcertx e'.priv c).isSome = true →
      AbstractHotStuffView.computePrepareSend ns' = pc.pcertx e'.priv c) ∧
    (∀ c, (pc.pccertx e.priv c).isSome = false →
      (pc.pccertx e'.priv c).isSome = true →
      AbstractHotStuffView.computePrecommitSend ns' = pc.pccertx e'.priv c) ∧
    (∀ c, (pc.ccertx e.priv c).isSome = false → (pc.ccertx e'.priv c).isSome = true →
      AbstractHotStuffView.computeCommitSend ns' = pc.ccertx e'.priv c)

def PrecommitSendStable : Prop :=
  ∀ w v, AbstractHotStuffView.computePrecommitSend (viewNodes st.nodes w) = some v →
    AbstractHotStuffView.computePrecommitSend
      (viewNodes (joinNodes pcall0 crypto codec st tr) w) = some v

def CommitSendStable : Prop :=
  ∀ w v, AbstractHotStuffView.computeCommitSend (viewNodes st.nodes w) = some v →
    AbstractHotStuffView.computeCommitSend
      (viewNodes (joinNodes pcall0 crypto codec st tr) w) = some v

theorem checks_mono (w : View) (e e' : AbstractHotStuffView.ExtraState P)
    (he : st.extra w = some e)
    (he' : joinExtra pcall0 crypto codec st tr w = some e') :
    let pc := pcallAt pcall0 codec w
    (∀ c, (pc.pcertx e.priv c).isSome = true → pc.pcertx e'.priv c = pc.pcertx e.priv c) ∧
    (∀ c, (pc.pccertx e.priv c).isSome = true →
      pc.pccertx e'.priv c = pc.pccertx e.priv c) ∧
    (∀ c, (pc.ccertx e.priv c).isSome = true → pc.ccertx e'.priv c = pc.ccertx e.priv c) := by
  rcases joinExtra_priv pcall0 crypto codec st tr w e e' he he' with hp | hm
  · rw [hp]; exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · obtain ⟨h1, h2, h3, -⟩ := hm
    exact ⟨fun c h => (h1 c h).symm, fun c h => (h2 c h).symm, fun c h => (h3 c h).symm⟩

theorem prepareSend_next (hlive : LiveViews st) (w : View) (v : ViewValue)
    (h : AbstractHotStuffView.computePrepareSend (viewNodes st.nodes w) = some v) :
    AbstractHotStuffView.computePrepareSend
      (viewNodes (joinNodes pcall0 crypto codec st tr) w) = some v :=
  computePrepareSend_stable st.nodes (joinNodes pcall0 crypto codec st tr) w v
    (joinNodes_honest pcall0 crypto codec st tr)
    (joinNodes_length pcall0 crypto codec st tr)
    (fun i hi hi' hp => joinNodes_prepareVoters pcall0 crypto codec st tr w
      (hlive w).1 v i hi hi' hp) h

theorem viewChecksVoted_next (hlive : LiveViews st)
    (hvc : ViewChecksVoted pcall0 codec st)
    (hnew : NewChecksVoted pcall0 crypto codec st tr)
    (hpc : PrecommitSendStable pcall0 crypto codec st tr)
    (hcc : CommitSendStable pcall0 crypto codec st tr) :
    ViewChecksVoted pcall0 codec (st1 pcall0 crypto codec st tr) := by
  intro w e' he'
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (hlive w).1
  have he'' : joinExtra pcall0 crypto codec st tr w = some e' := he'
  obtain ⟨m1, m2, m3⟩ := checks_mono pcall0 crypto codec st tr w e e' he he''
  obtain ⟨n1, n2, n3⟩ := hnew w e e' he he''
  obtain ⟨v1, v2, v3⟩ := hvc w e he
  refine ⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_⟩
  · by_cases ho : ((pcallAt pcall0 codec w).pcertx e.priv c).isSome = true
    · rw [m1 c ho]
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ho
      have h0 := v1 c ho
      rw [hv] at h0 ⊢
      exact prepareSend_next pcall0 crypto codec st tr hlive w v h0
    · exact n1 c (by simpa using ho) hc
  · by_cases ho : ((pcallAt pcall0 codec w).pccertx e.priv c).isSome = true
    · rw [m2 c ho]
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ho
      have h0 := v2 c ho
      rw [hv] at h0 ⊢
      exact hpc w v h0
    · exact n2 c (by simpa using ho) hc
  · by_cases ho : ((pcallAt pcall0 codec w).ccertx e.priv c).isSome = true
    · rw [m3 c ho]
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ho
      have h0 := v3 c ho
      rw [hv] at h0 ⊢
      exact hcc w v h0
    · exact n3 c (by simpa using ho) hc

end Step

theorem coreInvar_next' {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (tickOk : State P → Prop) (st : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)
    (ctx0 : JoinProgram.MapContext View HotStuffViewAPI.Context) (qy : Query)
    (pb : EnumeratedNetwork.Transition ChainAPI.Context Nonce)
    (htr : tr.base = ProofBuilder.restrictTransition ChainImplementation.context
      crypto codec ctx0 (some qy) pb)
    (stA : AbstractChain.State (Private P))
    (hAn : stA.nodes = st.nodes.map (Option.map interpretNode))
    (hAe : stA.extra = interpretExtra st)
    (trA : AbstractChain.Transition (Private P) Nonce) (htrA : trA.base = pb)
    (hctx : AbstractChain.ContextStep crypto (interpretPrivateCall pcall0 codec)
      stA trA)
    (id0 : NodeID)
    (hqv : ChildQueryValid pcall0 crypto codec st id0
      (EnumeratedNetwork.transitionEvent crypto pb) qy)
    (hid0 : ∀ dest ctx l, pb = .local_ dest ctx l → id0 = dest)
    (hinv : CoreInvar pcall0 codec st) (hpv : ViewParams st)
    (hnew : NewChecksVoted pcall0 crypto codec st tr)
    (hpc : PrecommitSendStable pcall0 crypto codec st tr)
    (hcc : CommitSendStable pcall0 crypto codec st tr) :
    CoreInvar pcall0 codec (ProofBuilder.next tickOk
      (ProofBuilder.treeOverNatVertexExtra
        (AbstractHotStuffView.spec (Private := P) (Message := M)
          (Nonce := Nonce)) crypto codec pcall0)
      (ProofBuilder.treeOverNatVertexNode
        (AbstractHotStuffView.spec (Private := P) (Message := M)
          (Nonce := Nonce)) crypto codec pcall0) st tr) := by
  refine coreInvar_next pcall0 crypto codec tickOk st tr ctx0 qy pb htr stA hAn
    hAe trA htrA hctx id0 hqv hid0 hinv hpv ?_
  obtain ⟨-, -, -, hlive, -⟩ := id hinv
  have hvc := viewChecksVoted hqv hlive
  rcases joinNext_cases pcall0 crypto codec tickOk st _ tr rfl with
    hs | ⟨hext, hnodes⟩
  · rw [hs]; exact hvc
  have hnodes' : (ProofBuilder.next tickOk
      (ProofBuilder.treeOverNatVertexExtra
        (AbstractHotStuffView.spec (Private := P) (Message := M)
          (Nonce := Nonce)) crypto codec pcall0)
      (ProofBuilder.treeOverNatVertexNode
        (AbstractHotStuffView.spec (Private := P) (Message := M)
          (Nonce := Nonce)) crypto codec pcall0) st tr).nodes =
      joinNodes pcall0 crypto codec st tr := by
    cases hpb : pb with
    | global g =>
      rw [hpb] at htr
      rcases hnodes with hn | hn
      · rw [hn]
        exact (joinNodes_global pcall0 crypto codec st tr hlive g htr).symm
      · exact hn
    | local_ d c l =>
      rw [hpb] at htr
      unfold ProofBuilder.next
      rw [htr]
      simp only [ProofBuilder.restrictTransition, reduceCtorEq, false_and,
        ite_false]
  exact viewChecksVoted_congr pcall0 codec (st1 pcall0 crypto codec st tr) _
    hext.symm hnodes'.symm
    (viewChecksVoted_next pcall0 crypto codec st tr hlive hvc hnew hpc hcc)

end ChecksVotedStep

end ChainRestriction
