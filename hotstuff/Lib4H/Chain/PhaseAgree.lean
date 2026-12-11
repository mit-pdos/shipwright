import Lib4H.Chain.RefExtraFull

open Runtime (NodeID)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace PhaseAgree

def PhasesAgree {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ w priv c v v',
    (((pcallAt pcall0 codec w).pcertx priv c = some v ∧
      (pcallAt pcall0 codec w).pccertx priv c = some v') ∨
     ((pcallAt pcall0 codec w).pcertx priv c = some v ∧
      (pcallAt pcall0 codec w).ccertx priv c = some v') ∨
     ((pcallAt pcall0 codec w).pccertx priv c = some v ∧
      (pcallAt pcall0 codec w).ccertx priv c = some v')) → v = v'

theorem firstSome_stable (a b c a' b' c' : Option ViewValue) (v : ViewValue)
    (ha : a.isSome = true → a' = a) (hb : b.isSome = true → b' = b)
    (hc : c.isSome = true → c' = c)
    (hab : ∀ x y, a' = some x → b' = some y → x = y)
    (hac : ∀ x y, a' = some x → c' = some y → x = y)
    (hbc : ∀ x y, b' = some x → c' = some y → x = y)
    (h : AbstractHotStuffView.firstSome a b c = some v) :
    AbstractHotStuffView.firstSome a' b' c' = some v := by
  have hold : a' = some v ∨ b' = some v ∨ c' = some v := by
    unfold AbstractHotStuffView.firstSome at h
    cases a with
    | some x => cases h; exact Or.inl (ha rfl)
    | none =>
      cases b with
      | some x => cases h; exact Or.inr (Or.inl (hb rfl))
      | none =>
        have h0 : c = some v := h
        exact Or.inr (Or.inr (by rw [hc (by rw [h0]; rfl), h0]))
  unfold AbstractHotStuffView.firstSome
  cases ha' : a' with
  | some x =>
    rcases hold with h1 | h1 | h1
    · rw [ha'] at h1; exact h1
    · rw [hab x v ha' h1]
    · rw [hac x v ha' h1]
  | none =>
    rw [ha'] at hold
    cases hb' : b' with
    | some y =>
      rcases hold with h1 | h1 | h1
      · cases h1
      · rw [hb'] at h1; exact h1
      · rw [hbc y v hb' h1]
    | none =>
      rw [hb'] at hold
      rcases hold with h1 | h1 | h1
      · cases h1
      · cases h1
      · exact h1

theorem phase_stable' {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st st' : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)
    (hext : st'.extra = ProofBuilder.treeOverNatVertexExtra
      (AbstractHotStuffView.spec (Private := P) (Message := M) (Nonce := Nonce))
      crypto codec pcall0 st tr)
    (phase : AbstractHotStuffView.PrivateCall P → P → ValueCertificate →
      Option ViewValue)
    (hph : ∀ pc priv priv', AbstractHotStuffView.NextCheckCertificateValid pc
      priv priv' → ∀ c, (phase pc priv c).isSome = true →
        phase pc priv' c = phase pc priv c)
    (c : ValueCertificate)
    (h : (privateCheckPhase pcall0 codec phase (interpretPrivate st) c).isSome
      = true) :
    privateCheckPhase pcall0 codec phase (interpretPrivate st') c =
      privateCheckPhase pcall0 codec phase (interpretPrivate st) c := by
  simp only [privateCheckPhase, checkAt, interpretPrivate] at h ⊢
  rw [hext]
  cases he : st.extra c.view with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp
      (joinExtra_live pcall0 crypto codec st tr c.view (by simp [he]))
    rw [he']
    dsimp only at h ⊢
    rcases joinExtra_priv pcall0 crypto codec st tr c.view e e' he he' with
      hp | hp
    · rw [hp]
    · exact hph _ _ _ hp c h

theorem checkAny_stable' {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st st' : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)
    (hext : st'.extra = ProofBuilder.treeOverNatVertexExtra
      (AbstractHotStuffView.spec (Private := P) (Message := M) (Nonce := Nonce))
      crypto codec pcall0 st tr)
    (hagree : PhasesAgree pcall0 codec)
    (c : ValueCertificate) (val : ViewValue)
    (h : privateCheckAny pcall0 codec (interpretPrivate st) c = some val) :
    privateCheckAny pcall0 codec (interpretPrivate st') c = some val := by
  have hpc := phase_stable' pcall0 crypto codec st st' tr hext (·.pcertx)
    (fun _ _ _ hp c hc => (hp.1 c hc).symm) c
  have hpcc := phase_stable' pcall0 crypto codec st st' tr hext (·.pccertx)
    (fun _ _ _ hp c hc => (hp.2.1 c hc).symm) c
  have hcc := phase_stable' pcall0 crypto codec st st' tr hext (·.ccertx)
    (fun _ _ _ hp c hc => (hp.2.2.1 c hc).symm) c
  simp only [privateCheckAny, privateCheckPhase, checkAt, interpretPrivate]
    at h hpc hpcc hcc ⊢
  cases he : st.extra c.view with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h hpc hpcc hcc
    cases he' : st'.extra c.view with
    | none =>
      have := joinExtra_live pcall0 crypto codec st tr c.view (by simp [he])
      rw [← hext, he'] at this; cases this
    | some e' =>
      rw [he'] at hpc hpcc hcc
      dsimp only at h hpc hpcc hcc ⊢
      simp only [AbstractHotStuffView.anyCertx] at h ⊢
      exact firstSome_stable _ _ _ _ _ _ val hpc hpcc hcc
        (fun x y hx hy => hagree _ _ _ x y (Or.inl ⟨hx, hy⟩))
        (fun x y hx hy => hagree _ _ _ x y (Or.inr (Or.inl ⟨hx, hy⟩)))
        (fun x y hx hy => hagree _ _ _ x y (Or.inr (Or.inr ⟨hx, hy⟩))) h

section Join

open RefExtraFull

variable {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P) (ctr : RefStep.ChildTr M P Nonce)
    (tr : RefStep.ParentTr P Nonce)

theorem checkMonotonic_join' (hrefl : VcertxRefl pcall0 codec)
    (hpay : VcertxPayloadChecked pcall0 codec st)
    (hagree : PhasesAgree pcall0 codec) :
    AbstractChain.CheckMonotonic (interpretPrivateCall pcall0 codec)
      (interpretPrivate st)
      (interpretPrivate (post pcall0 crypto codec st ctr)) := by
  have hany : ∀ c v, privateCheckAny pcall0 codec (interpretPrivate st) c =
      some v → privateCheckAny pcall0 codec
        (interpretPrivate (post pcall0 crypto codec st ctr)) c = some v :=
    fun c v h => checkAny_stable' pcall0 crypto codec st
      (post pcall0 crypto codec st ctr) ctr rfl hagree c v h
  have hpc := phase_stable pcall0 crypto codec st ctr (·.pcertx)
    (fun _ _ _ hp c hc => (hp.1 c hc).symm)
  have hpcc := phase_stable pcall0 crypto codec st ctr (·.pccertx)
    (fun _ _ _ hp c hc => (hp.2.1 c hc).symm)
  have hcc := phase_stable pcall0 crypto codec st ctr (·.ccertx)
    (fun _ _ _ hp c hc => (hp.2.2.1 c hc).symm)
  have hhq := highQC_stable pcall0 crypto codec st ctr hrefl hpay hany
  refine ⟨?_, hpc, hpcc, hcc, ?_, hhq⟩
  · intro c hc
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hc
    have hv' : privateCheckAny pcall0 codec (interpretPrivate st) c = some v := hv
    show privateCheckAny pcall0 codec _ c = privateCheckAny pcall0 codec _ c
    rw [hv']; exact hany c v hv'
  · intro w p h
    show privateCheckEntry pcall0 codec _ w p = true
    have h' : privateCheckEntry pcall0 codec (interpretPrivate st) w p = true := h
    unfold privateCheckEntry at h' ⊢
    split at h'
    · cases h'
    · exact h'
    · rename_i vc _
      simp only [Bool.and_eq_true] at h' ⊢
      exact ⟨h'.1, by rw [hhq _ _ h'.2]; exact h'.2⟩
    · rename_i c _
      simp only [Bool.and_eq_true] at h' ⊢
      exact ⟨h'.1, by rw [hcc c h'.2]; exact h'.2⟩

theorem extraStepOk_join'
    {d : NodeID} {ctx : ChainAPI.Context} {cctx : ChainRestriction.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : tr.base = .local_ d ctx l) (hcb : ctr.base = .local_ d cctx l)
    {nd : AbstractChain.Node} (hh : HonestNode (RefStep.ast st).nodes d nd)
    (hlive : LiveViews st)
    (hinv' : EdgeInvar pcall0 codec (post pcall0 crypto codec st ctr))
    (hrefl : VcertxRefl pcall0 codec)
    (hpay : VcertxPayloadChecked pcall0 codec st)
    (hagree : PhasesAgree pcall0 codec)
    (hreq : ∀ w b rq, interpretCertified st w = none →
      interpretCertified (post pcall0 crypto codec st ctr) w = some b →
      b.request = some rq → (ctx.toReads.checkRequest rq ()).isSome = true)
    (hvoted : AbstractChain.CertifyVotedOk (interpretPrivateCall pcall0 codec) crypto
      (RefStep.ast st)
      (RefExtra.absTr pcall0 crypto codec st (post pcall0 crypto codec st ctr) tr)
      (interpretCertified (post pcall0 crypto codec st ctr)))
    (hsendEq : ∀ w, (interpretExtra (post pcall0 crypto codec st ctr)).send w =
      AbstractChain.nextSend (interpretPrivateCall pcall0 codec) crypto (RefStep.ast st)
        (RefExtra.absTr pcall0 crypto codec st
          (post pcall0 crypto codec st ctr) tr) w)
    (hps' : ∀ u, interpretPrecommitted (post pcall0 crypto codec st ctr) u = true →
      AbstractChain.SendCertified (interpretExtra (post pcall0 crypto codec st ctr)).send
        (interpretCertified (post pcall0 crypto codec st ctr)) u)
    (hkp' : ∀ u, interpretCommitted (post pcall0 crypto codec st ctr) u = true →
      interpretPrecommitted (post pcall0 crypto codec st ctr) u = true)
    (hpv' : ∀ u, RefExtra.wm pcall0 crypto codec st
        (post pcall0 crypto codec st ctr) tr = some u →
      interpretPrecommitted (post pcall0 crypto codec st ctr) u = true →
      AbstractChain.PrecommitVotersOk (ProofBuilder.nextNodes
        (AbstractChain.nextNode (interpretPrivateCall pcall0 codec) crypto)
        (RefStep.ast st)
        (RefExtra.absTr pcall0 crypto codec st (post pcall0 crypto codec st ctr) tr)) u) :
    RefStep.ExtraStepOk pcall0 crypto codec st
      (post pcall0 crypto codec st ctr) tr := by
  have hloc : ∀ u, RefExtra.wm pcall0 crypto codec st
      (post pcall0 crypto codec st ctr) tr ≠ some u →
      interpretPrecommitted (post pcall0 crypto codec st ctr) u =
        interpretPrecommitted st u ∧
      interpretCommitted (post pcall0 crypto codec st ctr) u =
        interpretCommitted st u := by
    intro u hu
    apply votes_local pcall0 crypto codec st ctr hlive u
    apply transitionAt_not_message codec ctr u
    intro d' c' cr src msg ps kmsg hc hd hk
    rw [hcb] at hc
    simp only [EnumeratedNetwork.Transition.local_.injEq] at hc
    obtain ⟨-, -, rfl⟩ := hc
    apply hu
    rw [wm_message pcall0 crypto codec st tr _ hb, hd, ← hk]
    rfl
  have hmaps : RefExtra.MapsStep pcall0 crypto codec st
      (post pcall0 crypto codec st ctr) tr :=
    { certStable := certStable pcall0 crypto codec st ctr hlive
      precStable := precStable pcall0 crypto codec st ctr hlive
      precLocal := fun u hu => (hloc u hu).1
      commStable := commStable pcall0 crypto codec st ctr hlive
      commLocal := fun u hu => (hloc u hu).2 }
  refine RefExtra.extraStepOk_of pcall0 crypto codec st _ tr hb hh hmaps hinv'.1
    hreq hvoted (checkMonotonic_join' pcall0 crypto codec st ctr hrefl hpay
      hagree) (params_join pcall0 crypto codec st ctr hlive) hsendEq hps' hkp' hpv'

end Join

end PhaseAgree

end ChainRestriction
