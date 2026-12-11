import Lib4H.Chain.RefStep

open Runtime (NodeID Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace RefExtra

open AbstractChain

section Core

variable {Pv Nonce : Type} (pcall : AbstractChain.PrivateCall Pv)
  (crypto : Cryptosystem Nonce) (st : AbstractChain.State Pv)
  (tr : AbstractChain.Transition Pv Nonce)

abbrev wmOf : Option View :=
  msgViewOf pcall (EnumeratedNetwork.transitionEvent crypto tr.base)

theorem nextExtra_precommitted_def (u : View) :
    (nextExtra pcall crypto st tr).precommitted u =
      (st.extra.precommitted u ||
        decide (wmOf pcall crypto tr = some u ∧ tr.abs.precommitted = true ∧
          ((nextExtra pcall crypto st tr).certified u).isSome = true ∧
          SendCertified (nextExtra pcall crypto st tr).send
            (nextExtra pcall crypto st tr).certified u ∧
          PrecommitVotersOk (ProofBuilder.nextNodes (nextNode pcall crypto) st tr) u))
    := rfl

theorem nextExtra_committed_def (u : View) :
    (nextExtra pcall crypto st tr).committed u =
      (st.extra.committed u ||
        decide (wmOf pcall crypto tr = some u ∧ tr.abs.committed = true ∧
          CommitOk (nextExtra pcall crypto st tr).certified u ∧
          (nextExtra pcall crypto st tr).precommitted u = true)) := rfl

theorem nextExtra_priv :
    (nextExtra pcall crypto st tr).priv =
      if CheckMonotonic pcall st.extra.priv tr.abs.priv then tr.abs.priv
      else st.extra.priv := rfl

theorem nextExtra_send (w : View) :
    (nextExtra pcall crypto st tr).send w = nextSend pcall crypto st tr w := rfl

theorem nextExtra_params :
    (nextExtra pcall crypto st tr).params = st.extra.params := rfl

theorem nextExtra_committing (u : View) :
    (nextExtra pcall crypto st tr).committing u =
      tr.abs.committing u := rfl

theorem setAt_eq_of (c c' : View → Option Block) (w : View) (b : Block)
    (hw : c' w = some b) (hloc : ∀ u, u ≠ w → c' u = c u) :
    setAt c w b = c' := by
  funext u
  unfold setAt
  by_cases hu : u = w
  · subst hu; simp [hw]
  · simp [hu, hloc u hu]

theorem nextExtra_certified (c' : View → Option Block) (k' : View → Bool)
    (hcert : tr.abs.certify = fun u =>
      if st.extra.certified u = none then c' u else none)
    (hstab : ∀ u b, st.extra.certified u = some b → c' u = some b)
    (hkstab : ∀ u, st.extra.committed u = true → k' u = true)
    (hwf : ChainWellFormed c') (hce : CommitsExtended c' k')
    {d : NodeID} {ctx : ChainAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : tr.base = .local_ d ctx l)
    (hreq : ∀ u b rq, st.extra.certified u = none → c' u = some b →
      b.request = some rq → (ctx.toReads.checkRequest rq ()).isSome = true)
    (hvoted : CertifyVotedOk pcall crypto st tr c') :
    (nextExtra pcall crypto st tr).certified = c' := by
  have hadd : addCerts st.extra.certified tr.abs.certify = c' := by
    funext u
    rw [hcert]
    unfold addCerts
    cases hpre : st.extra.certified u with
    | some b0 => rw [hstab u b0 hpre]; rfl
    | none => simp [hpre]
  have hg : CertifyRequestsOk st.extra.certified tr ∧
      CertifyOk (addCerts st.extra.certified tr.abs.certify)
        st.extra.committed ∧
      CertifyVotedOk pcall crypto st tr
        (addCerts st.extra.certified tr.abs.certify) := by
    refine ⟨?_, ?_, by rw [hadd]; exact hvoted⟩
    · unfold CertifyRequestsOk
      rw [hb]
      intro u b rq hn hcb hrq
      rw [hcert] at hcb
      simp only [hn, ite_true] at hcb
      exact hreq u b rq hn hcb hrq
    · rw [hadd]
      exact ⟨hwf, fun v u b hv hle hb => hce v u b (hkstab v hv) hle hb⟩
  show (if _ then _ else _) = c'
  rw [if_pos hg, hadd]

theorem nextExtra_precommitted (c' : View → Option Block)
    (p' k' : View → Bool)
    (hc : (nextExtra pcall crypto st tr).certified = c')
    (hpc : tr.abs.precommitted = match wmOf pcall crypto tr with
      | some w => p' w | none => false)
    (hstab : ∀ u, st.extra.precommitted u = true → p' u = true)
    (hloc : ∀ u, wmOf pcall crypto tr ≠ some u →
      p' u = st.extra.precommitted u)
    (hmc : MajoritiesCertified c' p' k')
    (hps : ∀ u, p' u = true →
      SendCertified (nextExtra pcall crypto st tr).send c' u)
    (hpv : ∀ u, wmOf pcall crypto tr = some u → p' u = true →
      PrecommitVotersOk (ProofBuilder.nextNodes (nextNode pcall crypto) st tr) u) :
    (nextExtra pcall crypto st tr).precommitted = p' := by
  funext u
  rw [nextExtra_precommitted_def, hc, hpc]
  by_cases hw : wmOf pcall crypto tr = some u
  · rw [hw]
    cases hp : p' u with
    | true =>
      have := hmc u (Or.inl hp)
      have hs := hps u hp
      have hv := hpv u hw hp
      simp [this, hp, hs, hv]
    | false =>
      cases hpre : st.extra.precommitted u with
      | true => rw [hstab u hpre] at hp; cases hp
      | false => simp [hp]
  · rw [hloc u hw]
    simp [hw]

theorem nextExtra_committed (c' : View → Option Block) (p' k' : View → Bool)
    (hc : (nextExtra pcall crypto st tr).certified = c')
    (hkc : tr.abs.committed = match wmOf pcall crypto tr with
      | some w => k' w | none => false)
    (hstab : ∀ u, st.extra.committed u = true → k' u = true)
    (hloc : ∀ u, wmOf pcall crypto tr ≠ some u → k' u = st.extra.committed u)
    (hmc : MajoritiesCertified c' p' k') (hce : CommitsExtended c' k')
    (hp : (nextExtra pcall crypto st tr).precommitted = p')
    (hkp : ∀ u, k' u = true → p' u = true) :
    (nextExtra pcall crypto st tr).committed = k' := by
  funext u
  rw [nextExtra_committed_def, hc, hkc]
  by_cases hw : wmOf pcall crypto tr = some u
  · rw [hw]
    cases hk : k' u with
    | true =>
      have hok : CommitOk c' u :=
        ⟨hmc u (Or.inr hk), fun u' b hle hb => hce u u' b hk hle hb⟩
      have hpu : (nextExtra pcall crypto st tr).precommitted u = true := by
        rw [hp]; exact hkp u hk
      simp [hok, hk, hpu]
    | false =>
      cases hpre : st.extra.committed u with
      | true => rw [hstab u hpre] at hk; cases hk
      | false => simp [hk]
  · rw [hloc u hw]
    simp [hw]

end Core

section Interp

variable {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
  (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
  (st st' : State P) (tr : RefStep.ParentTr P Nonce)

noncomputable abbrev absTr : AbstractChain.Transition (Private P) Nonce :=
  { base := tr.base,
    abs := RefStep.interpretTransition pcall0 crypto codec st st' tr }

noncomputable abbrev wm : Option View :=
  wmOf (interpretPrivateCall pcall0 codec) crypto
    (absTr pcall0 crypto codec st st' tr)

theorem absTr_certify :
    (absTr pcall0 crypto codec st st' tr).abs.certify = fun u =>
      if interpretCertified st u = none then interpretCertified st' u
      else none := rfl

theorem absTr_precommitted :
    (absTr pcall0 crypto codec st st' tr).abs.precommitted =
      match wm pcall0 crypto codec st st' tr with
      | some w => interpretPrecommitted st' w | none => false := rfl

theorem absTr_committed :
    (absTr pcall0 crypto codec st st' tr).abs.committed =
      match wm pcall0 crypto codec st st' tr with
      | some w => interpretCommitted st' w | none => false := rfl

structure MapsStep : Prop where
  certStable : ∀ u b, interpretCertified st u = some b →
    interpretCertified st' u = some b
  precStable : ∀ u, interpretPrecommitted st u = true →
    interpretPrecommitted st' u = true
  precLocal : ∀ u, wm pcall0 crypto codec st st' tr ≠ some u →
    interpretPrecommitted st' u = interpretPrecommitted st u
  commStable : ∀ u, interpretCommitted st u = true →
    interpretCommitted st' u = true
  commLocal : ∀ u, wm pcall0 crypto codec st st' tr ≠ some u →
    interpretCommitted st' u = interpretCommitted st u

theorem nextBase_local {Pv : Type} (pcall : AbstractChain.PrivateCall Pv)
    (ast : AbstractChain.State Pv) (t : AbstractChain.Transition Pv Nonce)
    {d : NodeID} {ctx : ChainAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : t.base = .local_ d ctx l) {nd : AbstractChain.Node}
    (hh : HonestNode ast.nodes d nd) :
    nextBase pcall crypto ast t = nextExtra pcall crypto ast t := by
  unfold nextBase
  rw [hb]
  simp only
  unfold ifHonest
  have hd : d < ast.nodes.length := (List.getElem?_eq_some_iff.mp hh).1
  have hn : ast.nodes[d]? = some (some nd) := hh
  rw [List.getElem?_eq_getElem hd] at hn
  simp only [Option.some.injEq] at hn
  split
  · rfl
  · rename_i hne
    exact (hne nd hh).elim

theorem extraStepOk_of
    {d : NodeID} {ctx : ChainAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : tr.base = .local_ d ctx l) {nd : AbstractChain.Node}
    (hh : HonestNode (RefStep.ast st).nodes d nd)
    (hmaps : MapsStep pcall0 crypto codec st st' tr)
    (hinv' : ChainInvar st')
    (hreq : ∀ w b rq,
      interpretCertified st w = none → interpretCertified st' w = some b →
      b.request = some rq → (ctx.toReads.checkRequest rq ()).isSome = true)
    (hvoted : CertifyVotedOk (interpretPrivateCall pcall0 codec) crypto
      (RefStep.ast st) (absTr pcall0 crypto codec st st' tr)
      (interpretCertified st'))
    (hmono : CheckMonotonic (interpretPrivateCall pcall0 codec)
      (interpretPrivate st) (interpretPrivate st'))
    (hparams : (interpretExtra st').params = (interpretExtra st).params)
    (hsendEq : ∀ w, (interpretExtra st').send w =
      nextSend (interpretPrivateCall pcall0 codec) crypto (RefStep.ast st)
        (absTr pcall0 crypto codec st st' tr) w)
    (hps' : ∀ u, interpretPrecommitted st' u = true →
      SendCertified (interpretExtra st').send (interpretCertified st') u)
    (hkp' : ∀ u, interpretCommitted st' u = true →
      interpretPrecommitted st' u = true)
    (hpv' : ∀ u, wm pcall0 crypto codec st st' tr = some u →
      interpretPrecommitted st' u = true →
      PrecommitVotersOk (ProofBuilder.nextNodes
        (nextNode (interpretPrivateCall pcall0 codec) crypto) (RefStep.ast st)
        (absTr pcall0 crypto codec st st' tr)) u) :
    RefStep.ExtraStepOk pcall0 crypto codec st st' tr := by
  obtain ⟨hwf, hce, hmc⟩ := hinv'
  unfold RefStep.ExtraStepOk
  have hbase : (absTr pcall0 crypto codec st st' tr).base = .local_ d ctx l := hb
  rw [nextBase_local crypto _ _ _ hbase hh]
  have hc := nextExtra_certified (interpretPrivateCall pcall0 codec) crypto
    (RefStep.ast st) (absTr pcall0 crypto codec st st' tr)
    (interpretCertified st') (interpretCommitted st')
    (absTr_certify pcall0 crypto codec st st' tr)
    hmaps.certStable hmaps.commStable hwf hce hbase hreq hvoted
  have hp := nextExtra_precommitted (interpretPrivateCall pcall0 codec) crypto
    (RefStep.ast st) (absTr pcall0 crypto codec st st' tr)
    (interpretCertified st') (interpretPrecommitted st') (interpretCommitted st')
    hc (absTr_precommitted pcall0 crypto codec st st' tr)
    hmaps.precStable hmaps.precLocal hmc (fun u hu c hcu => by
      obtain ⟨v, pf, h1, h2⟩ := hps' u hu c hcu
      exact ⟨v, pf, by rw [nextExtra_send, ← hsendEq]; exact h1, h2⟩) hpv'
  have hk := nextExtra_committed (interpretPrivateCall pcall0 codec) crypto
    (RefStep.ast st) (absTr pcall0 crypto codec st st' tr)
    (interpretCertified st') (interpretPrecommitted st') (interpretCommitted st')
    hc (absTr_committed pcall0 crypto codec st st' tr)
    hmaps.commStable hmaps.commLocal hmc hce hp hkp'
  have hpv := nextExtra_priv (interpretPrivateCall pcall0 codec) crypto
    (RefStep.ast st) (absTr pcall0 crypto codec st st' tr)
  have hsd := nextExtra_send (interpretPrivateCall pcall0 codec) crypto
    (RefStep.ast st) (absTr pcall0 crypto codec st st' tr)
  have hpa := nextExtra_params (interpretPrivateCall pcall0 codec) crypto
    (RefStep.ast st) (absTr pcall0 crypto codec st st' tr)
  have hcm := nextExtra_committing (interpretPrivateCall pcall0 codec) crypto
    (RefStep.ast st) (absTr pcall0 crypto codec st st' tr)
  generalize nextExtra (interpretPrivateCall pcall0 codec) crypto
    (RefStep.ast st) (absTr pcall0 crypto codec st st' tr) = ne at hc hp hk hpv hsd hpa hcm ⊢
  cases ne with
  | mk pa pv sd ce pc co cm =>
    simp only at hc hp hk hpv hsd hpa hcm
    have hpv' : pv = interpretPrivate st' := by
      rw [hpv]
      have : (RefStep.ast st).extra.priv = interpretPrivate st := rfl
      have h2 : (absTr pcall0 crypto codec st st' tr).abs.priv =
          interpretPrivate st' := rfl
      rw [this, h2]; simp [hmono]
    subst hc hp hk hpv'
    have hsd' : sd = (interpretExtra st').send := by
      funext w; rw [hsd w, hsendEq w]
    have hcm' : cm = (interpretExtra st').committing := by
      funext u; rw [hcm u]; rfl
    have hpa' : pa = (interpretExtra st').params := by
      rw [hpa, hparams]; rfl
    subst hsd' hcm' hpa'
    rfl

end Interp

open AbstractHotStuffView in
theorem nextNodeLocal_votes_keep_of_not_message {P Nonce M : Type}
    (pcall : AbstractHotStuffView.PrivateCall P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes M) (sp : AbstractHotStuffView.StateProxy P)
    (trk : AbstractHotStuffView.Transition P Nonce)
    (hnm : ∀ d c cr src msg ps, trk.base ≠ .local_ d c (.message cr src msg ps)) :
    (AbstractHotStuffView.nextNodeLocal pcall crypto codec sp trk).pcert = sp.node.pcert ∧
    (AbstractHotStuffView.nextNodeLocal pcall crypto codec sp trk).pcommit = sp.node.pcommit ∧
    (AbstractHotStuffView.nextNodeLocal pcall crypto codec sp trk).lock = sp.node.lock ∧
    (AbstractHotStuffView.nextNodeLocal pcall crypto codec sp trk).cvote = sp.node.cvote := by
  unfold AbstractHotStuffView.nextNodeLocal
  cases hb : trk.base with
  | global _ => exact ⟨rfl, rfl, rfl, rfl⟩
  | local_ dest ctx l =>
    cases l with
    | message cr src msg ps => exact absurd hb (hnm dest ctx cr src msg ps)
    | timeout lt =>
      simp only
      split_ifs <;> (try split) <;>
        first | exact ⟨rfl, rfl, rfl, rfl⟩ | (exfalso; simp_all)
    | interrupt =>
      simp only
      split_ifs <;> (try split) <;>
        first | exact ⟨rfl, rfl, rfl, rfl⟩ | (exfalso; simp_all)

end RefExtra

end ChainRestriction
