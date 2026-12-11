import Lib4H.Chain.RefQuery
import Lib4H.Chain.RefNode
import Lib4H.Chain.EdgeInvar

open Runtime (NodeID Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace PrecommitCorr

variable {P M Nonce : Type}

section ChainSide
variable {Private : Type}

abbrev PrecommitStepD (pcall : AbstractChain.PrivateCall Private)
    (extra : AbstractChain.ExtraState Private) (r : ChainAPI.Reads)
    (vn : AbstractChain.ViewNode) (id : NodeID) (evt : Event) (w : View) : Prop :=
  AbstractChain.PrecommitStep pcall extra r vn id evt w

end ChainSide

theorem viewChangeStep_newViewReceive {pcall0 : PrePrivateCall M P}
    {crypto : Cryptosystem Nonce}
    {codec : Codec.Bytes (View × M)} {st : State P} {d : NodeID}
    {evt : Runtime.Event} {q : Query} (r : ChainAPI.Reads)
    (hqv : ChildQueryValid pcall0 crypto codec st d evt q) (hlive : LiveViews st)
    (hpv : ViewParams st) :
    ∀ n, HonestNode st.nodes d n → ∀ msg sigs w e, evt = .message msg sigs →
    st.extra w = some e →
    AbstractChain.ViewChangeStep (interpretPrivateCall pcall0 codec)
      (interpretPrivate st) r d (.message msg sigs) w →
    AbstractHotStuffView.NewViewReceiveTransitionOk (JoinProgram.codecAt codec w)
      (pcallAt pcall0 codec w) (AbstractHotStuffView.proxy (stAt st w e) (viewNode n w))
      d (.message msg sigs) (ChainImplementation.unsealProposal r q w)
      (ChainImplementation.checkEntry q w) (ChainImplementation.checkEarlier q w) := by
  intro n hn msg sigs w e hev he hvc
  subst hev
  have hl := viewChangeLocalized_of hqv hpv
  obtain ⟨-, hv⟩ := hvc
  rw [unseal_eq hqv hl] at hv
  change privateViewChange pcall0 codec w
      (ChainImplementation.unsealProposal r q w) (interpretPrivate st) d msg sigs = true at hv
  unfold privateViewChange at hv
  have he' : (interpretPrivate st).extra w = some e := he
  rw [he'] at hv
  simp only [decide_eq_true_eq] at hv
  obtain ⟨m, hm, hnv⟩ := hv
  have hmn : m = n := by
    have h1 : st.nodes[d]? = some (some m) := hm
    have h2 : st.nodes[d]? = some (some n) := hn
    rw [h1] at h2; simpa using h2
  subst hmn
  rw [entryFuture_eq hqv hl, earlier_eq hqv] at hnv
  exact (newViewReceive_congr (JoinProgram.codecAt codec w)
      (pcallAt pcall0 codec w)
      (AbstractHotStuffView.proxy (viewState (interpretPrivate st) w e) (viewNode m w))
      (AbstractHotStuffView.proxy (stAt st w e) (viewNode m w)) d
      (.message msg sigs) (ChainImplementation.unsealProposal r q w)
      (ChainImplementation.checkEntry q w)
      (ChainImplementation.checkEarlier q w) rfl rfl
      (by simp only [AbstractHotStuffView.proxy, AbstractHotStuffView.summarize,
            stAt, viewState, interpretPrivate, nodesOverNat_eq hlive w]
          exact decide_eq_decide.mpr Iff.rfl)
      (by simp only [AbstractHotStuffView.proxy, AbstractHotStuffView.summarize,
            stAt, viewState, interpretPrivate, nodesOverNat_eq hlive w]
          exact decide_eq_decide.mpr Iff.rfl)).mp hnv

section ViewLevel

open AbstractHotStuffView

def LockArm (pcall : PrivateCall P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes M) (st : StateProxy P)
    (tr : AbstractHotStuffView.Transition P Nonce)
    (rcv : ValueCertificate × ViewValue) : Prop :=
  ∃ dest ctx cr src msg ps,
    tr.base = .local_ dest ctx (.message cr src msg ps) ∧
    ¬ CommitReceiveTransitionOk codec pcall st dest
      (.message msg (EnumeratedNetwork.signMessages crypto ps src)) ctx.unseal_ ∧
    (nextNodeViewProof pcall crypto st tr).isSome = true ∧
    PrecommitReceiveTransitionOk codec pcall st dest
      (.message msg (EnumeratedNetwork.signMessages crypto ps src)) ctx.unseal_ ∧
    ¬ NewViewReceiveTransitionOk codec pcall st dest
      (.message msg (EnumeratedNetwork.signMessages crypto ps src)) ctx.unseal_
      ctx.checkEntry ctx.checkEarlierCertificate ∧
    pcall.precommit (HotStuffRoundAPI.checkViewProof ctx.unseal_)
      st.extra.priv dest msg (EnumeratedNetwork.signMessages crypto ps src) =
      some rcv ∧
    st.node.lock.isNone = true ∧ st.extra.send.isSome = true ∧
    pcall.pccertx (ViewStep.stepPriv pcall st tr)
      { rcv.1 with view := st.extra.params.view } = some rcv.2 ∧
    pcall.pccertx st.extra.priv { rcv.1 with view := st.extra.params.view } =
      some st.extra.send.get!.1

theorem nextNodeLocal_lock_cases (pcall : PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (st : StateProxy P) (tr : AbstractHotStuffView.Transition P Nonce) :
    (nextNodeLocal pcall crypto codec st tr).lock = st.node.lock ∨
    ∃ rcv, LockArm pcall crypto codec st tr rcv ∧
      (nextNodeLocal pcall crypto codec st tr).lock =
        some ({ rcv.1 with view := st.extra.params.view }, rcv.2) := by
  generalize hx : nextNodeLocal pcall crypto codec st tr = x
  unfold nextNodeLocal at hx
  cases hb : tr.base with
  | global _ => left; rw [hb] at hx; rw [← hx]
  | local_ dest ctx l =>
    rw [hb] at hx
    simp only at hx
    rw [show (if NextCheckCertificateValid pcall st.extra.priv tr.abs.priv
      then tr.abs.priv else st.extra.priv) = ViewStep.stepPriv pcall st tr
      from rfl] at hx
    generalize hev : EnumeratedNetwork.transitionEvent crypto
      (EnumeratedNetwork.Transition.local_ dest ctx l) = evt at hx
    split_ifs at hx with h1 h2 h3 h4 h5 h6 h7 h8
    all_goals try (left; subst hx; (try split) <;> rfl)
    all_goals (
      right
      obtain ⟨hmsg, hvp, hpr, hnv⟩ := h3
      cases l with
      | timeout t => exact absurd hmsg (by simp)
      | interrupt => exact absurd hmsg (by simp)
      | message cr src msg ps =>
        have hev' : EnumeratedNetwork.transitionEvent crypto
            (EnumeratedNetwork.Transition.local_ dest ctx
              (.message cr src msg ps)) =
            .message msg (EnumeratedNetwork.signMessages crypto ps src) := rfl
        rw [hev'] at hev
        subst hev
        have hpr' := hpr
        simp only [PrecommitReceiveTransitionOk] at hpr'
        obtain ⟨c0, hc0⟩ := Option.isSome_iff_exists.mp hpr'.2.2.2.2.1
        dsimp only at h4 hx
        rw [hc0] at h4 hx
        simp only [setCertificateView, Option.isSome_some, ite_true,
          Option.get!_some] at h4
        subst hx
        exact ⟨c0, ⟨dest, ctx, cr, src, msg, ps, hb, by assumption, hvp, hpr, hnv,
          hc0, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2⟩, rfl⟩)

theorem nextNodeLocal_lock_arm (pcall : PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (st : StateProxy P) (tr : AbstractHotStuffView.Transition P Nonce)
    (rcv : ValueCertificate × ViewValue)
    (h : LockArm pcall crypto codec st tr rcv) :
    (nextNodeLocal pcall crypto codec st tr).lock =
      some ({ rcv.1 with view := st.extra.params.view }, rcv.2) := by
  obtain ⟨dest, ctx, cr, src, msg, ps, hb, hnc, hvp, hpr, hnv, hrc, hl, hs,
    hc1, hc2⟩ := h
  have hev' : EnumeratedNetwork.transitionEvent crypto
      (EnumeratedNetwork.Transition.local_ dest ctx
        (.message cr src msg ps)) =
      .message msg (EnumeratedNetwork.signMessages crypto ps src) := rfl
  have hl' : st.node.lock = none := Option.isNone_iff_eq_none.mp hl
  simp only [ViewStep.stepPriv] at hc1
  simp [nextNodeLocal, hb, hev', hnc, hvp, hpr, hnv, hrc, setCertificateView,
    hl', hs, hc1, hc2]

theorem nextNodeLocal_lock_isSome_iff (pcall : PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (st : StateProxy P) (tr : AbstractHotStuffView.Transition P Nonce) :
    (nextNodeLocal pcall crypto codec st tr).lock.isSome = true ↔
      st.node.lock.isSome = true ∨ ∃ rcv, LockArm pcall crypto codec st tr rcv := by
  constructor
  · intro h
    rcases nextNodeLocal_lock_cases pcall crypto codec st tr with he | ⟨rcv, ha, -⟩
    · left; rw [← he]; exact h
    · right; exact ⟨rcv, ha⟩
  · rintro (h | ⟨rcv, ha⟩)
    · rcases nextNodeLocal_lock_cases pcall crypto codec st tr with he | ⟨rcv, -, he⟩
      · rw [he]; exact h
      · rw [he]; rfl
    · rw [nextNodeLocal_lock_arm pcall crypto codec st tr rcv ha]; rfl

theorem value_checks_iff {β : Type} [Inhabited β] (pccertx : P → ValueCertificate → Option ViewValue)
    (priv priv' : P)
    (hmono : CheckPrepareCertificateMonotonic pccertx priv priv')
    (c : ValueCertificate) (send : Option (ViewValue × β)) (v : ViewValue) :
    (pccertx priv c = some v ∧ send.map (·.1) = some v) ↔
      (send.isSome = true ∧ pccertx priv' c = some v ∧
        pccertx priv c = some send.get!.1) := by
  constructor
  · rintro ⟨h1, h2⟩
    cases send with
    | none => simp at h2
    | some s =>
      simp only [Option.map_some, Option.some.injEq] at h2
      refine ⟨rfl, ?_, ?_⟩
      · rw [← hmono c (by rw [h1]; rfl), h1]
      · simp [h1, h2]
  · rintro ⟨hs, h1, h2⟩
    cases send with
    | none => simp at hs
    | some s =>
      simp only [Option.get!_some] at h2
      have h3 := hmono c (by rw [h2]; rfl)
      rw [← h3, h2] at h1
      cases h1
      exact ⟨h2, rfl⟩

theorem value_checks_step (pcall : PrivateCall P) (st : StateProxy P)
    (tr : AbstractHotStuffView.Transition P Nonce) (c : ValueCertificate)
    (v : ViewValue) :
    (pcall.pccertx st.extra.priv c = some v ∧
        st.extra.send.map (·.1) = some v) ↔
      (st.extra.send.isSome = true ∧
        pcall.pccertx (ViewStep.stepPriv pcall st tr) c = some v ∧
        pcall.pccertx st.extra.priv c = some st.extra.send.get!.1) :=
  value_checks_iff _ _ _ (ViewStep.stepPriv_monotonic pcall st tr).2.1 c _ v

end ViewLevel

theorem pcsend_of_check {pcall0 : PrePrivateCall M P}
    {codec : Codec.Bytes (View × M)} {st : State P}
    (hvc : ViewChecksVoted pcall0 codec st) (hlive : LiveViews st)
    {w : View} {e : AbstractHotStuffView.ExtraState P} (he : st.extra w = some e)
    (n : AbstractHotStuffView.Node) (c : ValueCertificate) (v : ViewValue)
    (h : (pcallAt pcall0 codec w).pccertx e.priv c = some v) :
    (AbstractHotStuffView.proxy (stAt st w e) n).xz.pcsend = some v := by
  have hc := (hvc w e he).2.1 c (by rw [h]; rfl)
  simp only [AbstractHotStuffView.proxy, AbstractHotStuffView.summarize, stAt,
    nodesOverNat_eq hlive w]
  rw [hc, h]

theorem interpretPrecommitted_iff {st : State P} (hlive : LiveViews st)
    {w : View} {e : AbstractHotStuffView.ExtraState P}
    (n : AbstractHotStuffView.Node) :
    interpretPrecommitted st w = (AbstractHotStuffView.proxy (stAt st w e) n).xz.pcsend.isSome := by
  simp only [interpretPrecommitted, AbstractHotStuffView.proxy,
    AbstractHotStuffView.summarize, stAt, nodesOverNat_eq hlive w]

section Corr

open AbstractHotStuffView

theorem precommitCorr_of {Pr : Type} (pc : PrivateCall P)
    (apc : AbstractChain.PrivateCall Pr) (crypto : Cryptosystem Nonce)
    (vcodec : Codec.Bytes M) (sp : StateProxy P)
    (trk : AbstractHotStuffView.Transition P Nonce)
    (cex : AbstractChain.ExtraState Pr) (r : ChainAPI.Reads) (w : View)
    {d : NodeID} {kc : HotStuffViewAPI.Context} {cr src msg ps}
    (hk : trk.base = .local_ d kc (.message cr src msg ps))
    (hmv : apc.msgView msg = some w)
    (hun : kc.unseal_ = AbstractChain.unsealAt apc cex.priv r w)
    (hrecL : ∀ u msg sigs, apc.precommit w u cex.priv d msg sigs =
      pc.precommit (HotStuffRoundAPI.checkViewProof u) sp.extra.priv d msg sigs)
    (hchkL : ∀ c : ValueCertificate, c.view = w →
      apc.checkPrecommit cex.priv c = pc.pccertx sp.extra.priv c)
    (hview : sp.extra.params.view = w)
    (hdec : (vcodec.dec msg).isSome = true)
    (hcorr : AbstractChain.CommitStep apc cex r (interpretViewNode sp.node) d
        (.message msg (EnumeratedNetwork.signMessages crypto ps src)) w ↔
      CommitReceiveTransitionOk vcodec pc sp d
        (.message msg (EnumeratedNetwork.signMessages crypto ps src)) kc.unseal_)
    (hnvc : AbstractChain.ViewChangeStep apc cex.priv r d
        (.message msg (EnumeratedNetwork.signMessages crypto ps src)) w ↔
      NewViewReceiveTransitionOk vcodec pc sp d
        (.message msg (EnumeratedNetwork.signMessages crypto ps src)) kc.unseal_
        kc.checkEntry kc.checkEarlierCertificate)
    (hsend : cex.send w = sp.extra.send)
    (hpcs : ∀ c v, pc.pccertx sp.extra.priv c = some v → sp.xz.pcsend = some v)
    (hpcd : cex.precommitted w = sp.xz.pcsend.isSome)
    (acc : Bool) (hacc : acc = (nextNodeViewProof pc crypto sp trk).isSome) :
    (PrecommitStepD apc cex r (interpretViewNode sp.node) d
        (.message msg (EnumeratedNetwork.signMessages crypto ps src)) w ∧
        acc = true) ↔
      ∃ rcv, LockArm pc crypto vcodec sp trk rcv := by
  have hphase : AbstractChain.phaseCert apc apc.precommit apc.checkPrecommit
      cex.priv r d (.message msg (EnumeratedNetwork.signMessages crypto ps src)) w =
      match pc.precommit (HotStuffRoundAPI.checkViewProof kc.unseal_)
          sp.extra.priv d msg (EnumeratedNetwork.signMessages crypto ps src) with
      | some qc =>
        if pc.pccertx sp.extra.priv { qc.1 with view := w } = some qc.2 then
          some ({ qc.1 with view := w }, qc.2) else none
      | none => none := by
    simp only [AbstractChain.phaseCert, hmv, ite_true, hrecL, ← hun]
    cases hq : pc.precommit (HotStuffRoundAPI.checkViewProof kc.unseal_)
        sp.extra.priv d msg (EnumeratedNetwork.signMessages crypto ps src) <;>
      simp [hchkL]
  have hlk : (interpretViewNode sp.node).locked = sp.node.lock := rfl
  subst hview
  cases hp : pc.precommit (HotStuffRoundAPI.checkViewProof kc.unseal_)
      sp.extra.priv d msg (EnumeratedNetwork.signMessages crypto ps src) with
  | none =>
    rw [hp] at hphase
    constructor
    · rintro ⟨⟨-, -, -, -, qc, hq, -⟩, -⟩
      rw [hphase] at hq; cases hq
    · rintro ⟨rcv, dest, ctx, cr', src', msg', ps', hb, -, -, -, -, hrc, -⟩
      rw [hk] at hb
      cases hb
      rw [hp] at hrc; cases hrc
  | some rcv =>
    rw [hp] at hphase
    simp only at hphase
    constructor
    · rintro ⟨⟨hl, hnc, hnv, -, qc, hq, hs⟩, ha⟩
      rw [hphase] at hq
      split_ifs at hq with hck
      cases hq
      have hv := (value_checks_step pc sp trk _ rcv.2).mp
        ⟨hck, by rw [← hsend]; exact hs⟩
      have hps := hpcs _ _ hck
      have hl' : sp.node.lock = none := by rw [← hlk]; exact hl
      refine ⟨rcv, d, kc, cr, src, msg, ps, hk, fun h => hnc (hcorr.mpr h),
        by rw [← hacc]; exact ha, ?_, fun h => hnv (hnvc.mpr h), hp,
        by rw [hl']; rfl, hv.1, hv.2.1, hv.2.2⟩
      simp only [PrecommitReceiveTransitionOk]
      refine ⟨hdec, hv.1, ?_, ?_, ?_, ?_⟩ <;> simp [hl', hps, hp]
    · rintro ⟨rcv', dest, ctx, cr', src', msg', ps', hb, hnc, hvp, hpr, hnv, hrc,
        hl, hs, hc1, hc2⟩
      rw [hk] at hb
      cases hb
      rw [hp] at hrc; cases hrc
      have hv := (value_checks_step pc sp trk _ rcv.2).mpr ⟨hs, hc1, hc2⟩
      refine ⟨⟨by rw [hlk]; exact Option.isNone_iff_eq_none.mp hl,
        fun h => hnc (hcorr.mp h), fun h => hnv (hnvc.mp h),
        by rw [hpcd, hpcs _ _ hv.1]; rfl,
        ({ rcv.1 with view := sp.extra.params.view }, rcv.2),
        by rw [hphase, if_pos hv.1], by rw [hsend]; exact hv.2⟩,
        by rw [hacc]; exact hvp⟩

theorem lockWit_of {Pr : Type} (pc : PrivateCall P)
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
    (hrecL : ∀ u msg sigs, apc.precommit w u cst.extra.priv d msg sigs =
      pc.precommit (HotStuffRoundAPI.checkViewProof u) sp.extra.priv d msg sigs)
    (hchkL : ∀ c : ValueCertificate, c.view = w →
      apc.checkPrecommit cst.extra.priv c = pc.pccertx sp.extra.priv c)
    (hview : sp.extra.params.view = w)
    (hdecm : ∀ cr src msg ps, lw = .message cr src msg ps →
      (vcodec.dec msg).isSome = true)
    (hdec' : ChainRestriction.ProofDecodes (nextNodeLocal pc crypto vcodec sp trk))
    (hacc : (interpretViewNode (nextNodeLocal pc crypto vcodec sp trk)).accepted =
      (AbstractChain.nextViewNode apc crypto cst time tr w
        (interpretViewNode sp.node)).accepted)
    (hcorr : ∀ msg sigs,
      EnumeratedNetwork.transitionEvent crypto tr.base = .message msg sigs →
      apc.msgView msg = some w →
      (AbstractChain.CommitStep apc cst.extra ctx.toReads
          (interpretViewNode sp.node) d (.message msg sigs) w ↔
        CommitReceiveTransitionOk vcodec pc sp d (.message msg sigs)
          (AbstractChain.unsealAt apc cst.extra.priv ctx.toReads w)))
    (hnvc : ∀ msg sigs,
      EnumeratedNetwork.transitionEvent crypto tr.base = .message msg sigs →
      apc.msgView msg = some w →
      (AbstractChain.ViewChangeStep apc cst.extra.priv ctx.toReads d
          (.message msg sigs) w ↔
        NewViewReceiveTransitionOk vcodec pc sp d (.message msg sigs) kc.unseal_
          kc.checkEntry kc.checkEarlierCertificate))
    (hsend : cst.extra.send w = sp.extra.send)
    (hpcs : ∀ c v, pc.pccertx sp.extra.priv c = some v → sp.xz.pcsend = some v)
    (hpcd : cst.extra.precommitted w = sp.xz.pcsend.isSome) :
    ∀ cr src msg ps, l = .message cr src msg ps →
      apc.msgView msg = some w →
      ((AbstractChain.PrecommitStep apc cst.extra ctx.toReads
          (interpretViewNode sp.node) d
          (EnumeratedNetwork.transitionEvent crypto tr.base) w ∧
        (AbstractChain.nextViewNode apc crypto cst time tr w
          (interpretViewNode sp.node)).accepted.isSome = true) ↔
        (sp.node.lock = none ∧
          (nextNodeLocal pc crypto vcodec sp trk).lock.isSome = true)) := by
  intro cr src msg ps hl hmv
  have hlw : lw = l := by
    cases lw with
    | message cr' src' msg' ps' => exact (hmsg _ _ _ _ rfl).1.symm
    | timeout t => exact (htime t rfl).symm
    | interrupt =>
      exfalso
      have h := hsee rfl
      rw [hl] at h
      simp [AbstractChain.SeesInterrupt, hmv] at h
  subst hl
  subst hlw
  have hev : EnumeratedNetwork.transitionEvent crypto tr.base =
      .message msg (EnumeratedNetwork.signMessages crypto ps src) := by
    rw [ht]; rfl
  have hacc' : (interpretViewNode (nextNodeLocal pc crypto vcodec sp trk)).accepted.isSome
      = (nextNodeViewProof pc crypto sp trk).isSome := by
    have hvp := ViewStep.nextNodeLocal_vproof pc crypto vcodec sp trk
    rw [hk] at hvp
    simp only at hvp
    rw [← hvp]
    simp only [interpretViewNode]
    cases hp : (nextNodeLocal pc crypto vcodec sp trk).vproof with
    | none => rfl
    | some p => simp [hdec' p hp]
  rw [hev, ← hacc]
  refine Iff.trans (precommitCorr_of pc apc crypto vcodec sp trk cst.extra ctx.toReads w
    hk hmv hun hrecL hchkL hview (hdecm _ _ _ _ rfl)
    (by rw [hun]; exact hcorr _ _ hev hmv) (hnvc _ _ hev hmv) hsend hpcs hpcd _ hacc') ?_
  constructor
  · rintro ⟨rcv, ha⟩
    refine ⟨?_, (nextNodeLocal_lock_isSome_iff pc crypto vcodec sp trk).mpr
      (Or.inr ⟨rcv, ha⟩)⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hn, _⟩ := ha
    simpa using hn
  · rintro ⟨hn, hs⟩
    rcases (nextNodeLocal_lock_isSome_iff pc crypto vcodec sp trk).mp hs with h | h
    · simp [hn] at h
    · exact h

end Corr

def PrecommitLinks (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (View × M))
    (st : State P) : Prop :=
  ∀ w e, st.extra w = some e → ∀ x : AbstractHotStuffView.Node,
    (RefStep.ast st).extra.send w = (AbstractHotStuffView.proxy (stAt st w e) x).extra.send ∧
    (∀ c v, (pcallAt pcall0 codec w).pccertx
        (AbstractHotStuffView.proxy (stAt st w e) x).extra.priv c = some v →
      (AbstractHotStuffView.proxy (stAt st w e) x).xz.pcsend = some v) ∧
    (RefStep.ast st).extra.precommitted w =
      (AbstractHotStuffView.proxy (stAt st w e) x).xz.pcsend.isSome

theorem precommitLinks_of {pcall0 : PrePrivateCall M P}
    {codec : Codec.Bytes (View × M)} {st : State P}
    (hvc : ViewChecksVoted pcall0 codec st) (hlive : LiveViews st) :
    PrecommitLinks pcall0 codec st := by
  intro w e he x
  refine ⟨?_, fun c v h => pcsend_of_check hvc hlive he x c v h,
    interpretPrecommitted_iff hlive x⟩
  simp [RefStep.ast, interpretExtra, he, AbstractHotStuffView.proxy, stAt]

def ViewChangeRev (pcall0 : PrePrivateCall M P) (codec : Codec.Bytes (View × M))
    (st : State P) (d : NodeID) (r : ChainAPI.Reads) (q : Query)
    (evt : Runtime.Event) : Prop :=
  ∀ n, HonestNode st.nodes d n → ∀ msg sigs w e, evt = .message msg sigs →
    st.extra w = some e →
    AbstractChain.ViewChangeStep (interpretPrivateCall pcall0 codec)
      (interpretPrivate st) r d (.message msg sigs) w →
    AbstractHotStuffView.NewViewReceiveTransitionOk (JoinProgram.codecAt codec w)
      (pcallAt pcall0 codec w) (AbstractHotStuffView.proxy (stAt st w e) (viewNode n w))
      d (.message msg sigs) (ChainImplementation.unsealProposal r q w)
      (ChainImplementation.checkEntry q w) (ChainImplementation.checkEarlier q w)

end PrecommitCorr

end ChainRestriction
