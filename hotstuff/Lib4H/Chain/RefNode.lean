import Lib4H.Chain.RefStep
import Lib4H.Chain.ProofStep
import Lib4H.Chain.CommitVoteStep
import Lib4H.Chain.JoinKey

open Runtime (NodeID Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace RefNode

variable {P M Nonce : Type}

section ViewLevel

open AbstractHotStuffView

theorem nextNodeLocal_pcert_sharp (pcall : PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (st : StateProxy P) (tr : AbstractHotStuffView.Transition P Nonce) :
    (nextNodeLocal pcall crypto codec st tr).pcert = st.node.pcert ∨
    (st.node.pcert = none ∧ ∃ dest ctx cr src msg ps rcv,
      tr.base = .local_ dest ctx (.message cr src msg ps) ∧
      pcall.prepare (HotStuffRoundAPI.checkViewProof ctx.unseal_)
        st.extra.priv dest msg (EnumeratedNetwork.signMessages crypto ps src) =
        some rcv ∧
      (nextNodeLocal pcall crypto codec st tr).pcert =
        setCertificateView (some rcv) st.extra.params.view ∧
      pcall.pcertx (ViewStep.stepPriv pcall st tr)
        { rcv.1 with view := st.extra.params.view } = some rcv.2 ∧
      st.extra.send.isSome = true ∧
      pcall.pcertx st.extra.priv { rcv.1 with view := st.extra.params.view } =
        some st.extra.send.get!.1) := by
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
    all_goals try (left; subst hx; rfl)
    all_goals (
      right
      obtain ⟨hmsg, -, hpr, -⟩ := h7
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
        simp only [PrepareReceiveTransitionOk] at hpr
        obtain ⟨c0, hc0⟩ := Option.isSome_iff_exists.mp hpr.2.2.2.2.1
        dsimp only at h8 hx
        rw [hc0] at h8 hx
        simp only [setCertificateView, Option.isSome_some, ite_true,
          Option.get!_some] at h8
        subst hx
        refine ⟨Option.isNone_iff_eq_none.mp h8.1, dest, ctx, cr, src, msg, ps,
          c0, rfl, hc0, rfl, h8.2.2.1, h8.2.1, h8.2.2.2⟩)

theorem nextNodeLocal_lock_sharp (pcall : PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (st : StateProxy P) (tr : AbstractHotStuffView.Transition P Nonce) :
    (nextNodeLocal pcall crypto codec st tr).lock = st.node.lock ∨
    (st.node.lock = none ∧ ∃ dest ctx cr src msg ps rcv,
      tr.base = .local_ dest ctx (.message cr src msg ps) ∧
      pcall.precommit (HotStuffRoundAPI.checkViewProof ctx.unseal_)
        st.extra.priv dest msg (EnumeratedNetwork.signMessages crypto ps src) =
        some rcv ∧
      (nextNodeLocal pcall crypto codec st tr).lock =
        setCertificateView (some rcv) st.extra.params.view ∧
      pcall.pccertx (ViewStep.stepPriv pcall st tr)
        { rcv.1 with view := st.extra.params.view } = some rcv.2 ∧
      st.extra.send.isSome = true ∧
      pcall.pccertx st.extra.priv { rcv.1 with view := st.extra.params.view } =
        some st.extra.send.get!.1) := by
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
    all_goals try (left; subst hx; rfl)
    all_goals (
      right
      obtain ⟨hmsg, -, hpr, -⟩ := h3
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
        simp only [PrecommitReceiveTransitionOk] at hpr
        obtain ⟨c0, hc0⟩ := Option.isSome_iff_exists.mp hpr.2.2.2.2.1
        dsimp only at h4 hx
        rw [hc0] at h4 hx
        simp only [setCertificateView, Option.isSome_some, ite_true,
          Option.get!_some] at h4
        subst hx
        refine ⟨Option.isNone_iff_eq_none.mp h4.1, dest, ctx, cr, src, msg, ps,
          c0, rfl, hc0, rfl, h4.2.2.1, h4.2.1, h4.2.2.2⟩)

theorem nextViewNode_prepared {Pr : Type} (apc : AbstractChain.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (cst : AbstractChain.State Pr) (time : Runtime.Time)
    (tr : AbstractChain.Transition Pr Nonce) (w : View)
    (vn : AbstractChain.ViewNode) {d : NodeID} {ctx : ChainAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (ht : tr.base = .local_ d ctx l) :
    (AbstractChain.nextViewNode apc crypto cst time tr w vn).prepared =
      if AbstractChain.PrepareStep apc cst.extra.priv ctx.toReads vn d
          (EnumeratedNetwork.transitionEvent crypto tr.base) w ∧
          tr.abs.prepared = true then
        AbstractChain.phaseCert apc apc.prepare apc.checkPrepare cst.extra.priv
          ctx.toReads d (EnumeratedNetwork.transitionEvent crypto tr.base) w
      else vn.prepared := by
  unfold AbstractChain.nextViewNode
  generalize EnumeratedNetwork.transitionEvent crypto tr.base = evt
  rw [ht]

theorem nextViewNode_locked {Pr : Type} (apc : AbstractChain.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (cst : AbstractChain.State Pr) (time : Runtime.Time)
    (tr : AbstractChain.Transition Pr Nonce) (w : View)
    (vn : AbstractChain.ViewNode) {d : NodeID} {ctx : ChainAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (ht : tr.base = .local_ d ctx l) :
    (AbstractChain.nextViewNode apc crypto cst time tr w vn).locked =
      if AbstractChain.PrecommitStep apc cst.extra ctx.toReads vn d
          (EnumeratedNetwork.transitionEvent crypto tr.base) w ∧
          (AbstractChain.nextViewNode apc crypto cst time tr w vn).accepted.isSome
            = true then
        AbstractChain.phaseCert apc apc.precommit apc.checkPrecommit cst.extra.priv
          ctx.toReads d (EnumeratedNetwork.transitionEvent crypto tr.base) w
      else vn.locked := by
  unfold AbstractChain.nextViewNode
  generalize EnumeratedNetwork.transitionEvent crypto tr.base = evt
  rw [ht]

theorem prepared_step {Pr : Type} (pc : PrivateCall P)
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
    (hun : kc.unseal_ = AbstractChain.unsealAt apc cst.extra.priv ctx.toReads w)
    (hrec : ∀ u msg sigs, apc.prepare w u cst.extra.priv d msg sigs =
      pc.prepare (HotStuffRoundAPI.checkViewProof u) sp.extra.priv d msg sigs)
    (hchk : ∀ c : ValueCertificate, c.view = w →
      apc.checkPrepare cst.extra.priv c = pc.pcertx sp.extra.priv c)
    (hview : sp.extra.params.view = w)
    (hwit : ∀ cr src msg ps, l = .message cr src msg ps →
      apc.msgView msg = some w →
      tr.abs.prepared = (nextNodeLocal pc crypto vcodec sp trk).pcert.isSome) :
    (nextNodeLocal pc crypto vcodec sp trk).pcert =
      (AbstractChain.nextViewNode apc crypto cst time tr w
        (interpretViewNode sp.node)).prepared := by
  rw [nextViewNode_prepared apc crypto cst time tr w _ ht]
  rcases nextNodeLocal_pcert_sharp pc crypto vcodec sp trk with hkeep |
    ⟨hnone, dest, kc', cr, src, msg, ps, rcv, hb', hrcv, hx', hc1, hsend, hc2⟩
  · rw [hkeep]
    split_ifs with hps
    · exfalso
      obtain ⟨⟨hpn, hpc⟩, hpw⟩ := hps
      rw [ht] at hpc
      cases l with
      | timeout t => simp [AbstractChain.phaseCert,
          EnumeratedNetwork.transitionEvent] at hpc
      | interrupt => simp [AbstractChain.phaseCert,
          EnumeratedNetwork.transitionEvent] at hpc
      | message cr src msg ps =>
        have hev : EnumeratedNetwork.transitionEvent crypto
            (EnumeratedNetwork.Transition.local_ d ctx
              (.message cr src msg ps)) =
            .message msg (EnumeratedNetwork.signMessages crypto ps src) := rfl
        rw [hev] at hpc
        have hmv : apc.msgView msg = some w := by
          by_contra hne
          simp [AbstractChain.phaseCert, hne] at hpc
        rw [hwit cr src msg ps rfl hmv, hkeep] at hpw
        simp only [interpretViewNode] at hpn
        rw [hpn] at hpw
        simp at hpw
    · rfl
  · rw [hk] at hb'
    simp only [EnumeratedNetwork.Transition.local_.injEq] at hb'
    obtain ⟨hdd, rfl, rfl⟩ := hb'
    subst hdd
    obtain ⟨rfl, hmv⟩ := hmsg cr src msg ps rfl
    have hev : EnumeratedNetwork.transitionEvent crypto tr.base =
        .message msg (EnumeratedNetwork.signMessages crypto ps src) := by
      rw [ht]; rfl
    rw [hview] at hc1 hc2
    have hmono := ((ViewStep.stepPriv_monotonic pc sp trk).1)
      { rcv.1 with view := w } (by rw [hc2]; rfl)
    rw [← hmono] at hc1
    have hpc : AbstractChain.phaseCert apc apc.prepare apc.checkPrepare
        cst.extra.priv ctx.toReads d
        (EnumeratedNetwork.transitionEvent crypto tr.base) w =
          some ({ rcv.1 with view := w }, rcv.2) := by
      rw [hev]
      simp only [AbstractChain.phaseCert, hmv, ite_true]
      rw [hrec, ← hun, hrcv]
      simp only [hchk { rcv.1 with view := w } rfl, hc1, ite_true]
    have hxs : (nextNodeLocal pc crypto vcodec sp trk).pcert =
        some ({ rcv.1 with view := w }, rcv.2) := by
      rw [hx']; simp [setCertificateView, hview]
    rw [hxs, hpc, if_pos]
    refine ⟨⟨?_, by rw [hpc]; rfl⟩, ?_⟩
    · simpa [interpretViewNode] using hnone
    · rw [hwit cr src msg ps rfl hmv, hxs]; rfl

theorem locked_step {Pr : Type} (pc : PrivateCall P)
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
    (hun : kc.unseal_ = AbstractChain.unsealAt apc cst.extra.priv ctx.toReads w)
    (hrec : ∀ u msg sigs, apc.precommit w u cst.extra.priv d msg sigs =
      pc.precommit (HotStuffRoundAPI.checkViewProof u) sp.extra.priv d msg sigs)
    (hchk : ∀ c : ValueCertificate, c.view = w →
      apc.checkPrecommit cst.extra.priv c = pc.pccertx sp.extra.priv c)
    (hview : sp.extra.params.view = w)
    (hwit : ∀ cr src msg ps, l = .message cr src msg ps →
      apc.msgView msg = some w →
      ((AbstractChain.PrecommitStep apc cst.extra ctx.toReads
          (interpretViewNode sp.node) d
          (EnumeratedNetwork.transitionEvent crypto tr.base) w ∧
        (AbstractChain.nextViewNode apc crypto cst time tr w
          (interpretViewNode sp.node)).accepted.isSome = true) ↔
        (sp.node.lock = none ∧
          (nextNodeLocal pc crypto vcodec sp trk).lock.isSome = true))) :
    (nextNodeLocal pc crypto vcodec sp trk).lock =
      (AbstractChain.nextViewNode apc crypto cst time tr w
        (interpretViewNode sp.node)).locked := by
  rw [nextViewNode_locked apc crypto cst time tr w _ ht]
  rcases nextNodeLocal_lock_sharp pc crypto vcodec sp trk with hkeep |
    ⟨hnone, dest, kc', cr, src, msg, ps, rcv, hb', hrcv, hx', hc1, hsend, hc2⟩
  · rw [hkeep]
    split_ifs with hps
    · exfalso
      have hps' := hps
      obtain ⟨⟨hpn, -, -, -, qc0, hpc0, -⟩, hpw⟩ := hps
      have hpc : (AbstractChain.phaseCert apc apc.precommit apc.checkPrecommit
          cst.extra.priv ctx.toReads d
          (EnumeratedNetwork.transitionEvent crypto tr.base) w).isSome = true := by
        rw [hpc0]; rfl
      rw [ht] at hpc
      cases l with
      | timeout t => simp [AbstractChain.phaseCert,
          EnumeratedNetwork.transitionEvent] at hpc
      | interrupt => simp [AbstractChain.phaseCert,
          EnumeratedNetwork.transitionEvent] at hpc
      | message cr src msg ps =>
        have hev : EnumeratedNetwork.transitionEvent crypto
            (EnumeratedNetwork.Transition.local_ d ctx
              (.message cr src msg ps)) =
            .message msg (EnumeratedNetwork.signMessages crypto ps src) := rfl
        rw [hev] at hpc
        have hmv : apc.msgView msg = some w := by
          by_contra hne
          simp [AbstractChain.phaseCert, hne] at hpc
        have hw2 := ((hwit cr src msg ps rfl hmv).mp hps').2
        rw [hkeep] at hw2
        simp only [interpretViewNode] at hpn
        rw [hpn] at hw2
        simp at hw2
    · rfl
  · rw [hk] at hb'
    simp only [EnumeratedNetwork.Transition.local_.injEq] at hb'
    obtain ⟨hdd, rfl, rfl⟩ := hb'
    subst hdd
    obtain ⟨rfl, hmv⟩ := hmsg cr src msg ps rfl
    have hev : EnumeratedNetwork.transitionEvent crypto tr.base =
        .message msg (EnumeratedNetwork.signMessages crypto ps src) := by
      rw [ht]; rfl
    rw [hview] at hc1 hc2
    have hmono := ((ViewStep.stepPriv_monotonic pc sp trk).2.1)
      { rcv.1 with view := w } (by rw [hc2]; rfl)
    rw [← hmono] at hc1
    have hpc : AbstractChain.phaseCert apc apc.precommit apc.checkPrecommit
        cst.extra.priv ctx.toReads d
        (EnumeratedNetwork.transitionEvent crypto tr.base) w =
          some ({ rcv.1 with view := w }, rcv.2) := by
      rw [hev]
      simp only [AbstractChain.phaseCert, hmv, ite_true]
      rw [hrec, ← hun, hrcv]
      simp only [hchk { rcv.1 with view := w } rfl, hc1, ite_true]
    have hxs : (nextNodeLocal pc crypto vcodec sp trk).lock =
        some ({ rcv.1 with view := w }, rcv.2) := by
      rw [hx']; simp [setCertificateView, hview]
    rw [hxs, hpc, if_pos]
    exact (hwit cr src msg ps rfl hmv).mpr
      ⟨by simpa using hnone, by rw [hxs]; rfl⟩

theorem nextNodeLocal_vcsent_cases (pcall : PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (st : StateProxy P) (tr : AbstractHotStuffView.Transition P Nonce)
    {d : NodeID} {kc : HotStuffViewAPI.Context}
    {lw : EnumeratedNetwork.LocalTransition Nonce}
    (hb : tr.base = .local_ d kc lw) :
    ((nextNodeLocal pcall crypto codec st tr).vcsent = st.node.vcsent ∧
      (nextNodeLocal pcall crypto codec st tr).payload = st.node.payload) ∨
    (st.node.vcsent = false ∧
      (nextNodeLocal pcall crypto codec st tr).vcsent = true ∧
      (nextNodeLocal pcall crypto codec st tr).payload =
        kc.getPrepareCertificate () ∧
      (nextNodeEntryProof pcall crypto st tr).isSome = true ∧
      lw ≠ .interrupt) := by
  generalize hx : nextNodeLocal pcall crypto codec st tr = x
  unfold nextNodeLocal at hx
  rw [hb] at hx
  simp only at hx
  generalize EnumeratedNetwork.transitionEvent crypto
      (EnumeratedNetwork.Transition.local_ d kc lw) = evt at hx
  split_ifs at hx
  all_goals try (left; subst hx; (try split) <;> exact ⟨rfl, rfl⟩)
  all_goals try (left; subst hx; exact ⟨rfl, rfl⟩)
  all_goals first
    | (
        have hF2 : NodeFirstSendOk st tr := (by assumption)
        have hF3 := hF2
        unfold NodeFirstSendOk at hF3
        rw [hb] at hF3
        have hT2 : TimeoutOk st.node st.time tr := (by assumption)
        unfold TimeoutOk at hT2
        rw [hb] at hT2
        cases lw with
        | timeout t =>
          simp only at hF3
          right
          subst hx
          refine ⟨by simpa using hF3.2.2.1, rfl, rfl, ?_, by simp⟩
          unfold nextNodeEntryProof
          simp [hF3.2.2.2.2]
        | _ => exact absurd hT2 (by simp))
    | (
        rename_i hE
        have hE' := of_decide_eq_true hE
        obtain ⟨hes, hep⟩ := hE'
        have hes2 := hes
        unfold NodeEarlySendOk at hes2
        rw [hb] at hes2
        cases lw with
        | message cr src msg ps =>
          right
          subst hx
          refine ⟨by simpa using hes2.1, by simp [hE], by simp [hE], hep,
            by simp⟩
        | timeout t => exact absurd hes2 (by simp)
        | interrupt => exact absurd hes2 (by simp))
    | (
        rename_i hE
        rw [Bool.not_eq_true] at hE
        left
        subst hx
        simp [hE]
        done)
    | (left; subst hx; (repeat' split) <;> exact ⟨rfl, rfl⟩)

theorem nextNodeLocal_eproof (pcall : PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (st : StateProxy P) (tr : AbstractHotStuffView.Transition P Nonce)
    {d : NodeID} {kc : HotStuffViewAPI.Context}
    {lw : EnumeratedNetwork.LocalTransition Nonce}
    (hb : tr.base = .local_ d kc lw) :
    (nextNodeLocal pcall crypto codec st tr).eproof =
      nextNodeEntryProof pcall crypto st tr := by
  generalize hx : nextNodeLocal pcall crypto codec st tr = x
  unfold nextNodeLocal at hx
  rw [hb] at hx
  simp only at hx
  generalize EnumeratedNetwork.transitionEvent crypto
      (EnumeratedNetwork.Transition.local_ d kc lw) = evt at hx
  split_ifs at hx
  all_goals (subst hx; (repeat' split) <;> rfl)

def LeaveReach {Pr : Type} (apc : AbstractChain.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (tr : AbstractChain.Transition Pr Nonce)
    (l : EnumeratedNetwork.LocalTransition Nonce) (w : View) : Prop :=
  match l with
  | .timeout _ => True
  | .message .. => AbstractChain.msgViewOf apc
      (EnumeratedNetwork.transitionEvent crypto tr.base) = some w
  | .interrupt => False

theorem nextViewNode_left_payload {Pr : Type} (apc : AbstractChain.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (cst : AbstractChain.State Pr)
    (time : Runtime.Time) (tr : AbstractChain.Transition Pr Nonce) (w : View)
    (vn : AbstractChain.ViewNode) {d : NodeID} {ctx : ChainAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (ht : tr.base = .local_ d ctx l) :
    let vn' := AbstractChain.nextViewNode apc crypto cst time tr w vn
    let cast := ¬ vn.left = true ∧ vn'.entry.isSome = true ∧
      LeaveReach apc crypto tr l w ∧ tr.abs.leave w = true
    vn'.left = (vn.left || decide cast) ∧
      vn'.payload = if cast then ctx.prepareQC () else vn.payload := by
  obtain ⟨base, abs⟩ := tr
  simp only at ht
  subst ht
  exact ⟨rfl, rfl⟩

theorem left_step {Pr : Type} (pc : PrivateCall P)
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
    (hpq : kc.getPrepareCertificate () = ctx.prepareQC ())
    (hleave : tr.abs.leave w = (nextNodeLocal pc crypto vcodec sp trk).vcsent)
    (hentry : (nextNodeLocal pc crypto vcodec sp trk).eproof.isSome = true →
      (AbstractChain.nextViewNode apc crypto cst time tr w
        (interpretViewNode sp.node)).entry.isSome = true) :
    (nextNodeLocal pc crypto vcodec sp trk).vcsent =
      (AbstractChain.nextViewNode apc crypto cst time tr w
        (interpretViewNode sp.node)).left ∧
    (nextNodeLocal pc crypto vcodec sp trk).payload =
      (AbstractChain.nextViewNode apc crypto cst time tr w
        (interpretViewNode sp.node)).payload := by
  obtain ⟨hL, hP⟩ := nextViewNode_left_payload apc crypto cst time tr w
    (interpretViewNode sp.node) ht
  rw [hL, hP]
  rcases nextNodeLocal_vcsent_cases pc crypto vcodec sp trk hk with
    ⟨hv, hp⟩ | ⟨hv0, hv1, hp, hE, hni⟩
  · have hnc : ¬ (¬ (interpretViewNode sp.node).left = true ∧
        (AbstractChain.nextViewNode apc crypto cst time tr w
          (interpretViewNode sp.node)).entry.isSome = true ∧
        LeaveReach apc crypto tr l w ∧ tr.abs.leave w = true) := by
      rintro ⟨h1, -, -, h4⟩
      rw [hleave, hv] at h4
      exact h1 (by simpa [interpretViewNode] using h4)
    rw [if_neg hnc, hv, hp, decide_eq_false hnc, Bool.or_false]
    exact ⟨rfl, rfl⟩
  · have hc : (¬ (interpretViewNode sp.node).left = true ∧
        (AbstractChain.nextViewNode apc crypto cst time tr w
          (interpretViewNode sp.node)).entry.isSome = true ∧
        LeaveReach apc crypto tr l w ∧ tr.abs.leave w = true) := by
      refine ⟨by simp [interpretViewNode, hv0], hentry ?_, ?_, by rw [hleave, hv1]⟩
      · rw [nextNodeLocal_eproof pc crypto vcodec sp trk hk]; exact hE
      · cases lw with
        | timeout t => rw [htime t rfl]; trivial
        | message cr src msg ps =>
          obtain ⟨hl, hmv⟩ := hmsg cr src msg ps rfl
          subst hl
          show AbstractChain.msgViewOf apc
            (EnumeratedNetwork.transitionEvent crypto tr.base) = some w
          rw [ht]
          exact hmv
        | interrupt => exact absurd rfl hni
    rw [if_pos hc, hv1, hp, hpq]
    simp [hc]

def vproofUnseals (pcall : PrivateCall P) (u : PreprepareAPI.UnsealQ) (priv : P)
    (id : NodeID) (msg : Runtime.Message) (sigs : List Signature) : Bool :=
  match pcall.vproof u priv id msg sigs with
  | some p => (u p ()).isSome
  | none => false

theorem messageViewProof_stop (pcall : PrivateCall P)
    (u : PreprepareAPI.UnsealQ) (s : Bool) (priv : P) (id : NodeID)
    (msg : Runtime.Message) (sigs : List Signature) :
    messageViewProof pcall u s priv id msg sigs =
      if s = false ∨ vproofUnseals pcall u priv id msg sigs = true then
        messageViewProof pcall u false priv id msg sigs
      else none := by
  unfold messageViewProof vproofUnseals
  cases hv : pcall.vproof u priv id msg sigs with
  | none => cases pcall.pproof u priv id msg sigs <;> cases s <;> simp
  | some q =>
    by_cases hq : (u q ()).isSome = true <;>
      cases pcall.pproof u priv id msg sigs <;> cases s <;> simp [hq]

theorem messageViewProof_unstop (pcall : PrivateCall P)
    (u : PreprepareAPI.UnsealQ) (s : Bool) (priv : P) (id : NodeID)
    (msg : Runtime.Message) (sigs : List Signature) (p : ViewProof)
    (h : messageViewProof pcall u s priv id msg sigs = some p) :
    messageViewProof pcall u false priv id msg sigs = some p ∧
      (u p ()).isSome = true := by
  unfold messageViewProof at h ⊢
  cases s with
  | false =>
    refine ⟨h, ?_⟩
    revert h
    split <;> (try split) <;> (try split) <;> (try split) <;> simp_all <;>
      (intro h; subst h; assumption)
  | true =>
    revert h
    split <;> (try split) <;> (try split) <;> (try split) <;> simp_all <;>
      (intro h; subst h; assumption)

theorem nextViewNode_accepted {Pr : Type} (apc : AbstractChain.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (cst : AbstractChain.State Pr)
    (time : Runtime.Time) (tr : AbstractChain.Transition Pr Nonce) (w : View)
    (vn : AbstractChain.ViewNode) {d : NodeID} {ctx : ChainAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (ht : tr.base = .local_ d ctx l) :
    (AbstractChain.nextViewNode apc crypto cst time tr w vn).accepted =
      if vn.accepted.isSome then vn.accepted
      else match AbstractChain.ownProposal apc crypto cst.extra.priv vn tr w with
        | some b => some b
        | none =>
          if AbstractChain.AdoptStep apc cst.extra.priv ctx.toReads vn d
              (EnumeratedNetwork.transitionEvent crypto tr.base) w then
            (AbstractChain.acceptPay apc cst.extra.priv ctx.toReads d
              (EnumeratedNetwork.transitionEvent crypto tr.base) w).bind
              AbstractChain.proposalBlock
          else vn.accepted := by
  obtain ⟨base, abs⟩ := tr
  simp only at ht
  subst ht
  rfl

theorem accepted_step {Pr : Type} (pc : PrivateCall P)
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
    (hvote : ∀ cr src msg ps, lw = .message cr src msg ps →
      (VoteEntersOnStep pc crypto sp trk ↔
        (interpretViewNode sp.node).entry.isNone = true ∧
        AbstractChain.EntryVoteStep apc cst.extra.priv d
          (EnumeratedNetwork.transitionEvent crypto tr.base) w))
    (hun : kc.unseal_ = AbstractChain.unsealAt apc cst.extra.priv ctx.toReads w)
    (hprop : ∀ u msg sigs, apc.proposal w u cst.extra.priv d msg sigs =
      messageViewProof pc u false sp.extra.priv d msg sigs)
    (hint : kc.interrupt = ChainImplementation.viewInterrupt ctx w)
    (hsize : d < sp.size)
    (hdec : ProofDecodes sp.node)
    (hleft : kc.left () = AbstractChain.leftAt ctx.toReads w)
    (hvpr : ∀ u msg sigs, apc.vproof w u cst.extra.priv d msg sigs =
      pc.vproof u sp.extra.priv d msg sigs) :
    (interpretViewNode (nextNodeLocal pc crypto vcodec sp trk)).accepted =
      (AbstractChain.nextViewNode apc crypto cst time tr w
        (interpretViewNode sp.node)).accepted := by
  rw [nextViewNode_accepted apc crypto cst time tr w _ ht]
  have hx : (nextNodeLocal pc crypto vcodec sp trk).vproof =
      nextNodeViewProof pc crypto sp trk := by
    rw [ViewStep.nextNodeLocal_vproof, hk]
  cases hv : sp.node.vproof with
  | some q =>
    have hq := hdec q hv
    have hkeep := ViewStep.nextNodeViewProof_keep pc crypto sp trk
      (by simp [hv])
    simp only [interpretViewNode, hx, hkeep, hv, Option.bind_some, hq,
      ite_true]
  | none =>
    have hacc : (interpretViewNode sp.node).accepted = none := by
      simp [interpretViewNode, hv]
    rw [hacc]
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
    have hv' : sp.node.vproof.isSome = false := by simp [hv]
    rw [show (interpretViewNode (nextNodeLocal pc crypto vcodec sp trk)).accepted
        = (nextNodeLocal pc crypto vcodec sp trk).vproof.bind
          (fun v => AbstractChain.proposalBlock v.1) from rfl, hx]
    unfold nextNodeViewProof
    rw [hk]
    simp only [hv', Bool.false_eq_true, ite_false, hv]
    cases lw with
    | timeout t =>
      have hl := htime t rfl
      subst hl
      have hown : AbstractChain.ownProposal apc crypto cst.extra.priv
          (interpretViewNode sp.node) tr w = none := by
        simp [AbstractChain.ownProposal, ht, AbstractChain.ProposeSeen,
          AbstractChain.SeesInterrupt, AbstractChain.EntryVoteStep,
          AbstractChain.voteEntry, EnumeratedNetwork.transitionEvent]
      have hnoacc : ¬ AbstractChain.AdoptStep apc cst.extra.priv ctx.toReads
          (interpretViewNode sp.node) d
          (EnumeratedNetwork.transitionEvent crypto tr.base) w := by
        rintro ⟨⟨-, h⟩, -⟩
        rw [ht] at h
        simp [AbstractChain.acceptPay, EnumeratedNetwork.transitionEvent] at h
      rw [hown]
      dsimp only
      rw [if_neg hnoacc]
      simp
    | interrupt =>
      have hs := hsee rfl
      have hap : AbstractChain.acceptPay apc cst.extra.priv ctx.toReads d
          (EnumeratedNetwork.transitionEvent crypto tr.base) w = none := by
        rw [ht]
        cases l with
        | timeout t => simp [AbstractChain.SeesInterrupt] at hs
        | interrupt => simp [AbstractChain.acceptPay, EnumeratedNetwork.transitionEvent]
        | message cr src msg ps =>
          simp only [AbstractChain.SeesInterrupt] at hs
          cases hmv : apc.msgView msg with
          | none => rw [hmv] at hs; exact absurd hs (by simp)
          | some v =>
            rw [hmv] at hs
            have hne : ¬ apc.msgView msg = some w := by
              rw [hmv]; intro h; cases h; exact hs.1 rfl
            show (if apc.msgView msg = some w then _ else none) = none
            rw [if_neg hne]
      have hnoacc : ¬ AbstractChain.AdoptStep apc cst.extra.priv ctx.toReads
          (interpretViewNode sp.node) d
          (EnumeratedNetwork.transitionEvent crypto tr.base) w := by
        rintro ⟨⟨-, h⟩, -⟩
        rw [hap] at h
        cases h
      have hown0 : AbstractChain.ownProposal apc crypto cst.extra.priv
          (interpretViewNode sp.node) tr w =
          match ctx.interrupt () with
          | .propose w' b _ _ => if w' = w then some b else none
          | _ => none := by
        unfold AbstractChain.ownProposal
        rw [ht]
        exact if_pos (Or.inl hs)
      rw [hint]
      cases hci : ctx.interrupt () with
      | propose w' b qc e =>
        rw [hci] at hown0
        by_cases hw : w' = w
        · subst hw
          have hwk : InterruptWakeTransitionOk pc crypto sp trk := by
            simp [InterruptWakeTransitionOk, hk, hsize, hv, hint,
              ChainImplementation.viewInterrupt, hci]
          rw [hown0]
          simp [hwk, ChainImplementation.viewInterrupt, hci,
            AbstractChain.proposalBlock,
            HotStuffBlock.decodeProposal_encodeProposal]
        · rw [hown0]
          simp only [hw, ite_false]
          rw [if_neg hnoacc]
          simp [ChainImplementation.viewInterrupt, hci, hw]
      | wake w' e =>
        rw [hci] at hown0
        rw [hown0]
        dsimp only
        rw [if_neg hnoacc]
        simp only [ChainImplementation.viewInterrupt, hci]
        split_ifs <;> simp
      | noop =>
        rw [hci] at hown0
        rw [hown0]
        dsimp only
        rw [if_neg hnoacc]
        simp [ChainImplementation.viewInterrupt, hci]
    | message cr src msg ps =>
      obtain ⟨hl, hmv⟩ := hmsg cr src msg ps rfl
      subst hl
      have hvt := hvote cr src msg ps rfl
      by_cases hwk : InterruptWakeTransitionOk pc crypto sp trk
      ·
        have hve : VoteEntersOnStep pc crypto sp trk := by
          have h := hwk; unfold InterruptWakeTransitionOk at h; rw [hk] at h
          exact h.2.2.1
        have hpi : match kc.interrupt () with
            | .propose .. => True | _ => False := by
          have h := hwk; unfold InterruptWakeTransitionOk at h; rw [hk] at h
          exact h.2.2.2
        have hps := hvt.mp hve
        rw [ht] at hps
        rw [hint] at hpi
        cases hci : ctx.interrupt () with
        | propose w' b qc e =>
          by_cases hw : w' = w
          · subst hw
            have hown : AbstractChain.ownProposal apc crypto cst.extra.priv
                (interpretViewNode sp.node) tr w' = some b := by
              unfold AbstractChain.ownProposal
              rw [ht]
              simp [AbstractChain.ProposeSeen, hps, hci]
            rw [hown]
            simp [hwk, hint, ChainImplementation.viewInterrupt, hci,
              AbstractChain.proposalBlock,
              HotStuffBlock.decodeProposal_encodeProposal]
          · exfalso; simp [ChainImplementation.viewInterrupt, hci, hw] at hpi
        | wake w' e =>
          exfalso; simp only [ChainImplementation.viewInterrupt, hci] at hpi
          (try split_ifs at hpi) <;> exact hpi
        | noop =>
          exfalso; simp only [ChainImplementation.viewInterrupt, hci] at hpi
      have hev : EnumeratedNetwork.transitionEvent crypto tr.base =
          .message msg (EnumeratedNetwork.signMessages crypto ps src) := by
        rw [ht]; rfl
      have hevk : EnumeratedNetwork.transitionEvent crypto
          (EnumeratedNetwork.Transition.local_ d kc
            (EnumeratedNetwork.LocalTransition.message cr src msg ps)) =
          .message msg (EnumeratedNetwork.signMessages crypto ps src) := rfl
      have hown : AbstractChain.ownProposal apc crypto cst.extra.priv
          (interpretViewNode sp.node) tr w = none := by
        unfold AbstractChain.ownProposal
        rw [ht]
        dsimp only
        split_ifs with hps
        · cases hci : ctx.interrupt () with
          | propose w' b qc e =>
            dsimp only
            split_ifs with hw
            · subst hw
              exfalso
              apply hwk
              have hse : ¬ AbstractChain.SeesInterrupt apc ctx
                  (.message cr src msg ps) w' := by
                simp [AbstractChain.SeesInterrupt, hmv]
              have hve : VoteEntersOnStep pc crypto sp trk :=
                hvt.mpr (by rw [ht]; exact hps.resolve_left hse)
              simp [InterruptWakeTransitionOk, hk, hsize, hv, hve, hint,
                ChainImplementation.viewInterrupt, hci]
            · rfl
          | wake _ _ => rfl
          | noop => rfl
        · rfl
      rw [hown]
      dsimp only
      simp only [hwk, ite_false, hevk, Option.isSome_none, Bool.false_eq_true]
      rw [hev]
      generalize EnumeratedNetwork.signMessages crypto ps src = sigs
      have hstop : (decide (¬NotStopped sp.node kc) = false) ↔
          AbstractChain.NotStopped (interpretViewNode sp.node) ctx.toReads w := by
        simp [NotStopped, AbstractChain.NotStopped, interpretViewNode, hleft]
      have hcar : AbstractChain.CarriesProposal apc cst.extra.priv ctx.toReads d
          (.message msg sigs) w =
          vproofUnseals pc kc.unseal_ sp.extra.priv d msg sigs := by
        simp only [AbstractChain.CarriesProposal, vproofUnseals, hvpr, ← hun]
        cases pc.vproof kc.unseal_ sp.extra.priv d msg sigs <;> rfl
      have hpay : AbstractChain.acceptPay apc cst.extra.priv ctx.toReads d
          (.message msg sigs) w =
          messageViewProof pc kc.unseal_ false sp.extra.priv d msg sigs := by
        simp only [AbstractChain.acceptPay, hmv, ite_true, hprop, ← hun]
        cases hm0 : messageViewProof pc kc.unseal_ false sp.extra.priv d msg sigs with
        | none => rfl
        | some p => simp [(messageViewProof_unstop pc _ _ _ _ _ _ p hm0).2]
      have hadopt : AbstractChain.AdoptStep apc cst.extra.priv ctx.toReads
          (interpretViewNode sp.node) d (.message msg sigs) w ↔
          ((messageViewProof pc kc.unseal_ false sp.extra.priv d msg sigs).isSome
              = true ∧
            (decide (¬NotStopped sp.node kc) = false ∨
              vproofUnseals pc kc.unseal_ sp.extra.priv d msg sigs = true)) := by
        unfold AbstractChain.AdoptStep AbstractChain.AcceptStep
        rw [hpay, hcar, ← hstop]
        simp [hacc]
      rw [messageViewProof_stop pc kc.unseal_ _ sp.extra.priv]
      by_cases hA : AbstractChain.AdoptStep apc cst.extra.priv ctx.toReads
          (interpretViewNode sp.node) d (.message msg sigs) w
      · obtain ⟨h1, h2⟩ := hadopt.mp hA
        rw [if_pos hA, if_pos h2, hpay]
        obtain ⟨p, hm⟩ := Option.isSome_iff_exists.mp h1
        simp only [hm, Option.bind_some]
      · rw [if_neg hA]
        by_cases h2 : (decide (¬NotStopped sp.node kc) = false ∨
            vproofUnseals pc kc.unseal_ sp.extra.priv d msg sigs = true)
        · rw [if_pos h2]
          cases hm : messageViewProof pc kc.unseal_ false sp.extra.priv d msg sigs with
          | none => simp
          | some p => exact absurd (hadopt.mpr ⟨by simp [hm], h2⟩) hA
        · rw [if_neg h2]
          simp

end ViewLevel

end RefNode

end ChainRestriction
