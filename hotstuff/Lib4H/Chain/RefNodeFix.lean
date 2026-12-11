import Lib4H.Chain.RefNodeMore

open Runtime (NodeID Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace RefNodeFix

variable {P M Nonce : Type}

open AbstractHotStuffView

theorem entry_step' {Pr : Type} (pc : PrivateCall P)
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
    (hent : ∀ msg sigs, apc.entry w cst.extra.priv d msg sigs =
      pc.eproof sp.extra.priv d msg sigs)
    (hchk : ∀ p, kc.checkEntry p () = apc.checkEntry cst.extra.priv w p)
    (hint : kc.interrupt = ChainImplementation.viewInterrupt ctx w)
    (hdec : ProofDecodes sp.node)
    (henter : ∀ cr src msg ps, l = .message cr src msg ps →
      apc.msgView msg = some w →
      tr.abs.enter = decide
        ((nextNodeLocal pc crypto vcodec sp trk).eproof.isSome = true ∧
          (nextNodeLocal pc crypto vcodec sp trk).eproof =
            AbstractChain.voteEntry apc cst.extra.priv d
              (EnumeratedNetwork.transitionEvent crypto tr.base) w)) :
    (interpretViewNode (nextNodeLocal pc crypto vcodec sp trk)).entry =
      (AbstractChain.nextViewNode apc crypto cst time tr w
        (interpretViewNode sp.node)).entry := by
  rw [RefNodeMore.nextViewNode_entry apc crypto cst time tr w _ ht]
  show (nextNodeLocal pc crypto vcodec sp trk).eproof = _
  rw [RefNode.nextNodeLocal_eproof pc crypto vcodec sp trk hk] at henter ⊢
  unfold nextNodeEntryProof at henter ⊢
  rw [hk] at henter ⊢
  cases he : sp.node.eproof with
  | some e => simp [interpretViewNode, he]
  | none =>
    simp only [interpretViewNode, he, Option.isSome_none, Bool.false_eq_true,
      ite_false] at henter ⊢
    cases lw with
    | timeout t =>
      have hl := htime t rfl
      subst hl
      rw [ht]
      simp [AbstractChain.SeesInterrupt, AbstractChain.acceptPay,
        AbstractChain.EntryVoteStep, AbstractChain.voteEntry,
        EnumeratedNetwork.transitionEvent]
    | interrupt =>
      dsimp only
      rw [if_pos (hsee rfl)]
      simp only [hint, ChainImplementation.viewInterrupt]
      cases ctx.interrupt () with
      | propose w' b qc e =>
        by_cases hw : w' = w
        · subst hw
          simp [AbstractChain.interruptEntry, proposalEntry,
            HotStuffBlock.decodeProposal_encodeProposal]
        · simp [AbstractChain.interruptEntry, hw]
      | wake w' e =>
        by_cases hw : w' = w
        · subst hw; simp [AbstractChain.interruptEntry]
        · simp [AbstractChain.interruptEntry, hw]
      | noop => simp [AbstractChain.interruptEntry]
    | message cr src msg ps =>
      obtain ⟨hl, hmv⟩ := hmsg cr src msg ps rfl
      subst hl
      have hen := henter cr src msg ps rfl hmv
      have hns : ¬ AbstractChain.SeesInterrupt apc ctx
          (.message cr src msg ps) w := by
        simp [AbstractChain.SeesInterrupt, hmv]
      rw [if_neg hns]
      have hev : EnumeratedNetwork.transitionEvent crypto tr.base =
          .message msg (EnumeratedNetwork.signMessages crypto ps src) := by
        rw [ht]; rfl
      have hevk : EnumeratedNetwork.transitionEvent crypto
          (EnumeratedNetwork.Transition.local_ d kc
            (EnumeratedNetwork.LocalTransition.message cr src msg ps)) =
          .message msg (EnumeratedNetwork.signMessages crypto ps src) := rfl
      rw [hev] at hen ⊢
      simp only [hevk] at hen ⊢
      generalize EnumeratedNetwork.signMessages crypto ps src = sigs at hen ⊢
      have hrentry : (if sp.node.vproof.isNone = true then
            (messageViewProof pc kc.unseal_ false sp.extra.priv d msg sigs).bind
              proposalEntry else none) =
          (if (sp.node.vproof.bind fun v =>
                AbstractChain.proposalBlock v.1).isNone ∧
              ((AbstractChain.acceptPay apc cst.extra.priv ctx.toReads d
                (.message msg sigs) w).bind fun p =>
                  (HotStuffBlock.decodeProposal p).map (·.entry)).isSome then
            (AbstractChain.acceptPay apc cst.extra.priv ctx.toReads d
                (.message msg sigs) w).bind fun p =>
                  (HotStuffBlock.decodeProposal p).map (·.entry)
          else none) := by
        cases hv : sp.node.vproof with
        | some q =>
          have hq := hdec q hv
          have hq' : AbstractChain.proposalBlock q.1 ≠ none := by
            intro h; simp [h] at hq
          simp [hq']
        | none =>
          cases hm : messageViewProof pc kc.unseal_ false sp.extra.priv d msg
              sigs with
          | none =>
            have hpay : AbstractChain.acceptPay apc cst.extra.priv ctx.toReads d
                (.message msg sigs) w = none := by
              simp only [AbstractChain.acceptPay, hmv, ite_true, hprop, ← hun,
                hm]
            simp [hpay]
          | some p =>
            have hu := messageViewProof_unseals pc _ _ _ _ _ _ p hm
            have hpay : AbstractChain.acceptPay apc cst.extra.priv ctx.toReads d
                (.message msg sigs) w = some p := by
              simp only [AbstractChain.acceptPay, hmv, ite_true, hprop, ← hun,
                hm, hu]
            simp only [hpay, Option.bind_some, Option.bind_none,
              Option.isNone_none, proposalEntry]
            generalize Option.map (fun x => x.entry)
              (HotStuffBlock.decodeProposal p) = o
            cases o <;> simp
      rw [hrentry] at hen ⊢
      by_cases hc : (sp.node.vproof.bind fun v =>
            AbstractChain.proposalBlock v.1).isNone = true ∧
          ((AbstractChain.acceptPay apc cst.extra.priv ctx.toReads d
            (.message msg sigs) w).bind fun p =>
              (HotStuffBlock.decodeProposal p).map (·.entry)).isSome = true
      · rw [if_pos hc, if_pos hc]
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hc.2
        rw [hx]
      · rw [if_neg hc, if_neg hc] at *
        dsimp only at hen ⊢
        cases hp : pc.eproof sp.extra.priv d msg sigs with
        | none =>
          have hve : AbstractChain.voteEntry apc cst.extra.priv d
              (.message msg sigs) w = none := by
            simp only [AbstractChain.voteEntry, hmv, ite_true, hent, hp]
          simp [AbstractChain.EntryVoteStep, hve]
        | some p =>
          have hve : AbstractChain.voteEntry apc cst.extra.priv d
              (.message msg sigs) w =
              if apc.checkEntry cst.extra.priv w p then some p else none := by
            simp only [AbstractChain.voteEntry, hmv, ite_true, hent, hp]
          rw [hp, hve] at hen
          simp only [hchk] at hen ⊢
          cases hck : apc.checkEntry cst.extra.priv w p with
          | true =>
            simp only [hck, ite_true, Option.isSome_some, and_self, decide_true] at hen hve ⊢
            rw [if_pos (by simp [AbstractChain.EntryVoteStep, hve]), hve]
          | false =>
            simp [AbstractChain.EntryVoteStep, hve, hck]

theorem nextNodeLocal_ccert (pc : PrivateCall P) (crypto : Cryptosystem Nonce)
    (vcodec : Codec.Bytes M) (sp : StateProxy P)
    (trk : AbstractHotStuffView.Transition P Nonce)
    {d : NodeID} {kc : HotStuffViewAPI.Context}
    {lw : EnumeratedNetwork.LocalTransition Nonce}
    (hk : trk.base = .local_ d kc lw) :
    (nextNodeLocal pc crypto vcodec sp trk).ccert =
      if CommitReceiveTransitionOk vcodec pc sp d
          (EnumeratedNetwork.transitionEvent crypto trk.base) kc.unseal_ then
        match EnumeratedNetwork.transitionEvent crypto trk.base with
        | .message msg sigs =>
          some ({ (pc.commit (HotStuffRoundAPI.checkViewProof kc.unseal_)
              sp.extra.priv d msg sigs).get!.1 with view := sp.extra.params.view },
            sp.extra.send.get!.1)
        | _ => sp.node.ccert
      else sp.node.ccert := by
  unfold nextNodeLocal
  generalize EnumeratedNetwork.transitionEvent crypto trk.base = evt
  rw [hk]
  dsimp only
  by_cases hc : CommitReceiveTransitionOk vcodec pc sp d evt kc.unseal_
  · rw [if_pos hc, if_pos hc]
    cases evt <;> rfl
  · rw [if_neg hc, if_neg hc]
    (repeat' split) <;> rfl

theorem nextViewNode_commit {Pr : Type} (apc : AbstractChain.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (cst : AbstractChain.State Pr)
    (time : Runtime.Time) (tr : AbstractChain.Transition Pr Nonce) (w : View)
    (vn : AbstractChain.ViewNode) {d : NodeID} {ctx : ChainAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (ht : tr.base = .local_ d ctx l) :
    (AbstractChain.nextViewNode apc crypto cst time tr w vn).commit =
      if AbstractChain.CommitStep apc cst.extra ctx.toReads vn d
          (EnumeratedNetwork.transitionEvent crypto tr.base) w then
        AbstractChain.commitCert apc cst.extra.priv ctx.toReads d
          (EnumeratedNetwork.transitionEvent crypto tr.base) w
      else vn.commit := by
  obtain ⟨base, abs⟩ := tr
  simp only at ht
  subst ht
  rfl

theorem commit_step {Pr : Type} (pc : PrivateCall P)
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
    (hcorr : ∀ msg sigs, apc.msgView msg = some w →
      (AbstractChain.CommitStep apc cst.extra ctx.toReads
          (interpretViewNode sp.node) d (.message msg sigs) w ↔
        CommitReceiveTransitionOk vcodec pc sp d (.message msg sigs)
          (AbstractChain.unsealAt apc cst.extra.priv ctx.toReads w))) :
    (interpretViewNode (nextNodeLocal pc crypto vcodec sp trk)).commit =
      (AbstractChain.nextViewNode apc crypto cst time tr w
        (interpretViewNode sp.node)).commit := by
  rw [nextViewNode_commit apc crypto cst time tr w _ ht]
  show (nextNodeLocal pc crypto vcodec sp trk).ccert = _
  rw [nextNodeLocal_ccert pc crypto vcodec sp trk hk, hk, ht]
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
    rw [hev, hevk]
    generalize EnumeratedNetwork.signMessages crypto ps src = sigs
    have hc := hcorr msg sigs hmv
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

end RefNodeFix

end ChainRestriction
