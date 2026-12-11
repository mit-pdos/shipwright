import Lib4H.Chain.RefNode

open Runtime (NodeID Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace RefNodeMore

variable {P M Nonce : Type}

open AbstractHotStuffView

theorem reachesView_of_links {Pr : Type} (apc : AbstractChain.PrivateCall Pr)
    (ctx : ChainAPI.Context) (w : View)
    {l lw : EnumeratedNetwork.LocalTransition Nonce}
    (hmsg : ∀ cr src msg ps, lw = .message cr src msg ps →
      l = lw ∧ apc.msgView msg = some w)
    (htime : ∀ t, lw = .timeout t → l = lw)
    (hsee : lw = .interrupt → AbstractChain.SeesInterrupt apc ctx l w) :
    AbstractChain.ReachesView apc ctx l w := by
  cases lw with
  | timeout t => rw [htime t rfl]; trivial
  | message cr src msg ps =>
    obtain ⟨hl, hmv⟩ := hmsg cr src msg ps rfl
    subst hl
    exact Or.inl hmv
  | interrupt =>
    have hs := hsee rfl
    cases l with
    | timeout _ => trivial
    | interrupt => exact hs
    | message _ _ _ _ => exact Or.inr hs

theorem nextViewNode_voted {Pr : Type} (apc : AbstractChain.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (cst : AbstractChain.State Pr)
    (time : Runtime.Time) (tr : AbstractChain.Transition Pr Nonce) (w : View)
    (vn : AbstractChain.ViewNode) {d : NodeID} {ctx : ChainAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (ht : tr.base = .local_ d ctx l) :
    (AbstractChain.nextViewNode apc crypto cst time tr w vn).voted =
      (vn.voted || decide (AbstractChain.VoteStep apc ctx l vn w ∧
        (AbstractChain.nextViewNode apc crypto cst time tr w vn).accepted.isSome
          = true ∧
        (AbstractChain.votePay apc cst.extra.priv ctx.toReads d
          (EnumeratedNetwork.transitionEvent crypto tr.base) w).isSome = true ∧
        tr.abs.voted w = true)) := by
  obtain ⟨base, abs⟩ := tr
  simp only at ht
  subst ht
  rfl

theorem nextViewNode_vote {Pr : Type} (apc : AbstractChain.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (cst : AbstractChain.State Pr)
    (time : Runtime.Time) (tr : AbstractChain.Transition Pr Nonce) (w : View)
    (vn : AbstractChain.ViewNode) {d : NodeID} {ctx : ChainAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (ht : tr.base = .local_ d ctx l) :
    (AbstractChain.nextViewNode apc crypto cst time tr w vn).vote =
      if ¬ vn.voted = true ∧
          (AbstractChain.nextViewNode apc crypto cst time tr w vn).voted = true
      then AbstractChain.votePay apc cst.extra.priv ctx.toReads d
        (EnumeratedNetwork.transitionEvent crypto tr.base) w
      else vn.vote := by
  obtain ⟨base, abs⟩ := tr
  simp only at ht
  subst ht
  rfl

theorem votePay_step {Pr : Type} (pc : PrivateCall P)
    (apc : AbstractChain.PrivateCall Pr) (crypto : Cryptosystem Nonce)
    (vcodec : Codec.Bytes M) (sp : StateProxy P)
    (trk : AbstractHotStuffView.Transition P Nonce)
    (cst : AbstractChain.State Pr)
    (tr : AbstractChain.Transition Pr Nonce) (w : View)
    {d : NodeID} {ctx : ChainAPI.Context} {kc : HotStuffViewAPI.Context}
    {l lw : EnumeratedNetwork.LocalTransition Nonce}
    (ht : tr.base = .local_ d ctx l) (hk : trk.base = .local_ d kc lw)
    (hmsg : ∀ cr src msg ps, lw = .message cr src msg ps →
      l = lw ∧ apc.msgView msg = some w)
    (hun : kc.unseal_ = AbstractChain.unsealAt apc cst.extra.priv ctx.toReads w)
    (hpprop : ∀ u msg sigs, apc.pproof w u cst.extra.priv d msg sigs =
      pc.pproof u sp.extra.priv d msg sigs)
    {val : ViewValue} {pay : ViewProof} (h0 : sp.node.pvote = none)
    (hp : (nextNodeLocal pc crypto vcodec sp trk).pvote = some (val, pay)) :
    AbstractChain.votePay apc cst.extra.priv ctx.toReads d
      (EnumeratedNetwork.transitionEvent crypto tr.base) w = some pay := by
  obtain ⟨d', kc', lw', msg, sigs, hb, he, hpp⟩ :=
    ViewStep.nextNodeLocal_pvote_msg pc crypto vcodec sp trk h0 hp
  rcases ViewStep.nextNodeLocal_pvote_cases pc crypto vcodec sp trk with
    h | ⟨-, val', pay', hp', -, d'', c'', l'', hb', hu, -⟩
  · rw [h, h0] at hp; cases hp
  rw [hp] at hp'
  simp only [Option.some.injEq, Prod.mk.injEq] at hp'
  obtain ⟨-, rfl⟩ := hp'
  rw [hk] at hb hb'
  simp only [EnumeratedNetwork.Transition.local_.injEq] at hb hb'
  obtain ⟨rfl, rfl, rfl⟩ := hb
  obtain ⟨rfl, rfl, rfl⟩ := hb'
  simp only at hpp hu
  rw [ht]
  rw [hk] at he
  cases lw with
  | message cr src msg' ps =>
    obtain ⟨rfl, hmv⟩ := hmsg _ _ _ _ rfl
    simp only [EnumeratedNetwork.transitionEvent] at he ⊢
    rw [he]
    have hmv' : apc.msgView msg = some w := by
      injection he with h1 _; rw [← h1]; exact hmv
    simp [AbstractChain.votePay, hmv', hpprop, ← hun, hpp, hu]
  | _ => simp [EnumeratedNetwork.transitionEvent] at he

theorem voted_step {Pr : Type} (pc : PrivateCall P)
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
    (hleft : kc.left () = AbstractChain.leftAt ctx.toReads w)
    (hun : kc.unseal_ = AbstractChain.unsealAt apc cst.extra.priv ctx.toReads w)
    (hpprop : ∀ u msg sigs, apc.pproof w u cst.extra.priv d msg sigs =
      pc.pproof u sp.extra.priv d msg sigs)
    (hdec' : ProofDecodes (nextNodeLocal pc crypto vcodec sp trk))
    (hacc : (interpretViewNode (nextNodeLocal pc crypto vcodec sp trk)).accepted =
      (AbstractChain.nextViewNode apc crypto cst time tr w
        (interpretViewNode sp.node)).accepted)
    (hvoted : tr.abs.voted w = (nextNodeLocal pc crypto vcodec sp trk).pvote.isSome) :
    (interpretViewNode (nextNodeLocal pc crypto vcodec sp trk)).voted =
      (AbstractChain.nextViewNode apc crypto cst time tr w
        (interpretViewNode sp.node)).voted := by
  rw [nextViewNode_voted apc crypto cst time tr w _ ht]
  show (nextNodeLocal pc crypto vcodec sp trk).pvote.isSome =
    (sp.node.pvote.isSome || _)
  rcases ViewStep.nextNodeLocal_pvote_cases pc crypto vcodec sp trk with
    h | ⟨h0, val, pay, hp, hvp, d', c', l', hb, -, -, -, hns⟩
  · rw [h] at hvoted ⊢
    cases hpo : sp.node.pvote with
    | some _ => simp
    | none =>
      have hf : ¬ tr.abs.voted w = true := by rw [hvoted, hpo]; simp
      simp [hf]
  · have hvp' := votePay_step pc apc crypto vcodec sp trk cst tr w ht hk hmsg
      hun hpprop h0 hp
    rw [hk] at hb
    simp only [EnumeratedNetwork.Transition.local_.injEq] at hb
    obtain ⟨rfl, rfl, rfl⟩ := hb
    have hreach := reachesView_of_links apc ctx w hmsg htime hsee
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hvp
    have hqd := hdec' q hq
    have hacc' : (AbstractChain.nextViewNode apc crypto cst time tr w
        (interpretViewNode sp.node)).accepted.isSome = true := by
      rw [← hacc]
      simp only [interpretViewNode, hq, Option.bind_some]
      exact hqd
    have hc : AbstractChain.VoteStep apc ctx l (interpretViewNode sp.node) w ∧
        (AbstractChain.nextViewNode apc crypto cst time tr w
          (interpretViewNode sp.node)).accepted.isSome = true ∧
        (AbstractChain.votePay apc cst.extra.priv ctx.toReads d
          (EnumeratedNetwork.transitionEvent crypto tr.base) w).isSome = true ∧
        tr.abs.voted w = true := by
      refine ⟨⟨hreach, by simp [interpretViewNode, h0], ?_, ?_⟩, hacc',
        by rw [hvp']; rfl, ?_⟩
      · simpa [interpretViewNode] using hns.1
      · rw [← hleft]; exact hns.2
      · rw [hvoted, hp]; rfl
    rw [hp, decide_eq_true hc]
    simp

theorem vote_step {Pr : Type} (pc : PrivateCall P)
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
    (hpprop : ∀ u msg sigs, apc.pproof w u cst.extra.priv d msg sigs =
      pc.pproof u sp.extra.priv d msg sigs)
    (hvot : (interpretViewNode (nextNodeLocal pc crypto vcodec sp trk)).voted =
      (AbstractChain.nextViewNode apc crypto cst time tr w
        (interpretViewNode sp.node)).voted) :
    (interpretViewNode (nextNodeLocal pc crypto vcodec sp trk)).vote =
      (AbstractChain.nextViewNode apc crypto cst time tr w
        (interpretViewNode sp.node)).vote := by
  rw [nextViewNode_vote apc crypto cst time tr w _ ht, ← hvot]
  show (nextNodeLocal pc crypto vcodec sp trk).pvote.map (·.2) =
    if ¬ sp.node.pvote.isSome = true ∧
        (nextNodeLocal pc crypto vcodec sp trk).pvote.isSome = true
    then _ else sp.node.pvote.map (·.2)
  rcases ViewStep.nextNodeLocal_pvote_cases pc crypto vcodec sp trk with
    h | ⟨h0, val, pay, hp, -⟩
  · rw [h]; simp
  · rw [hp, h0, votePay_step pc apc crypto vcodec sp trk cst tr w ht hk hmsg
      hun hpprop h0 hp]
    simp

theorem nextNodeLocal_start (pcall : PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (st : StateProxy P) (tr : AbstractHotStuffView.Transition P Nonce)
    {d : NodeID} {kc : HotStuffViewAPI.Context}
    {lw : EnumeratedNetwork.LocalTransition Nonce}
    (hb : tr.base = .local_ d kc lw) :
    (nextNodeLocal pcall crypto codec st tr).start =
      if st.node.eproof.isNone = true ∧
          (nextNodeEntryProof pcall crypto st tr).isSome = true then
        st.node.time else st.node.start := by
  generalize hx : nextNodeLocal pcall crypto codec st tr = x
  unfold nextNodeLocal at hx
  rw [hb] at hx
  simp only at hx
  generalize EnumeratedNetwork.transitionEvent crypto
      (EnumeratedNetwork.Transition.local_ d kc lw) = evt at hx
  split_ifs at hx
  all_goals (subst hx; (repeat' split) <;> first | rfl | contradiction)

theorem nextViewNode_start {Pr : Type} (apc : AbstractChain.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (cst : AbstractChain.State Pr)
    (time : Runtime.Time) (tr : AbstractChain.Transition Pr Nonce) (w : View)
    (vn : AbstractChain.ViewNode) {d : NodeID} {ctx : ChainAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (ht : tr.base = .local_ d ctx l) :
    (AbstractChain.nextViewNode apc crypto cst time tr w vn).start =
      if vn.entry.isNone ∧
          (AbstractChain.nextViewNode apc crypto cst time tr w vn).entry.isSome
        then time else vn.start := by
  obtain ⟨base, abs⟩ := tr
  simp only at ht
  subst ht
  rfl

theorem start_step {Pr : Type} (pc : PrivateCall P)
    (apc : AbstractChain.PrivateCall Pr) (crypto : Cryptosystem Nonce)
    (vcodec : Codec.Bytes M) (sp : StateProxy P)
    (trk : AbstractHotStuffView.Transition P Nonce)
    (cst : AbstractChain.State Pr) (time : Runtime.Time)
    (tr : AbstractChain.Transition Pr Nonce) (w : View)
    {d : NodeID} {ctx : ChainAPI.Context} {kc : HotStuffViewAPI.Context}
    {l lw : EnumeratedNetwork.LocalTransition Nonce}
    (ht : tr.base = .local_ d ctx l) (hk : trk.base = .local_ d kc lw)
    (htm : time = sp.node.time)
    (hentry : (interpretViewNode (nextNodeLocal pc crypto vcodec sp trk)).entry =
      (AbstractChain.nextViewNode apc crypto cst time tr w
        (interpretViewNode sp.node)).entry) :
    (interpretViewNode (nextNodeLocal pc crypto vcodec sp trk)).start =
      (AbstractChain.nextViewNode apc crypto cst time tr w
        (interpretViewNode sp.node)).start := by
  rw [nextViewNode_start apc crypto cst time tr w _ ht, ← hentry]
  show (nextNodeLocal pc crypto vcodec sp trk).start = if sp.node.eproof.isNone ∧
      (nextNodeLocal pc crypto vcodec sp trk).eproof.isSome then time
    else sp.node.start
  rw [nextNodeLocal_start pc crypto vcodec sp trk hk,
    RefNode.nextNodeLocal_eproof pc crypto vcodec sp trk hk, htm]

theorem nextViewNode_entry {Pr : Type} (apc : AbstractChain.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (cst : AbstractChain.State Pr)
    (time : Runtime.Time) (tr : AbstractChain.Transition Pr Nonce) (w : View)
    (vn : AbstractChain.ViewNode) {d : NodeID} {ctx : ChainAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (ht : tr.base = .local_ d ctx l) :
    (AbstractChain.nextViewNode apc crypto cst time tr w vn).entry =
      let evt := EnumeratedNetwork.transitionEvent crypto tr.base
      let pay := AbstractChain.acceptPay apc cst.extra.priv ctx.toReads d evt w
      if vn.entry.isSome then vn.entry
      else if AbstractChain.SeesInterrupt apc ctx l w then
        AbstractChain.interruptEntry (ctx.interrupt ()) w
      else if vn.accepted.isNone ∧
          (pay.bind fun p =>
            (HotStuffBlock.decodeProposal p).map (·.entry)).isSome then
        pay.bind fun p => (HotStuffBlock.decodeProposal p).map (·.entry)
      else if AbstractChain.EntryVoteStep apc cst.extra.priv d evt w then
        AbstractChain.voteEntry apc cst.extra.priv d evt w
      else vn.entry := by
  obtain ⟨base, abs⟩ := tr
  simp only at ht
  subst ht
  rfl

theorem entry_step {Pr : Type} (pc : PrivateCall P)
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
      tr.abs.enter = (nextNodeLocal pc crypto vcodec sp trk).eproof.isSome) :
    (interpretViewNode (nextNodeLocal pc crypto vcodec sp trk)).entry =
      (AbstractChain.nextViewNode apc crypto cst time tr w
        (interpretViewNode sp.node)).entry := by
  rw [nextViewNode_entry apc crypto cst time tr w _ ht]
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
      rw [hev]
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
          rw [hp] at hen
          simp only [hchk] at hen ⊢
          cases hck : apc.checkEntry cst.extra.priv w p with
          | true =>
            simp only [hck, ite_true, Option.isSome_some] at hen hve ⊢
            rw [if_pos (by simp [AbstractChain.EntryVoteStep, hve]), hve]
          | false =>
            simp [AbstractChain.EntryVoteStep, hve, hck]

end RefNodeMore

end ChainRestriction
