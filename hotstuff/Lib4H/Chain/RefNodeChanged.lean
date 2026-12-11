import Lib4H.Chain.RefNodeMore

open Runtime (NodeID Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical
namespace ChainRestriction
namespace RefNodeChanged
variable {P M Nonce : Type}
open AbstractHotStuffView

theorem nvrecv_mono (pc : PrivateCall P) (crypto : Cryptosystem Nonce)
    (vcodec : Codec.Bytes M) (sp : StateProxy P)
    (trk : AbstractHotStuffView.Transition P Nonce)
    {d : NodeID} {kc : HotStuffViewAPI.Context}
    {lw : EnumeratedNetwork.LocalTransition Nonce}
    (hk : trk.base = .local_ d kc lw) (h : sp.node.nvrecv = true) :
    (nextNodeLocal pc crypto vcodec sp trk).nvrecv = true := by
  simp only [nextNodeLocal, hk]
  split_ifs <;> (try split) <;> (try split_ifs) <;> simp [h]

theorem nvrecv_nonmsg (pc : PrivateCall P) (crypto : Cryptosystem Nonce)
    (vcodec : Codec.Bytes M) (sp : StateProxy P)
    (trk : AbstractHotStuffView.Transition P Nonce)
    {d : NodeID} {kc : HotStuffViewAPI.Context}
    {lw : EnumeratedNetwork.LocalTransition Nonce}
    (hk : trk.base = .local_ d kc lw)
    (hnm : ∀ cr src msg ps, lw ≠ .message cr src msg ps) :
    (nextNodeLocal pc crypto vcodec sp trk).nvrecv = sp.node.nvrecv := by
  cases lw with
  | message cr src msg ps => exact absurd rfl (hnm cr src msg ps)
  | timeout t =>
    simp only [nextNodeLocal, hk]
    split_ifs <;> (try split) <;> (try split_ifs) <;> simp_all [EnumeratedNetwork.transitionEvent]
  | interrupt =>
    simp only [nextNodeLocal, hk]
    split_ifs <;> (try split) <;> (try split_ifs) <;> simp_all [EnumeratedNetwork.transitionEvent]

theorem nvrecv_rise_msg (pc : PrivateCall P) (crypto : Cryptosystem Nonce)
    (vcodec : Codec.Bytes M) (sp : StateProxy P)
    (trk : AbstractHotStuffView.Transition P Nonce)
    {d : NodeID} {kc : HotStuffViewAPI.Context}
    {lw : EnumeratedNetwork.LocalTransition Nonce}
    (hk : trk.base = .local_ d kc lw) (h0 : sp.node.nvrecv = false)
    (h1 : (nextNodeLocal pc crypto vcodec sp trk).nvrecv = true) :
    (∃ cr src msg ps, lw = .message cr src msg ps) ∧
    NewViewReceiveTransitionOk vcodec pc sp d
      (EnumeratedNetwork.transitionEvent crypto trk.base) kc.unseal_ kc.checkEntry
      kc.checkEarlierCertificate := by
  have hm : ∃ cr src msg ps, lw = .message cr src msg ps := by
    by_contra hc
    push_neg at hc
    have := nvrecv_nonmsg pc crypto vcodec sp trk hk hc
    rw [h0] at this; rw [this] at h1; cases h1
  refine ⟨hm, ?_⟩
  obtain ⟨cr, src, msg, ps, rfl⟩ := hm
  by_contra hNV
  simp only [nextNodeLocal, hk] at h1
  split_ifs at h1 <;> (try split at h1) <;> (try split_ifs at h1) <;> simp_all

theorem nextViewNode_changed {Pr : Type} (apc : AbstractChain.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (cst : AbstractChain.State Pr)
    (time : Runtime.Time) (tr : AbstractChain.Transition Pr Nonce) (w : View)
    (vn : AbstractChain.ViewNode) {d : NodeID} {ctx : ChainAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (ht : tr.base = .local_ d ctx l) :
    (AbstractChain.nextViewNode apc crypto cst time tr w vn).changed =
      (vn.changed || decide (AbstractChain.ViewChangeStep apc cst.extra.priv
          ctx.toReads d (EnumeratedNetwork.transitionEvent crypto tr.base) w ∧
        tr.abs.changed w = true)) := by
  obtain ⟨base, abs⟩ := tr
  simp only at ht
  subst ht
  rfl

theorem changed_step {Pr : Type} (pc : PrivateCall P)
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
    (hchanged : tr.abs.changed w = (nextNodeLocal pc crypto vcodec sp trk).nvrecv)
    (hvc : sp.node.nvrecv = false →
      (nextNodeLocal pc crypto vcodec sp trk).nvrecv = true →
      AbstractChain.ViewChangeStep apc cst.extra.priv ctx.toReads d
        (EnumeratedNetwork.transitionEvent crypto tr.base) w) :
    (interpretViewNode (nextNodeLocal pc crypto vcodec sp trk)).changed =
      (AbstractChain.nextViewNode apc crypto cst time tr w
        (interpretViewNode sp.node)).changed := by
  rw [nextViewNode_changed apc crypto cst time tr w _ ht, hchanged]
  simp only [interpretViewNode]
  have hmono := nvrecv_mono pc crypto vcodec sp trk hk
  cases lw with
  | message cr src msg ps =>
    cases hn : sp.node.nvrecv
    · cases h1 : (nextNodeLocal pc crypto vcodec sp trk).nvrecv
      · simp
      · simp [hvc hn h1]
    · simp [hmono hn]
  | timeout t =>
    rw [nvrecv_nonmsg pc crypto vcodec sp trk hk (by intros; simp)]
    cases sp.node.nvrecv <;> simp
  | interrupt =>
    rw [nvrecv_nonmsg pc crypto vcodec sp trk hk (by intros; simp)]
    cases sp.node.nvrecv <;> simp
end RefNodeChanged
end ChainRestriction
