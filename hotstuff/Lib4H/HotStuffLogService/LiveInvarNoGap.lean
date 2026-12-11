import Lib4H.HotStuffLogService.InvarCover
import Lib4H.HotStuffLogService.InvarEntry
import Lib4H.HotStuffLogService.Measure

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace LiveInvarNoGap

def NodeGap (node : AbstractChain.Node) : Prop :=
  ∀ u, (((node.views u).commit).isSome = true ∨ (node.views u).changed = true) →
    ∃ u', u < u' ∧ ((node.views u').entry).isSome = true

theorem nvn_entry_keep {Private Nonce : Type}
    (pcall : AbstractChain.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : AbstractChain.State Private) (time : Time)
    (tr : AbstractChain.Transition Private Nonce) (w : View)
    (vn : AbstractChain.ViewNode) (h : vn.entry.isSome = true) :
    (AbstractChain.nextViewNode pcall crypto st time tr w vn).entry =
      vn.entry := by
  unfold AbstractChain.nextViewNode
  split
  · rfl
  · simp [h]

theorem nvn_entry_of_interrupt {Private Nonce : Type}
    (pcall : AbstractChain.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : AbstractChain.State Private) (time : Time)
    (tr : AbstractChain.Transition Private Nonce) (w : View)
    (vn : AbstractChain.ViewNode) {id : NodeID} {ctx : ChainAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : tr.base = .local_ id ctx l)
    (hs : AbstractChain.SeesInterrupt pcall ctx l w)
    (he : (AbstractChain.interruptEntry (ctx.interrupt ()) w).isSome = true) :
    ((AbstractChain.nextViewNode pcall crypto st time tr w vn).entry).isSome =
      true := by
  by_cases h : vn.entry.isSome = true
  · rw [nvn_entry_keep pcall crypto st time tr w vn h]; exact h
  · unfold AbstractChain.nextViewNode
    simp only [hb]
    simp [h, hs, he]

theorem viewChangeStep_of_changed {Private Nonce : Type}
    (pcall : AbstractChain.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (st : AbstractChain.State Private)
    (tr : AbstractChain.Transition Private Nonce) (node : AbstractChain.Node)
    {id : NodeID} {ctx : ChainAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : tr.base = .local_ id ctx l) (u : View)
    (h1 : ((AbstractChain.nextNodeLocal pcall crypto st node tr).views u).changed
      = true)
    (h0 : (node.views u).changed = false) :
    AbstractChain.ViewChangeStep pcall st.extra.priv ctx.toReads id
      (EnumeratedNetwork.transitionEvent crypto tr.base) u := by
  obtain ⟨base, abs⟩ := tr
  simp only at hb
  subst hb
  simp only [AbstractChain.nextNodeLocal, AbstractChain.nextViewNode, h0,
    Bool.false_or, decide_eq_true_eq] at h1
  exact h1.1

def ChainNoGap {P1 P2 : Type} (st : State P1 P2) : Prop :=
  ∀ id node, HonestNode st.nodes id node → NodeGap node.first.first

theorem chainNoGap_init {M CS P1 P2 : Type}
    {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) : ChainNoGap st := by
  intro id node hn u hu
  rw [(node_init hi hn).1] at hu
  simp [AbstractChain.initNode, AbstractChain.initViewNode] at hu

theorem decided_of_committed {P1 : Type} (extra : AbstractChain.ExtraState P1)
    (hsafe : ChainSafe extra) {u : View} (hc : extra.committed u = true) :
    ∃ b, extra.certified u = some b ∧ DecidedBlock extra b.height b := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hsafe.2.2 u (Or.inr hc))
  exact ⟨b, hb, u, b, u, hc, hb, hb, AbstractChain.Extends.refl u b, rfl⟩

end LiveInvarNoGap

end HotStuffLogServiceRestriction
