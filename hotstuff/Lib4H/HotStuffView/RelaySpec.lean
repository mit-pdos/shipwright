import Lib4H.HotStuffView.Extra

open Runtime (NodeID Time Event Signature)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractHotStuffView

variable {Private Message Nonce : Type}

theorem nextBase_entryreach (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce)
    (dest : NodeID) (ctx : HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ dest ctx l)
    (node : Node) (hdest : HonestNode st.nodes dest node) (d : NodeID) :
    (nextBase pcall crypto codec st tr).entryreach d =
      entryreachNext pcall crypto (proxy st node) tr d := by
  have hn := honestNode_iff_getElem!.mp hdest
  have hl : dest < st.nodes.length := by
    by_contra h
    rw [getElem!_neg st.nodes dest h] at hn
    cases hn
  have hg : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true :=
    ⟨hl, by rw [hn]; rfl⟩
  have hget : st.nodes[dest]!.get! = node := by rw [hn]; rfl
  rw [nextBase_old, hb]
  simp only [hg, not_true_eq_false, and_self, ↓reduceIte, hget]
  simp only [nextExtra, hb]

theorem isSome_of_bound {o : Option Time} {b : Time} (h : ∃ x ≤ b, o = some x) :
    o.isSome = true := by
  obtain ⟨x, -, hx⟩ := h
  rw [hx]; rfl

theorem le_of_bound {o : Option Time} {b : Time} (h : ∃ x ≤ b, o = some x) :
    ∀ t, o = some t → t ≤ b := by
  obtain ⟨x, hx, he⟩ := h
  intro t ht
  rw [he] at ht
  cases ht
  exact hx

theorem arms_view (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce)
    (dest : NodeID) (ctx : HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ dest ctx l)
    (node : Node)
    (hs : st.stable = true) (hnone : node.eproof.isNone = true)
    (hsome : (nextNodeLocal pcall crypto codec (proxy st node) tr).eproof.isSome
      = true)
    (d : NodeID) (nd : Node) (hd : HonestNode st.nodes d nd) :
    ArmsEntry pcall crypto (proxy st node) tr d := by
  refine ⟨⟨nd, hd⟩, hs, hnone, ?_⟩
  rw [← HotStuffViewRestriction.av_nextNodeLocal_eproof pcall crypto codec
    _ tr hb]
  exact hsome

theorem keeps_view (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce)
    (dest : NodeID) (ctx : HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ dest ctx l)
    (node : Node)
    (hs : st.stable = true)
    (d : NodeID) (nd : Node) (hd : HonestNode st.nodes d nd)
    (hp : (st.extra.entryreach d).isSome = true)
    (hnone : if d = dest then
        (nextNodeLocal pcall crypto codec (proxy st node) tr).eproof.isNone = true
      else nd.eproof.isNone = true) :
    KeepsEntry pcall crypto (proxy st node) tr d := by
  refine ⟨⟨nd, hd⟩, hs, hp, ?_⟩
  simp only [hb]
  by_cases hdd : d = dest
  · rw [if_pos hdd] at hnone ⊢
    rw [← HotStuffViewRestriction.av_nextNodeLocal_eproof pcall crypto codec
      _ tr hb]
    exact hnone
  · rw [if_neg hdd] at hnone ⊢
    intro n hn'
    simp only [proxy] at hn'
    have e : some n = some nd := by
      rw [← honestNode_iff_getElem!.mp hn', ← honestNode_iff_getElem!.mp hd]
    cases e
    exact hnone

theorem entryreach_arm_view (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce)
    (dest : NodeID) (ctx : HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ dest ctx l)
    (node : Node) (hdest : HonestNode st.nodes dest node)
    (hs : st.stable = true) (hnone : node.eproof.isNone = true)
    (hsome : (nextNodeLocal pcall crypto codec (proxy st node) tr).eproof.isSome
      = true)
    (d : NodeID) (nd : Node) (hd : HonestNode st.nodes d nd) :
    ((nextBase pcall crypto codec st tr).entryreach d).isSome = true := by
  rw [nextBase_entryreach pcall crypto codec st tr dest ctx l hb node hdest d]
  exact isSome_of_bound (entryreachNext_arm
    (arms_view pcall crypto codec st tr dest ctx l hb node hs hnone hsome d nd hd))

theorem entryreach_arm_view_le (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce)
    (dest : NodeID) (ctx : HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ dest ctx l)
    (node : Node) (hdest : HonestNode st.nodes dest node)
    (hs : st.stable = true) (hnone : node.eproof.isNone = true)
    (hsome : (nextNodeLocal pcall crypto codec (proxy st node) tr).eproof.isSome
      = true)
    (d : NodeID) (nd : Node) (hd : HonestNode st.nodes d nd) :
    ∀ t, (nextBase pcall crypto codec st tr).entryreach d = some t →
      t ≤ st.time + st.delay := by
  rw [nextBase_entryreach pcall crypto codec st tr dest ctx l hb node hdest d]
  exact le_of_bound (entryreachNext_arm
    (arms_view pcall crypto codec st tr dest ctx l hb node hs hnone hsome d nd hd))

theorem entryreach_kept_view (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce)
    (dest : NodeID) (ctx : HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ dest ctx l)
    (node : Node) (hdest : HonestNode st.nodes dest node)
    (hs : st.stable = true)
    (d : NodeID) (nd : Node) (hd : HonestNode st.nodes d nd)
    (hp : (st.extra.entryreach d).isSome = true)
    (hnone : if d = dest then
        (nextNodeLocal pcall crypto codec (proxy st node) tr).eproof.isNone = true
      else nd.eproof.isNone = true) :
    ((nextBase pcall crypto codec st tr).entryreach d).isSome = true := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hp
  rw [nextBase_entryreach pcall crypto codec st tr dest ctx l hb node hdest d]
  exact isSome_of_bound (entryreachNext_keep
    (keeps_view pcall crypto codec st tr dest ctx l hb node hs d nd hd hp hnone) ht)

theorem entryreach_kept_view_le (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes Message)
    (st : State Private) (tr : Transition Private Nonce)
    (dest : NodeID) (ctx : HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ dest ctx l)
    (node : Node) (hdest : HonestNode st.nodes dest node)
    (hs : st.stable = true)
    (d : NodeID) (nd : Node) (hd : HonestNode st.nodes d nd)
    (hp : (st.extra.entryreach d).isSome = true)
    (hnone : if d = dest then
        (nextNodeLocal pcall crypto codec (proxy st node) tr).eproof.isNone = true
      else nd.eproof.isNone = true)
    {t : Time} (ht : st.extra.entryreach d = some t) :
    ∃ t' ≤ t, (nextBase pcall crypto codec st tr).entryreach d = some t' := by
  rw [nextBase_entryreach pcall crypto codec st tr dest ctx l hb node hdest d]
  exact entryreachNext_keep
    (keeps_view pcall crypto codec st tr dest ctx l hb node hs d nd hd hp hnone) ht

end AbstractHotStuffView
