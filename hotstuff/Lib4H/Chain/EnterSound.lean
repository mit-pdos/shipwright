import Lib4H.Chain.RefNodeMore

open Runtime (NodeID)
open ProtocolDefinitions (View ViewProof)
open EnumeratedNetwork (Cryptosystem)

namespace AbstractChain

theorem nowEnter_stores {Private Nonce : Type} (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private) (time : Runtime.Time)
    (tr : Transition Private Nonce) (node : Node) {id : NodeID}
    {ctx : ChainAPI.Context} {l : EnumeratedNetwork.LocalTransition Nonce}
    (ht : tr.base = .local_ id ctx l)
    {now : ChainAPI.Reads → Option (View × ViewProof)}
    (hok : NowEnterViewOk pcall st node id
      (EnumeratedNetwork.transitionEvent crypto tr.base) now)
    {w : View} {p : ViewProof} (hnow : now ctx.toReads = some (w, p)) :
    (nextViewNode pcall crypto st time tr w (node.views w)).entry.isSome =
      true := by
  obtain ⟨hmv, -, hor⟩ := (hok ctx.toReads).2 w p hnow
  rw [ChainRestriction.RefNodeMore.nextViewNode_entry pcall crypto st time tr w _ ht]
  dsimp only
  cases he : (node.views w).entry with
  | some e => simp
  | none =>
    rw [if_neg (by simp)]
    have hns : ¬ SeesInterrupt pcall ctx l w := by
      rw [ht] at hmv
      cases l with
      | message cr src msg ps =>
        have hm : pcall.msgView msg = some w := hmv
        simp [SeesInterrupt, hm]
      | timeout t => simp [SeesInterrupt]
      | interrupt => exact absurd hmv (by simp [msgViewOf, EnumeratedNetwork.transitionEvent])
    rw [if_neg hns]
    split_ifs with hp hv
    · exact hp.2
    · simpa [EntryVoteStep] using hv
    · exfalso
      rcases hor with ⟨ha, hb⟩ | ⟨-, h3⟩
      · exact hp ⟨ha, by rw [hb]; rfl⟩
      · exact hv (by simp [EntryVoteStep, h3])

theorem acceptPay_block {Private : Type} (pcall : PrivateCall Private)
    (priv : Private) (r : ChainAPI.Reads) (id : NodeID) (evt : Runtime.Event) (w : View)
    (h : (acceptPay pcall priv r id evt w).isSome = true) :
    ((acceptPay pcall priv r id evt w).bind proposalBlock).isSome = true := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h
  have hu : (unsealAt pcall priv r w p ()).isSome = true := by
    unfold acceptPay at hp
    split at hp <;> (try split at hp) <;> (try split at hp) <;>
      (try split at hp) <;> simp_all
  rw [hp]
  simp only [Option.bind_some, proposalBlock]
  unfold unsealAt at hu
  cases hd : HotStuffBlock.decodeProposal p with
  | none => simp [hd, RuntimeLibrary.futureNone] at hu
  | some q => simp

theorem accepted_after {Private Nonce : Type} (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private) (time : Runtime.Time)
    (tr : Transition Private Nonce) (node : Node) {id : NodeID}
    {ctx : ChainAPI.Context} {l : EnumeratedNetwork.LocalTransition Nonce}
    (ht : tr.base = .local_ id ctx l) {w : View}
    (h : (node.views w).accepted.isSome = true ∨
      AdoptStep pcall st.extra.priv ctx.toReads (node.views w) id
        (EnumeratedNetwork.transitionEvent crypto tr.base) w) :
    (nextViewNode pcall crypto st time tr w (node.views w)).accepted.isSome =
      true := by
  rw [ChainRestriction.RefNode.nextViewNode_accepted pcall crypto st time tr w
    (node.views w) ht]
  rcases h with h | h
  · simp [h]
  · have hnone : (node.views w).accepted = none := h.1.1
    simp only [hnone, Option.isSome_none, Bool.false_eq_true, ite_false]
    split
    · simp
    · rw [if_pos h]
      exact acceptPay_block _ _ _ _ _ _ h.1.2

open Classical in
theorem nowPrecommit_stores {Private Nonce : Type} (pcall : PrivateCall Private)
    (crypto : Cryptosystem Nonce) (st : State Private) (time : Runtime.Time)
    (tr : Transition Private Nonce) (node : Node) {id : NodeID}
    {ctx : ChainAPI.Context} {l : EnumeratedNetwork.LocalTransition Nonce}
    (ht : tr.base = .local_ id ctx l)
    {now : ChainAPI.Reads → Option (View × QC)}
    (hok : NowPrecommitStores pcall st node id
      (EnumeratedNetwork.transitionEvent crypto tr.base) now)
    {w : View} {cv : QC} (hnow : now ctx.toReads = some (w, cv)) :
    (nextViewNode pcall crypto st time tr w (node.views w)).locked.isSome = true ∨
      (nextViewNode pcall crypto st time tr w (node.views w)).commit.isSome =
        true := by
  have hL := ChainRestriction.RefNode.nextViewNode_locked pcall crypto st time tr w
    (node.views w) ht
  have hC : (nextViewNode pcall crypto st time tr w (node.views w)).commit =
      if CommitStep pcall st.extra ctx.toReads (node.views w) id
          (EnumeratedNetwork.transitionEvent crypto tr.base) w then
        commitCert pcall st.extra.priv ctx.toReads id
          (EnumeratedNetwork.transitionEvent crypto tr.base) w
      else (node.views w).commit := by
    obtain ⟨base, abs⟩ := tr
    simp only at ht
    subst ht
    rfl
  rcases hok ctx.toReads w cv.1 cv.2 (by rw [hnow]) with hl | hc | hcs | hps
  · left
    rw [hL]
    split_ifs with hp
    · simp [hp.1.1] at hl
    · exact hl
  · right
    rw [hC]
    split_ifs with hp
    · simp [hp.1] at hc
    · exact hc
  · right
    rw [hC, if_pos hcs]
    obtain ⟨-, -, ⟨qc, hq, -⟩, -⟩ := hcs
    rw [hq]
    rfl
  · left
    rw [hL, if_pos ⟨hps.1, accepted_after pcall crypto st time tr node ht hps.2⟩]
    obtain ⟨-, -, -, -, qc, hq, -⟩ := hps.1
    rw [hq]
    rfl

end AbstractChain
