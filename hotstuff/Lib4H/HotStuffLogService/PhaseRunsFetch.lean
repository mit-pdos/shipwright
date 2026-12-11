import Lib4H.HotStuffLogService.PhaseViews

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace AbstractChainState

@[simp] theorem retargetF_store (n : Node) : (retarget n).store = n.store :=
  retarget_pres (fun m => m.store) (fun _ _ _ => rfl) n
@[simp] theorem retargetF_certs (n : Node) : (retarget n).certs = n.certs :=
  retarget_pres (fun m => m.certs) (fun _ _ _ => rfl) n
@[simp] theorem retargetF_commitQC (n : Node) : (retarget n).commitQC = n.commitQC :=
  retarget_pres (fun m => m.commitQC) (fun _ _ _ => rfl) n
@[simp] theorem retargetF_pushed (n : Node) : (retarget n).pushed = n.pushed :=
  retarget_pres (fun m => m.pushed) (fun _ _ _ => rfl) n

theorem retargetF_ite_store (c : Bool) (a b : Node) :
    (if c = true then retarget a else retarget b).store = (if c = true then a else b).store := by
  split <;> simp

end AbstractChainState

namespace HotStuffLogServiceRestriction

namespace PhaseRunsFetch

open Measure

variable {P1 P2 Nonce : Type}

abbrev Block := HotStuffBlock.Block
abbrev CsNode := AbstractChainState.Node

theorem acceptBlock_stored (pcall : AbstractChainState.PrivateCall)
    (ctx : ChainStateAPI.Context) (evt : Event) (cv : AbstractChainState.QC)
    (hacc : AbstractChainState.acceptBlock pcall ctx evt = some cv) (n : CsNode) :
    ∃ b, HotStuffBlock.blockOfValue cv.2 = some b ∧
      (AbstractChainState.learnQC n cv).store.get? cv.1.view = some b := by
  unfold AbstractChainState.acceptBlock at hacc
  split at hacc
  · split at hacc
    · rename_i b _ _
      split at hacc
      · split at hacc
        · split at hacc
          · cases hacc
            rename_i hb
            refine ⟨_, hb, ?_⟩
            unfold AbstractChainState.learnQC
            simp [hb]
          · cases hacc
        · cases hacc
      · cases hacc
    · cases hacc
  · cases hacc

def ActsAt (T : AbstractChainState.Transition P1 Nonce) (src : NodeID) : Prop :=
  ∃ ctx l, T.base = .local_ src ctx l ∧ ∀ t, l ≠ .timeout t

def MessageAt (T : AbstractChainState.Transition P1 Nonce) (src : NodeID) : Prop :=
  ∃ ctx cr s m o, T.base = .local_ src ctx (.message cr s m o)

theorem frontier_local (pcall : AbstractChainState.PrivateCall)
    (crypto : Cryptosystem Nonce) (S : AbstractChainState.State P1)
    (T : AbstractChainState.Transition P1 Nonce) (cs : CsNode) :
    (AbstractChainState.nextNodeLocal pcall crypto S T cs).frontier = cs.frontier ∨
      (AbstractChainState.nextNodeLocal pcall crypto S T cs).frontier = cs.frontier + 1 := by
  cases hb : T.base with
  | local_ d ctx l =>
    rw [AbstractChainState.nextNodeLocal_frontier pcall crypto S T cs d ctx l hb]
    split <;> (try split) <;> first | exact Or.inr rfl | exact Or.inl rfl
  | global g =>
    left; unfold AbstractChainState.nextNodeLocal; rw [hb]

theorem frontier_mono (pcall : AbstractChainState.PrivateCall)
    (crypto : Cryptosystem Nonce) (S : AbstractChainState.State P1)
    (T : AbstractChainState.Transition P1 Nonce) (cs : CsNode) :
    cs.frontier ≤ (AbstractChainState.nextNodeLocal pcall crypto S T cs).frontier := by
  rcases frontier_local pcall crypto S T cs with h | h <;> omega

theorem nextNode_frontier (pcall : AbstractChainState.PrivateCall)
    (crypto : Cryptosystem Nonce) (S : AbstractChainState.State P1)
    (T : AbstractChainState.Transition P1 Nonce) (src : NodeID) (cs : CsNode) :
    cs.frontier ≤ (AbstractChainState.nextNode pcall crypto S T src cs).frontier ∧
    (¬ ActsAt T src →
      (AbstractChainState.nextNode pcall crypto S T src cs).frontier = cs.frontier) := by
  unfold AbstractChainState.nextNode
  cases hb : T.base with
  | local_ d ctx l =>
    simp only
    by_cases hd : src = d
    · subst hd
      simp only [ite_true]
      refine ⟨frontier_mono pcall crypto S T cs, fun hna => ?_⟩
      cases l with
      | timeout t =>
        rw [AbstractChainState.nextNodeLocal_frontier pcall crypto S T cs src ctx _ hb, hb]
        simp [EnumeratedNetwork.transitionEvent, AbstractChainState.nowDecided]
      | _ => exact absurd ⟨ctx, _, hb, fun t ht => by cases ht⟩ hna
    · simp [hd]
  | global g => simp

end PhaseRunsFetch

end HotStuffLogServiceRestriction
