import Lib4H.HotStuffLogService.CoverFacts4

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)

namespace HotStuffLogServiceRestriction

namespace EntryArms

open AbstractChainState

def CommitGe (node : AbstractChainState.Node) (v : View) : Prop :=
  ∃ q, node.commitQC = some q ∧ v ≤ q.1.view

def EntryProofLearnedNode (node : AbstractChainState.Node) : Prop :=
  ∀ c, HotStuffBlock.decodeEntry node.entry = some (.commit c) → CommitGe node c.view

theorem commitGe_learnCommit_self (node : AbstractChainState.Node) (cv : QC) :
    CommitGe (learnCommit node cv) cv.1.view := by
  unfold learnCommit
  cases hq : node.commitQC with
  | none => exact ⟨cv, rfl, Nat.le_refl _⟩
  | some q =>
    by_cases hgt : cv.1.view > q.1.view
    · simp only [if_pos hgt]; exact ⟨cv, rfl, Nat.le_refl _⟩
    · simp only [if_neg hgt]; exact ⟨q, hq, Nat.le_of_not_lt hgt⟩

theorem commitGe_applyLearned_self (node : AbstractChainState.Node) (c : View × QC) :
    CommitGe (applyLearned node c) c.2.1.view :=
  commitGe_learnCommit_self _ _

theorem commitGe_acceptEntered (ctx : ChainStateAPI.Context) (node : AbstractChainState.Node)
    (c : ValueCertificate) (hc : ctx.enteredCommit () = some c)
    (hacc : (ctx.checkCommit c ()).isSome = true) :
    CommitGe (applyOpt applyLearned node (acceptEntered ctx node)) c.view := by
  unfold acceptEntered
  rw [hc]
  obtain ⟨val, hval⟩ := Option.isSome_iff_exists.mp hacc
  simp only [Option.bind_some, hval]
  by_cases hab : commitAbove node c = true
  · simp only [hab, if_true]
    exact commitGe_applyLearned_self node (c.view, c, val)
  · simp only [hab]
    unfold commitAbove at hab
    cases hq : node.commitQC with
    | none => rw [hq] at hab; exact absurd rfl hab
    | some q =>
      rw [hq] at hab
      simp only [decide_eq_true_eq] at hab
      exact ⟨q, hq, Nat.le_of_not_lt hab⟩

end EntryArms

end HotStuffLogServiceRestriction
