import Lib4H.HotStuffLogService.Init

open Runtime (NodeID Time Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

def commitKey (n : AbstractChainState.Node) : Option (View × Option HotStuffBlock.Block) :=
  n.decidedQC.map fun cv => (cv.1.view, HotStuffBlock.blockOfValue cv.2)

theorem decidedAt_congr {n n' : AbstractChainState.Node}
    (hs : n.store = n'.store) (hf : n.frontier = n'.frontier)
    (hk : commitKey n = commitKey n') :
    AbstractChainState.decidedAt n = AbstractChainState.decidedAt n' := by
  unfold AbstractChainState.decidedAt AbstractChainState.heightView
  unfold commitKey at hk
  rcases h1 : n.decidedQC with _ | ⟨c, v⟩ <;>
    rcases h2 : n'.decidedQC with _ | ⟨c', v'⟩ <;>
    simp only [h1, h2, Option.map_none, Option.map_some, reduceCtorEq,
      Option.some.injEq, Prod.mk.injEq] at hk ⊢
  rw [← hk.1, ← hk.2, hs, hf]

theorem decidedQC_learnCommit (n : AbstractChainState.Node) (cv : AbstractChainState.QC) :
    (AbstractChainState.learnCommit n cv).decidedQC = n.decidedQC := by
  unfold AbstractChainState.learnCommit
  split <;> (try split) <;> rfl

theorem decidedQC_learnLock (n : AbstractChainState.Node) (cv : AbstractChainState.QC) :
    (AbstractChainState.learnLock n cv).decidedQC = n.decidedQC := by
  unfold AbstractChainState.learnLock
  split <;> (try split) <;> rfl

theorem decidedQC_learnQC (n : AbstractChainState.Node) (cv : AbstractChainState.QC) :
    (AbstractChainState.learnQC n cv).decidedQC = n.decidedQC := by
  unfold AbstractChainState.learnQC
  cases HotStuffBlock.blockOfValue cv.2 <;> rfl

theorem learnQC_store_congr (n : AbstractChainState.Node)
    (cv cv' : AbstractChainState.QC) (hv : cv.1.view = cv'.1.view)
    (hb : HotStuffBlock.blockOfValue cv.2 = HotStuffBlock.blockOfValue cv'.2) :
    (AbstractChainState.learnQC n cv).store =
      (AbstractChainState.learnQC n cv').store := by
  unfold AbstractChainState.learnQC
  rw [← hb]
  cases HotStuffBlock.blockOfValue cv.2 <;> simp [hv]

theorem learnCommit_key_congr (n n' : AbstractChainState.Node)
    (hk : commitKey n = commitKey n')
    (cv cv' : AbstractChainState.QC) (hv : cv.1.view = cv'.1.view)
    (hb : HotStuffBlock.blockOfValue cv.2 = HotStuffBlock.blockOfValue cv'.2) :
    commitKey (AbstractChainState.learnCommit n cv) =
      commitKey (AbstractChainState.learnCommit n' cv') := by
  unfold commitKey at hk ⊢
  rw [decidedQC_learnCommit, decidedQC_learnCommit]
  exact hk

theorem learnLock_parts (n : AbstractChainState.Node)
    (cv : AbstractChainState.QC) :
    (AbstractChainState.learnLock n cv).store = n.store ∧
    (AbstractChainState.learnLock n cv).frontier = n.frontier ∧
    (AbstractChainState.learnLock n cv).commitQC = n.commitQC := by
  unfold AbstractChainState.learnLock
  split
  · exact ⟨rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl⟩

theorem learnQC_parts (n : AbstractChainState.Node)
    (cv : AbstractChainState.QC) :
    (AbstractChainState.learnQC n cv).frontier = n.frontier ∧
    (AbstractChainState.learnQC n cv).commitQC = n.commitQC := by
  unfold AbstractChainState.learnQC
  cases HotStuffBlock.blockOfValue cv.2 <;> exact ⟨rfl, rfl⟩

theorem learnCommit_parts (n : AbstractChainState.Node)
    (cv : AbstractChainState.QC) :
    (AbstractChainState.learnCommit n cv).store = n.store ∧
    (AbstractChainState.learnCommit n cv).frontier = n.frontier := by
  unfold AbstractChainState.learnCommit
  split
  · exact ⟨rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl⟩

theorem nowDecided_congr (node : AbstractChainState.Node) (evt : Event)
    (w : View) (c c' : ValueCertificate) (val val' : ViewValue)
    (hv : c.view = c'.view)
    (hb : HotStuffBlock.blockOfValue val = HotStuffBlock.blockOfValue val') :
    AbstractChainState.nowDecided node evt (some (w, c, val)) =
      AbstractChainState.nowDecided node evt (some (w, c', val')) := by
  unfold AbstractChainState.nowDecided
  split
  · rfl
  · simp only [AbstractChainState.applyOpt, AbstractChainState.applyCommitted]
    apply decidedAt_congr
    · rw [(learnCommit_parts _ _).1, (learnCommit_parts _ _).1,
        (learnLock_parts _ _).1, (learnLock_parts _ _).1]
      exact learnQC_store_congr node (c, val) (c', val') hv hb
    · rw [(learnCommit_parts _ _).2, (learnCommit_parts _ _).2,
        (learnLock_parts _ _).2.1, (learnLock_parts _ _).2.1,
        (learnQC_parts _ _).1, (learnQC_parts _ _).1]
    · apply learnCommit_key_congr _ _ _ (c, val) (c', val') hv hb
      unfold commitKey
      rw [decidedQC_learnLock, decidedQC_learnLock, decidedQC_learnQC,
        decidedQC_learnQC]

end HotStuffLogServiceRestriction
