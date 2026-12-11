import Lib4H.HotStuffLogService.Query

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

theorem walk_extends (c : View → Option HotStuffBlock.Block)
    (store : Dafny.Map View HotStuffBlock.Block)
    (hstore : ∀ v b, store.get? v = some b → c v = some b)
    (v : View) (blk : HotStuffBlock.Block) (h : Nat) (w : View)
    (hv : c v = some blk)
    (hw : AbstractChainState.heightViewFrom store v blk h = some w) :
    ∃ b, c w = some b ∧ b.height = h ∧ AbstractChain.Extends c v blk w := by
  induction hn : blk.height using Nat.strong_induction_on generalizing v blk
    with
  | _ n ih =>
    rcases (AbstractChainState.heightViewFrom_some store v blk h w).1 hw with
      ⟨e, e'⟩ | ⟨_, pv, pb, hp, hs, hh, hw'⟩
    · subst e'
      exact ⟨blk, hv, e, .refl _ _⟩
    · have hpv := hstore pv pb hs
      obtain ⟨b, hb, hbh, hext⟩ := ih pb.height (by omega) pv pb hpv hw' rfl
      exact ⟨b, hb, hbh, .parent v blk pv pb w hp hpv hext⟩

theorem decided_of_walk {P1 : Type} (extra : AbstractChain.ExtraState P1)
    (store : Dafny.Map View HotStuffBlock.Block)
    (hstore : ∀ v b, store.get? v = some b → extra.certified v = some b)
    (v : View) (blk : HotStuffBlock.Block) (h : Nat) (w : View)
    (hcom : extra.committed v = true) (hv : extra.certified v = some blk)
    (hw : AbstractChainState.heightViewFrom store v blk h = some w) :
    ∃ b, extra.certified w = some b ∧ DecidedBlock extra h b := by
  obtain ⟨b, hb, hbh, hext⟩ := walk_extends extra.certified store hstore v blk
    h w hv hw
  exact ⟨b, hb, v, blk, w, hcom, hv, hb, hext, hbh⟩

theorem decidedBlock_eq {P1 : Type} {extra : AbstractChain.ExtraState P1}
    (huniq : ∀ n b b', DecidedBlock extra n b → DecidedBlock extra n b' →
      b = b')
    {n : Nat} {b : HotStuffBlock.Block} (hb : DecidedBlock extra n b) :
    decidedBlock extra n = some b := by
  have hex : ∃ b, DecidedBlock extra n b := ⟨b, hb⟩
  unfold decidedBlock
  rw [dif_pos hex]
  exact congrArg some (huniq n _ _ (Classical.choose_spec hex) hb)

theorem foldl_frontier_ge (l : List (Option Node)) (acc : Nat) :
    acc ≤ l.foldl (fun m o => match o with
      | some n => max m n.first.second.frontier
      | none => m) acc := by
  induction l generalizing acc with
  | nil => exact Nat.le_refl _
  | cons o l ih =>
    simp only [List.foldl_cons]
    refine Nat.le_trans ?_ (ih _)
    cases o with
    | none => exact Nat.le_refl _
    | some n => exact Nat.le_max_left _ _

theorem foldl_frontier_mem (l : List (Option Node)) (acc : Nat) (n : Node)
    (hn : some n ∈ l) :
    n.first.second.frontier ≤ l.foldl (fun m o => match o with
      | some n => max m n.first.second.frontier
      | none => m) acc := by
  induction l generalizing acc with
  | nil => cases hn
  | cons o l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hn with e | hm
    · subst e
      exact Nat.le_trans (Nat.le_max_right _ _) (foldl_frontier_ge l _)
    · exact ih _ hm

theorem frontier_le_max {nodes : List (Option Node)} {id : NodeID}
    {node : Node} (h : HonestNode nodes id node) :
    node.first.second.frontier ≤ frontierMax nodes :=
  foldl_frontier_mem nodes 0 node (List.mem_of_getElem? h)

theorem logOf_at_frontier {P1 P2 : Type}
    (value : ViewProof → ProtocolDefinitions.Value) (st : State P1 P2)
    (huniq : ∀ n b b', DecidedBlock st.extra.first.first n b →
      DecidedBlock st.extra.first.first n b' → b = b')
    {id : NodeID} {node : Node} (hn : HonestNode st.nodes id node)
    {b : HotStuffBlock.Block}
    (hb : DecidedBlock st.extra.first.first node.first.second.frontier b) :
    logOf value st node.first.second.frontier =
      some (HotStuffBlock.valueOf b value) := by
  unfold logOf
  rw [if_pos (frontier_le_max hn), decidedBlock_eq huniq hb]
  rfl

end HotStuffLogServiceRestriction
