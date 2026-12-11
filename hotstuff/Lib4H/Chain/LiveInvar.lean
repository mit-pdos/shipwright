import Lib4H.Chain.LiveDefs
import Lib4H.Chain.RefParams
import Lib4H.Chain.JoinStep
import Lib4H.Chain.InvarCtx
import Lib4H.Chain.CheckStable
import Lib4H.Chain.Bridge

open Runtime (NodeID)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace LiveInvar

variable {P : Type}

theorem someEntered_iff (st : State P) (w : View) :
    AbstractChain.SomeEntered (st.nodes.map fun o => o.map interpretNode) w ↔
      SomeEnteredAt st w := by
  constructor
  · rintro ⟨id, node, hh, he⟩
    obtain ⟨n, hn, rfl⟩ := honestNode_map.1 hh
    exact ⟨id, n, hn, he⟩
  · rintro ⟨id, n, hn, he⟩
    exact ⟨id, interpretNode n, honestNode_map.2 ⟨n, hn, rfl⟩, he⟩

theorem frontierBounded_of (st : State P) (hb : EntriesBounded st) (w : View)
    (hs : AbstractChain.SomeEntered (st.nodes.map fun o => o.map interpretNode) w) :
    FrontierBounded st := by
  refine ⟨⟨w, (someEntered_iff st w).1 hs⟩, ?_⟩
  obtain ⟨B, hB⟩ := hb
  exact ⟨B, fun u ⟨id, n, hn, he⟩ => hB id n u hn he⟩

theorem nobody_beyond_frontier (st : State P) (hF : FrontierBounded st)
    (id : NodeID) (n : Node) (hn : HonestNode st.nodes id n) (u : View)
    (hu : frontier st < u) : (viewNode n u).eproof = none := by
  cases he : (viewNode n u).eproof with
  | none => rfl
  | some _ =>
    exfalso
    exact absurd (frontier_greatest st hF u ⟨id, n, hn, by simp [he]⟩)
      (Nat.not_le.2 hu)

theorem curView_le_frontier (st : State P) (hF : FrontierBounded st)
    (cst : AbstractChain.State (Private P))
    (hnodes : cst.nodes = st.nodes.map fun o => o.map interpretNode)
    (r : ChainAPI.Reads) (hc : AbstractChain.CurReached cst r) :
    r.curView () ≤ frontier st := by
  obtain ⟨u, hle, hs⟩ := hc
  rw [hnodes] at hs
  exact Nat.le_trans hle (frontier_greatest st hF u ((someEntered_iff st u).1 hs))

theorem viewReads_left_frontier (st : State P) (hF : FrontierBounded st)
    (cst : AbstractChain.State (Private P))
    (hnodes : cst.nodes = st.nodes.map fun o => o.map interpretNode)
    (r : ChainAPI.Reads) (hc : AbstractChain.CurReached cst r)
    (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query) :
    (ChainImplementation.viewReads r qy (frontier st)).left () = false := by
  have := curView_le_frontier st hF cst hnodes r hc
  simp [ChainImplementation.viewReads]
  omega

theorem frontier_quiet (st : State P) (hF : FrontierBounded st)
    (hgap : AbstractChain.NoGapFrom (st.nodes.map fun o => o.map interpretNode) (frontier st))
    (id : NodeID) (n : Node) (hn : HonestNode st.nodes id n) :
    (viewNode n (frontier st)).ccert = none ∧
      (viewNode n (frontier st)).nvrecv = false := by
  have hcontra : ¬ (((viewNode n (frontier st)).ccert.isSome = true) ∨
      (viewNode n (frontier st)).nvrecv = true) := by
    intro h
    obtain ⟨u', hlt, he⟩ := hgap id (interpretNode n) (frontier st)
      (honestNode_map.2 ⟨n, hn, rfl⟩) (Nat.le_refl _) h
    have := nobody_beyond_frontier st hF id n hn u' hlt
    change (viewNode n u').eproof.isSome = true at he
    rw [this] at he
    cases he
  constructor
  · cases hc : (viewNode n (frontier st)).ccert with
    | none => rfl
    | some _ => exact absurd (Or.inl (by rw [hc]; rfl)) hcontra
  · cases hv : (viewNode n (frontier st)).nvrecv with
    | false => rfl
    | true => exact absurd (Or.inr hv) hcontra

theorem noHonestCommit_frontier (st : State P) (hF : FrontierBounded st)
    (hgap : AbstractChain.NoGapFrom (st.nodes.map fun o => o.map interpretNode) (frontier st)) :
    AbstractHotStuffView.NoHonestCommit (viewNodes st.nodes (frontier st)) := by
  intro id x hx
  obtain ⟨n, hn, rfl⟩ := honestNode_map.1 (by simpa [viewNodes] using hx)
  have := (frontier_quiet st hF hgap id n hn).1
  simp [viewNode] at this
  simp [this]

theorem lacks_frontier (st : State P) (hF : FrontierBounded st)
    (hgap : AbstractChain.NoGapFrom (st.nodes.map fun o => o.map interpretNode) (frontier st))
    (id : NodeID) (n : Node) (hn : HonestNode st.nodes id n) :
    Lacks st (frontier st) id :=
  ⟨n, hn, (frontier_quiet st hF hgap id n hn).2, (frontier_quiet st hF hgap id n hn).1⟩

theorem lack_frontier (st : State P) (hF : FrontierBounded st)
    (hgap : AbstractChain.NoGapFrom (st.nodes.map fun o => o.map interpretNode) (frontier st)) :
    lack st (frontier st) =
      (List.range st.nodes.length).countP
        (fun id => decide (∃ n, HonestNode st.nodes id n)) := by
  unfold lack
  congr 1
  funext id
  congr 1
  apply propext
  constructor
  · rintro ⟨n, hn, -⟩; exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩; exact lacks_frontier st hF hgap id n hn

def EntriesKept (st st' : State P) : Prop :=
  ∀ id n u, HonestNode st.nodes id n → (viewNode n u).eproof.isSome = true →
    SomeEnteredAt st' u

theorem frontier_mono (st st' : State P) (hF : FrontierBounded st)
    (hF' : FrontierBounded st') (hk : EntriesKept st st') :
    frontier st ≤ frontier st' := by
  obtain ⟨id, n, hn, he⟩ := frontier_spec st hF
  exact frontier_greatest st' hF' _ (hk id n _ hn he)

theorem frontierBounded_next (st st' : State P) (hF : FrontierBounded st)
    (hb' : EntriesBounded st') (hk : EntriesKept st st') :
    FrontierBounded st' := by
  obtain ⟨id, n, hn, he⟩ := frontier_spec st hF
  refine ⟨⟨_, hk id n _ hn he⟩, ?_⟩
  obtain ⟨B, hB⟩ := hb'
  exact ⟨B, fun u ⟨id, n, hn, he⟩ => hB id n u hn he⟩

section Join

variable {M Nonce : Type}

theorem joinNode_eproof_kept (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)
    (id : NodeID) (n : Node) (w : View) (hlive : (st.extra w).isSome = true)
    (he : (viewNode n w).eproof.isSome = true) :
    (viewNode (ProofBuilder.treeOverNatVertexNode
      (AbstractHotStuffView.spec (Private := P) (Message := M) (Nonce := Nonce))
      crypto codec pcall0 st tr id n) w).eproof.isSome = true := by
  simp only [viewNode] at he ⊢
  cases hnw : n w with
  | none => rw [hnw] at he; simp [AbstractHotStuffView.initNode] at he
  | some x =>
    rw [hnw] at he
    simp only [Option.getD_some] at he
    have hsome : (ProofBuilder.treeOverNatVertexNode
        (AbstractHotStuffView.spec (Private := P) (Message := M) (Nonce := Nonce))
        crypto codec pcall0 st tr id n w).isSome = true := by
      have hm : Dafny.IMap.Mem st.extra w ∧ Dafny.IMap.Mem n w :=
        ⟨hlive, by simp [Dafny.IMap.Mem, hnw]⟩
      simp only [ProofBuilder.treeOverNatVertexNode, hm, and_self,
        dite_true, Option.isSome_some]
    obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.mp hsome
    rw [hx']
    obtain ⟨x0, e, hx0, -, hc⟩ :=
      joinNode_cases pcall0 crypto codec st tr id n w x' hx'
    rw [hnw] at hx0
    cases hx0
    simp only [Option.getD_some]
    rcases hc with hc | ⟨sp, trk, hsp, -, hc⟩
    · subst hc; exact he
    · subst hc
      rw [InvarCtx.nextNodeLocal_eproof]
      split
      · rw [hsp]; exact he
      · unfold AbstractHotStuffView.nextNodeEntryProof
        simp only [hsp, he, ite_true]

theorem entriesKept_nextState (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hlive : LiveViews st) :
    EntriesKept st (nextState pcall0 crypto codec st tr qy) := by
  intro id n u hn he
  cases hb : tr.base with
  | global g =>
    rw [SomeEnteredAt, Bridge.nextState_nodes_global pcall0 crypto codec st qy hb]
    exact ⟨id, n, hn, he⟩
  | local_ d ctx l =>
    rw [SomeEnteredAt, Bridge.nextState_nodes_local pcall0 crypto codec st qy hb]
    have hl : id < st.nodes.length := (List.getElem?_eq_some_iff.mp hn).1
    have hi : st.nodes[id] = some n := (List.getElem?_eq_some_iff.mp hn).2
    refine ⟨id, _, ?_, joinNode_eproof_kept pcall0 crypto codec st
      (rTr crypto codec tr qy) id n u (hlive u).1 he⟩
    show (joinNodes pcall0 crypto codec st (rTr crypto codec tr qy))[id]? = _
    rw [List.getElem?_eq_getElem (by rw [joinNodes_length]; exact hl),
      RefExtraFull.joinNodes_getElem_some pcall0 crypto codec st
        (rTr crypto codec tr qy) id hl n hi]

theorem frontier_mono_nextState (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (qy : Option Query) (hlive : LiveViews st) (hF : FrontierBounded st)
    (hb' : EntriesBounded (nextState pcall0 crypto codec st tr qy)) :
    FrontierBounded (nextState pcall0 crypto codec st tr qy) ∧
      frontier st ≤ frontier (nextState pcall0 crypto codec st tr qy) := by
  have hk := entriesKept_nextState pcall0 crypto codec st tr qy hlive
  have hF' := frontierBounded_next st _ hF hb' hk
  exact ⟨hF', frontier_mono st _ hF hF' hk⟩

end Join

theorem no_nvrecv_noGap {M : Type} (codec : Codec.Bytes (View × M)) (st : State P)
    (hF : FrontierBounded st) (hng : AbstractChain.NoGapFrom (istate codec st).nodes (frontier st))
    (u : View) (hu : frontier st ≤ u) :
    ∀ id n, HonestNode st.nodes id n → (viewNode n u).nvrecv = false := by
  intro id n hn
  cases hc : (viewNode n u).nvrecv with
  | false => rfl
  | true =>
    exfalso
    have hh : HonestNode (istate codec st).nodes id (interpretNode n) := by
      rw [istate_nodes]; exact (honestNode_map).2 ⟨n, hn, rfl⟩
    obtain ⟨u', hlt, he⟩ := hng id (interpretNode n) u hh hu
      (Or.inr (by simp [interpretNode, interpretViewNode, hc]))
    have := frontier_greatest st hF u' ⟨id, n, hn, by
      simpa [interpretNode, interpretViewNode] using he⟩
    exact absurd (Nat.lt_of_le_of_lt hu hlt) (Nat.not_lt.mpr this)

theorem notDelivered_noGap {M : Type} (codec : Codec.Bytes (View × M)) (st : State P)
    (hF : FrontierBounded st) (hng : AbstractChain.NoGapFrom (istate codec st).nodes (frontier st))
    (u : View) (hu : frontier st ≤ u) (hh : ∃ i ni, HonestNode st.nodes i ni) :
    ¬ AbstractHotStuffView.AllNewViewDelivered (viewNodes st.nodes u) := by
  obtain ⟨k, nk, hk⟩ := hh
  intro hall
  have := hall k (viewNode nk u) (by
    unfold viewNodes viewNode
    exact (honestNode_map).2 ⟨nk, hk, rfl⟩)
  rw [no_nvrecv_noGap codec st hF hng u hu k nk hk] at this
  cases this

theorem honest_of_consecutiveN (st : State P) (hc : ConsecutiveHonestN st.nodes) :
    ∃ i ni, HonestNode st.nodes i ni := by
  obtain ⟨i, a, _, ha, _⟩ := hc
  exact ⟨i, a, ha⟩

theorem deadline_of_guarded {M : Type} (codec : Codec.Bytes (View × M)) (st : State P)
    (hF : FrontierBounded st) (hng : AbstractChain.NoGapFrom (istate codec st).nodes (frontier st))
    (hc : ConsecutiveHonestN st.nodes) (W : View) (hW : frontier st ≤ W)
    {Q : Prop} (h : AbstractHotStuffView.MajoritySent (viewNodes st.nodes W) →
      ¬ AbstractHotStuffView.AllNewViewDelivered (viewNodes st.nodes W) → Q) :
    AbstractHotStuffView.MajoritySent (viewNodes st.nodes W) → Q :=
  fun hms => h hms (notDelivered_noGap codec st hF hng W hW (honest_of_consecutiveN st hc))

end LiveInvar

end ChainRestriction
