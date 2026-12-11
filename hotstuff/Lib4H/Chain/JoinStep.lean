import Lib4H.Chain.ViewStep

open Runtime (NodeID)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

theorem joinNode_cases {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)
    (id : NodeID) (n : Node) (w : View) (x' : AbstractHotStuffView.Node)
    (h : ProofBuilder.treeOverNatVertexNode
      (AbstractHotStuffView.spec (Private := P) (Message := M) (Nonce := Nonce))
      crypto codec pcall0 st tr id n w = some x') :
    ∃ x e, n w = some x ∧ st.extra w = some e ∧
      (x' = x ∨ ∃ (sp : AbstractHotStuffView.StateProxy P)
          (trk : AbstractHotStuffView.Transition P Nonce),
        sp.node = x ∧ sp.extra = e ∧
        x' = AbstractHotStuffView.nextNodeLocal (pcallAt pcall0 codec w) crypto
          (JoinProgram.codecAt codec w) sp trk) := by
  unfold ProofBuilder.treeOverNatVertexNode at h
  split at h
  · rename_i hm
    obtain ⟨hme, hmn⟩ := hm
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hme
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hmn
    refine ⟨x, e, hx, he, ?_⟩
    simp only [Option.some.injEq] at h
    subst h
    have hge : Dafny.IMap.get st.extra w hme = e := by
      simp [Dafny.IMap.get, he]
    have hgx : Dafny.IMap.get n w hmn = x := by
      simp [Dafny.IMap.get, hx]
    unfold ProofBuilder.treeOverNatVertexNodeKey
    simp only [hge, hgx]
    split
    · left; rfl
    · simp only [AbstractHotStuffView.spec, ProofBuilder.Vertex.build,
        AbstractHotStuffView.nextNode]
      split
      · split
        · right
          exact ⟨_, _, rfl, rfl, rfl⟩
        · left; rfl
      · left; rfl
  · cases h

theorem joinNode_cvoteLocked {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)
    (id : NodeID) (n : Node) (w : View)
    (hold : (viewNode n w).cvote = true → (viewNode n w).lock.isSome = true) :
    let n' := ProofBuilder.treeOverNatVertexNode
      (AbstractHotStuffView.spec (Private := P) (Message := M) (Nonce := Nonce))
      crypto codec pcall0 st tr id n
    (viewNode n' w).cvote = true → (viewNode n' w).lock.isSome = true := by
  intro n'
  simp only [viewNode] at hold ⊢
  cases hx' : n' w with
  | none => simp [AbstractHotStuffView.initNode]
  | some x' =>
    obtain ⟨x, e, hx, -, hc⟩ := joinNode_cases pcall0 crypto codec st tr id n w
      x' hx'
    rw [hx] at hold
    simp only [Option.getD_some] at hold ⊢
    rcases hc with hc | ⟨sp, trk, hsp, -, hc⟩
    · subst hc; exact hold
    · subst hc
      exact ViewStep.nextNodeLocal_cvoteLocked _ _ _ sp trk (hsp ▸ hold)

theorem joinNode_lockSent {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)
    (id : NodeID) (n : Node) (w : View) :
    let n' := ProofBuilder.treeOverNatVertexNode
      (AbstractHotStuffView.spec (Private := P) (Message := M) (Nonce := Nonce))
      crypto codec pcall0 st tr id n
    (viewNode n' w).lock.isSome = true →
      (viewNode n w).lock.isSome = true ∨
      ∃ e, st.extra w = some e ∧ e.send.isSome = true := by
  intro n' hl
  simp only [viewNode] at hl ⊢
  cases hx' : n' w with
  | none => rw [hx'] at hl; simp [AbstractHotStuffView.initNode] at hl
  | some x' =>
    rw [hx'] at hl
    obtain ⟨x, e, hx, he, hc⟩ := joinNode_cases pcall0 crypto codec st tr id n w
      x' hx'
    rw [hx]
    simp only [Option.getD_some] at hl ⊢
    rcases hc with hc | ⟨sp, trk, hsp, hse, hc⟩
    · subst hc; exact Or.inl hl
    · subst hc
      rcases ViewStep.nextNodeLocal_lock_cases _ _ _ sp trk with h1 | h1
      · left; rw [← hsp, ← h1.1]; exact hl
      · obtain ⟨-, -, -, -, -, hs, -⟩ := h1
        exact Or.inr ⟨e, he, hse ▸ hs⟩

theorem joinNode_pvote_cases {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)
    (id : NodeID) (n : Node) (w : View) (hlive : (st.extra w).isSome = true) :
    let n' := ProofBuilder.treeOverNatVertexNode
      (AbstractHotStuffView.spec (Private := P) (Message := M) (Nonce := Nonce))
      crypto codec pcall0 st tr id n
    (viewNode n' w).pvote = (viewNode n w).pvote ∨
    ((viewNode n w).pvote = none ∧ ∃ val pay,
      (viewNode n' w).pvote = some (val, pay) ∧
      (viewNode n' w).vproof.isSome = true ∧
      ∃ (trk : AbstractHotStuffView.Transition P Nonce), ∃ dest ctx l,
        trk.base = .local_ dest ctx l ∧
        (ctx.unseal_ pay ()).isSome = true ∧
        val = (ctx.unseal_ pay ()).get!.1 ∧
        ctx.mayVote pay = true ∧
        AbstractHotStuffView.NotStopped (viewNode n w) ctx) := by
  intro n'
  simp only [viewNode]
  cases hx' : n' w with
  | none =>
    left
    have hnw : n w = none := by
      cases hnw : n w with
      | none => rfl
      | some x =>
        exfalso
        have : (n' w).isSome = true := by
          have hm : Dafny.IMap.Mem st.extra w ∧ Dafny.IMap.Mem n w :=
            ⟨hlive, by simp [Dafny.IMap.Mem, hnw]⟩
          simp only [n', ProofBuilder.treeOverNatVertexNode, hm, and_self,
            dite_true, Option.isSome_some]
        rw [hx'] at this; cases this
    rw [hnw]
  | some x' =>
    obtain ⟨x, e, hx, -, hc⟩ := joinNode_cases pcall0 crypto codec st tr id n w
      x' hx'
    rw [hx]
    simp only [Option.getD_some]
    rcases hc with hc | ⟨sp, trk, hsp, -, hc⟩
    · subst hc; left; rfl
    · subst hc hsp
      rcases ViewStep.nextNodeLocal_pvote_cases _ crypto _ sp trk with h1 | h1
      · left; exact h1
      · right
        obtain ⟨h0, val, pay, hp, hvp, dest, ctx, l, hb, hrest⟩ := h1
        exact ⟨h0, val, pay, hp, hvp, trk, dest, ctx, l, hb, hrest⟩

theorem joinNode_votedHeld {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)
    (id : NodeID) (n : Node) (w : View)
    (hold : (viewNode n w).pvote.isSome = true →
      (viewNode n w).vproof.isSome = true) :
    let n' := ProofBuilder.treeOverNatVertexNode
      (AbstractHotStuffView.spec (Private := P) (Message := M) (Nonce := Nonce))
      crypto codec pcall0 st tr id n
    (viewNode n' w).pvote.isSome = true →
      (viewNode n' w).vproof.isSome = true := by
  intro n'
  simp only [viewNode] at hold ⊢
  cases hx' : n' w with
  | none => simp [AbstractHotStuffView.initNode]
  | some x' =>
    obtain ⟨x, e, hx, -, hc⟩ := joinNode_cases pcall0 crypto codec st tr id n w
      x' hx'
    rw [hx] at hold
    simp only [Option.getD_some] at hold ⊢
    rcases hc with hc | ⟨sp, trk, hsp, -, hc⟩
    · subst hc; exact hold
    · subst hc
      exact ViewStep.nextNodeLocal_votedHeld _ _ _ sp trk (hsp ▸ hold)

end ChainRestriction
