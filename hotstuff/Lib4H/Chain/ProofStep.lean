import Lib4H.Chain.VotedAbove
import Lib4H.Chain.EdgeInit

open Runtime (NodeID)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace ProofStep

theorem wrap_local {M C NN AS AN : Type} (crypto : Cryptosystem NN)
    (codec : Codec.Bytes M) (ctx0 : C)
    (st : ProofBuilder.AbstractState (Nat → Option AS) (Nat → Option AN))
    (dest : NodeID) (c : C) (l : EnumeratedNetwork.LocalTransition NN)
    (h : dest < st.nodes.length) (hs : (st.nodes[dest]'h).isSome = true) :
    ProofBuilder.wrapTransition crypto codec ctx0 st (.local_ dest c l) =
      .local_ dest c l := by
  unfold ProofBuilder.wrapTransition
  simp only [h, dite_true, hs, ite_true]
  cases l <;> rfl

theorem wrap_dest {M C NN AS AN : Type} (crypto : Cryptosystem NN)
    (codec : Codec.Bytes M) (ctx0 : C)
    (st : ProofBuilder.AbstractState (Nat → Option AS) (Nat → Option AN))
    (b : EnumeratedNetwork.Transition C NN) (d : NodeID) (c : C)
    (l : EnumeratedNetwork.LocalTransition NN)
    (h : ProofBuilder.wrapTransition crypto codec ctx0 st b = .local_ d c l) :
    ∃ c0 l0, b = .local_ d c0 l0 := by
  unfold ProofBuilder.wrapTransition at h
  cases b with
  | global g => cases h
  | local_ dest c' l' =>
    refine ⟨c', l', ?_⟩
    cases l' <;> (simp only at h; split at h <;> (try split at h) <;>
      (cases h; rfl))

theorem baseTransitionAt_local_cases {C NN M : Type}
    (codec : Codec.Bytes (View × M))
    (d : NodeID) (c : JoinProgram.MapContext View C)
    (l : EnumeratedNetwork.LocalTransition NN) (w : View) :
    JoinNetwork.baseTransitionAt codec (.local_ d c l) w = .global .noop ∨
    (∃ t, l = .timeout t ∧ JoinNetwork.baseTransitionAt codec (.local_ d c l) w =
      .local_ d (c.kctx w) (.timeout t)) ∨
    (∃ cr src msg ps kmsg, l = .message cr src msg ps ∧
      codec.dec msg = some kmsg ∧ kmsg.1 = w ∧
      JoinNetwork.baseTransitionAt codec (.local_ d c l) w =
        .local_ d (c.kctx w) l) ∨
    JoinNetwork.baseTransitionAt codec (.local_ d c l) w =
      .local_ d (c.kctx w) .interrupt := by
  unfold JoinNetwork.baseTransitionAt
  cases l with
  | timeout t => exact Or.inr (Or.inl ⟨t, rfl, rfl⟩)
  | interrupt =>
    simp only
    by_cases hm : w ∈ (if c.iter.length = (JoinProgram.setOf_ c.iter).card
        then c.iter else [])
    · exact Or.inr (Or.inr (Or.inr (by simp only [hm, ite_true])))
    · exact Or.inl (by simp only [hm, ite_false])
  | message cr src msg ps =>
    simp only
    cases hd : codec.dec msg with
    | none =>
      simp only
      by_cases hm : w ∈ (if c.iter.length = (JoinProgram.setOf_ c.iter).card
          then c.iter else [])
      · exact Or.inr (Or.inr (Or.inr (by simp only [hm, ite_true])))
      · exact Or.inl (by simp only [hm, ite_false])
    | some kmsg =>
      simp only
      by_cases hk : kmsg.1 = w
      · simp only [hk, ite_true]
        exact Or.inr (Or.inr (Or.inl ⟨cr, src, msg, ps, kmsg, rfl, hd, hk, by
          simp⟩))
      · simp only [hk, ite_false]
        by_cases hm : w ∈ (if c.iter.length = (JoinProgram.setOf_ c.iter).card
            then c.iter else [])
        · exact Or.inr (Or.inr (Or.inr (by simp only [hm, ite_true])))
        · exact Or.inl (by simp only [hm, ite_false])

theorem baseTransitionAt_dest {C NN M : Type} (codec : Codec.Bytes (View × M))
    (b : EnumeratedNetwork.Transition (JoinProgram.MapContext View C) NN)
    (w : View) (d : NodeID) (c : C) (l : EnumeratedNetwork.LocalTransition NN)
    (h : JoinNetwork.baseTransitionAt codec b w = .local_ d c l) :
    ∃ c0 l0, b = .local_ d c0 l0 := by
  cases b with
  | global g => simp [JoinNetwork.baseTransitionAt] at h
  | local_ d0 c0 l0 =>
    rcases baseTransitionAt_local_cases codec d0 c0 l0 w with
      h1 | ⟨_, _, h1⟩ | ⟨_, _, _, _, _, _, _, _, h1⟩ | h1 <;>
      (rw [h1] at h; simp only [EnumeratedNetwork.Transition.local_.injEq,
        reduceCtorEq] at h)
    all_goals exact ⟨c0, l0, by rw [h.1]⟩

theorem honest_present {N : Type} (nodes : List (Option N)) (id : NodeID) (n : N)
    (hn : HonestNode nodes id n) :
    ∃ h : id < nodes.length, (nodes[id]'h).isSome = true := by
  have hid : id < nodes.length := (List.getElem?_eq_some_iff.mp hn).1
  have hn' : nodes[id]? = some (some n) := hn
  rw [List.getElem?_eq_getElem hid] at hn'
  exact ⟨hid, by simp at hn'; simp [hn']⟩

theorem joinNode_cases_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)
    (id : NodeID) (n : Node) (hn : HonestNode st.nodes id n) (w : View)
    (x' : AbstractHotStuffView.Node)
    (h : ProofBuilder.treeOverNatVertexNode
      (AbstractHotStuffView.spec (Private := P) (Message := M) (Nonce := Nonce))
      crypto codec pcall0 st tr id n w = some x') :
    ∃ x e, n w = some x ∧ st.extra w = some e ∧
      (x' = x ∨ ∃ (sp : AbstractHotStuffView.StateProxy P),
        sp.node = x ∧ sp.extra = e ∧
        x' = AbstractHotStuffView.nextNodeLocal (pcallAt pcall0 codec w) crypto
          (JoinProgram.codecAt codec w) sp (JoinNetwork.transitionAt codec tr w)) := by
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
      · rename_i dest c l hb
        split
        · rename_i hid
          right
          refine ⟨AbstractHotStuffView.proxy
            ⟨st.stable, st.delay, st.time, e, ProofBuilder.nodesOverNat st.nodes w⟩
            x, rfl, rfl, ?_⟩
          simp only [JoinNetwork.transitionAt] at hb
          obtain ⟨c0, l0, hw⟩ := baseTransitionAt_dest codec _ w dest c l hb
          obtain ⟨c1, l1, htb⟩ := wrap_dest crypto codec _ st tr.base dest c0 l0 hw
          obtain ⟨hlt, hs⟩ := honest_present st.nodes id n hn
          obtain ⟨hide, -⟩ := hid
          subst hide
          have hW : ∀ c0', ProofBuilder.wrapTransition crypto codec c0' st tr.base =
              tr.base := fun c0' => by
            rw [htb]; exact wrap_local crypto codec c0' st id c1 l1 hlt hs
          rw [hW]
          rfl
        · left; rfl
      · left; rfl
  · cases h

open AbstractHotStuffView in
theorem nextNodeViewProof_new {P Nonce : Type} (pcall : PrivateCall P)
    (crypto : Cryptosystem Nonce) (st : StateProxy P)
    (tr : AbstractHotStuffView.Transition P Nonce)
    (h0 : st.node.vproof = none)
    (q : ViewProof × ViewValue × Option ValueCertificate)
    (h : nextNodeViewProof pcall crypto st tr = some q) :
    ∃ dest ctx l, tr.base = .local_ dest ctx l ∧
      ((l = .interrupt ∧ ∃ val oc, ctx.interrupt () = .propose val q.1 oc) ∨
        ∃ cr src msg ps, l = .message cr src msg ps) := by
  unfold nextNodeViewProof at h
  simp only [h0, Option.isSome_none, Bool.false_eq_true, ite_false] at h
  cases hb : tr.base with
  | global g => rw [hb] at h; simp at h
  | local_ dest ctx l =>
    rw [hb] at h
    refine ⟨dest, ctx, l, rfl, ?_⟩
    cases l with
    | timeout t => simp at h
    | message cr src msg ps => exact Or.inr ⟨cr, src, msg, ps, rfl⟩
    | interrupt =>
      left
      refine ⟨rfl, ?_⟩
      simp only at h
      split_ifs at h with hw
      · split at h
        · rename_i val pay oc hi
          simp only [Option.some.injEq] at h
          subst h
          exact ⟨val, oc, hi⟩
        · cases h

theorem context_kctx {Msg : Type} (codec : Codec.Bytes (View × Msg))
    (evt : Runtime.Event) (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query)
    (ctx : ChainAPI.Context) (w : View) :
    (ChainImplementation.context codec evt qy ctx).kctx w =
      { ChainImplementation.viewReads ctx.toReads qy w with
        interrupt := ChainImplementation.viewInterrupt ctx w } := by
  unfold ChainImplementation.context
  cases evt <;> simp only <;> (try split) <;> rfl

theorem viewInterrupt_propose (ctx : ChainAPI.Context) (w : View)
    (val : ViewValue) (pay : ViewProof) (oc : Option ValueCertificate)
    (h : ChainImplementation.viewInterrupt ctx w () = .propose val pay oc) :
    ∃ b qc e, ctx.interrupt () = .propose w b qc e := by
  simp only [ChainImplementation.viewInterrupt] at h
  split at h
  · rename_i w' b qc e hi
    split at h
    · rename_i hw; subst hw; exact ⟨b, qc, e, hi⟩
    · cases h
  · split at h <;> cases h
  · cases h

theorem joinNode_vproof_new {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)
    (id : NodeID) (n : Node) (hn : HonestNode st.nodes id n)
    (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query)
    (ctx : ChainAPI.Context) (dest : NodeID)
    (jctx : JoinProgram.MapContext View HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ dest jctx l)
    (hk : ∀ w, jctx.kctx w =
      { ChainImplementation.viewReads ctx.toReads qy w with
        interrupt := ChainImplementation.viewInterrupt ctx w })
    (u : View) (h0 : (viewNode n u).vproof = none)
    (h1 : (viewNode (ProofBuilder.treeOverNatVertexNode
      (AbstractHotStuffView.spec (Private := P) (Message := M) (Nonce := Nonce))
      crypto codec pcall0 st tr id n) u).vproof.isSome = true) :
    ChainImplementation.messageView codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) = some u ∨
      ∃ b qc e, ctx.interrupt () = .propose u b qc e := by
  simp only [viewNode] at h0 h1
  cases hx' : ProofBuilder.treeOverNatVertexNode
      (AbstractHotStuffView.spec (Private := P) (Message := M) (Nonce := Nonce))
      crypto codec pcall0 st tr id n u with
  | none => rw [hx'] at h1; simp [AbstractHotStuffView.initNode] at h1
  | some x' =>
    rw [hx'] at h1
    obtain ⟨x, e, hx, -, hc⟩ :=
      joinNode_cases_at pcall0 crypto codec st tr id n hn u x' hx'
    rw [hx] at h0
    simp only [Option.getD_some] at h0 h1
    rcases hc with hc | ⟨sp, hsp, -, hc⟩
    · subst hc; rw [h0] at h1; cases h1
    · subst hc
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp h1
      rw [ViewStep.nextNodeLocal_vproof] at hq
      have h0' : sp.node.vproof = none := by rw [hsp]; exact h0
      cases htb : (JoinNetwork.transitionAt codec tr u).base with
      | global g =>
        rw [htb] at hq; simp only at hq; rw [h0'] at hq; cases hq
      | local_ d' c' l' =>
        rw [htb] at hq
        simp only at hq
        obtain ⟨d2, c2, l2, hb2, hcase⟩ := nextNodeViewProof_new _ crypto sp _ h0' q hq
        rw [htb] at hb2
        simp only [EnumeratedNetwork.Transition.local_.injEq] at hb2
        obtain ⟨-, rfl, rfl⟩ := hb2
        simp only [JoinNetwork.transitionAt, hb] at htb
        rcases baseTransitionAt_local_cases codec dest jctx l u with
          h2 | ⟨t, -, h2⟩ | ⟨cr, src, msg, ps, kmsg, hl, hd, hku, h2⟩ | h2 <;>
          rw [h2] at htb <;>
          simp only [EnumeratedNetwork.Transition.local_.injEq, reduceCtorEq]
            at htb
        · obtain ⟨-, -, rfl⟩ := htb
          rcases hcase with ⟨h3, -⟩ | ⟨_, _, _, _, h3⟩ <;> cases h3
        · left
          rw [hb, hl]
          simp only [EnumeratedNetwork.transitionEvent,
            ChainImplementation.messageView, hd, Option.map_some, hku]
        · obtain ⟨-, hc2, rfl⟩ := htb
          rcases hcase with ⟨-, val, oc, hi⟩ | ⟨_, _, _, _, h3⟩
          · right
            rw [← hc2, hk u] at hi
            exact viewInterrupt_propose ctx u val q.1 oc hi
          · cases h3

theorem baseTransitionAt_ctx {C NN M : Type} (codec : Codec.Bytes (View × M))
    (d : NodeID) (c0 : JoinProgram.MapContext View C)
    (l0 : EnumeratedNetwork.LocalTransition NN) (w : View) (d' : NodeID) (c : C)
    (l : EnumeratedNetwork.LocalTransition NN)
    (h : JoinNetwork.baseTransitionAt codec (.local_ d c0 l0) w = .local_ d' c l) :
    c = c0.kctx w := by
  rcases baseTransitionAt_local_cases codec d c0 l0 w with
    h1 | ⟨_, _, h1⟩ | ⟨_, _, _, _, _, _, _, _, h1⟩ | h1 <;>
    (rw [h1] at h; simp only [EnumeratedNetwork.Transition.local_.injEq,
      reduceCtorEq] at h)
  all_goals exact h.2.1.symm

theorem joinNode_proofDecodes {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)
    (id : NodeID) (n : Node) (hn : HonestNode st.nodes id n)
    (hctx : ∀ dest (jctx : JoinProgram.MapContext View HotStuffViewAPI.Context) l,
      tr.base = .local_ dest jctx l → ∀ w,
      (∀ p, ((jctx.kctx w).unseal_ p ()).isSome = true →
        (AbstractChain.proposalBlock p).isSome = true) ∧
      (∀ val pay oc, (jctx.kctx w).interrupt () = .propose val pay oc →
        (AbstractChain.proposalBlock pay).isSome = true))
    (hold : ∀ w, ProofDecodes (viewNode n w)) :
    ∀ w, ProofDecodes (viewNode (ProofBuilder.treeOverNatVertexNode
      (AbstractHotStuffView.spec (Private := P) (Message := M) (Nonce := Nonce))
      crypto codec pcall0 st tr id n) w) := by
  intro w
  simp only [viewNode]
  cases hx' : ProofBuilder.treeOverNatVertexNode
      (AbstractHotStuffView.spec (Private := P) (Message := M) (Nonce := Nonce))
      crypto codec pcall0 st tr id n w with
  | none => intro p hp; simp [AbstractHotStuffView.initNode] at hp
  | some x' =>
    obtain ⟨x, e, hx, -, hc⟩ :=
      joinNode_cases_at pcall0 crypto codec st tr id n hn w x' hx'
    have hw := hold w
    simp only [viewNode, hx, Option.getD_some] at hw
    simp only [Option.getD_some]
    rcases hc with hc | ⟨sp, hsp, -, hc⟩
    · subst hc; exact hw
    · subst hc
      apply nextNodeLocal_proofDecodes _ crypto _ sp _ (hsp ▸ hw)
      intro d c l htb
      simp only [JoinNetwork.transitionAt] at htb
      obtain ⟨c0, l0, hb⟩ := baseTransitionAt_dest codec tr.base w d c l htb
      rw [hb] at htb
      have := baseTransitionAt_ctx codec d c0 l0 w d c l htb
      subst this
      exact hctx d c0 l0 hb w

theorem joinNode_proofDecodes_chain {M P Nonce : Type}
    (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)
    (id : NodeID) (n : Node) (hn : HonestNode st.nodes id n)
    (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query)
    (hchain : ∀ dest (jctx : JoinProgram.MapContext View HotStuffViewAPI.Context) l,
      tr.base = .local_ dest jctx l → ∃ ctx : ChainAPI.Context, ∀ w,
      jctx.kctx w = { ChainImplementation.viewReads ctx.toReads qy w with
        interrupt := ChainImplementation.viewInterrupt ctx w })
    (hold : ∀ w, ProofDecodes (viewNode n w)) :
    ∀ w, ProofDecodes (viewNode (ProofBuilder.treeOverNatVertexNode
      (AbstractHotStuffView.spec (Private := P) (Message := M) (Nonce := Nonce))
      crypto codec pcall0 st tr id n) w) := by
  apply joinNode_proofDecodes pcall0 crypto codec st tr id n hn _ hold
  intro dest jctx l hb w
  obtain ⟨ctx, hk⟩ := hchain dest jctx l hb
  rw [hk w]
  exact contextDecodes_viewReads ctx qy w

theorem proofDecodes_init (nodes : List (Option Node)) (h : InitRecords nodes)
    (id : NodeID) (n : Node) (hn : HonestNode nodes id n) :
    ∀ w, ProofDecodes (viewNode n w) := by
  intro w p hp
  rw [h id n w hn] at hp
  simp [AbstractHotStuffView.initNode] at hp

theorem heldCovered (n : Node) (r : ChainAPI.Reads)
    (hdec : ∀ u, ProofDecodes (viewNode n u))
    (hS2 : AbstractChain.AcceptCovered (interpretNode n) r) :
    ∀ u, (viewNode n u).vproof.isSome = true → u ≤ r.curView () := by
  intro u hu
  apply hS2 u
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hu
  have := hdec u p hp
  simp only [interpretNode, interpretViewNode, hp, Option.bind_some]
  exact this

theorem proposeCovered_form {Private : Type}
    (pcall : AbstractChain.PrivateCall Private)
    (extra : AbstractChain.ExtraState Private) (node : AbstractChain.Node)
    (id : NodeID) (evt : Runtime.Event) (r : ChainAPI.Reads)
    (i : ChainAPI.InterruptR) (msgv : Option View)
    (hmv : AbstractChain.msgViewOf pcall evt = msgv)
    (h : AbstractChain.ProposeCovered pcall extra node id evt r i) :
    ∀ u b qc e, i = .propose u b qc e →
      u ≤ r.curView () ∨ msgv = some u ∨
      ∃ v, u = v + 1 ∧ msgv = some v ∧
        (AbstractChain.CommitStep pcall extra r (node.views v) id evt v ∨
          AbstractChain.ViewChangeStep pcall extra.priv r id evt v) := by
  intro u b qc e hi
  subst hi
  simp only [AbstractChain.ProposeCovered, AbstractChain.EntersOnStep, hmv] at h
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem joinNode_global_keep {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)
    (id : NodeID) (n : Node) (hn : HonestNode st.nodes id n)
    (g : EnumeratedNetwork.GlobalTransition) (hb : tr.base = .global g)
    (w : View) (hlive : (st.extra w).isSome = true) :
    let n' := ProofBuilder.treeOverNatVertexNode
      (AbstractHotStuffView.spec (Private := P) (Message := M) (Nonce := Nonce))
      crypto codec pcall0 st tr id n
    (viewNode n' w).pvote = (viewNode n w).pvote ∧
      (viewNode n' w).vproof = (viewNode n w).vproof := by
  intro n'
  simp only [viewNode]
  cases hx' : n' w with
  | none =>
    have hnw : n w = none := by
      cases hnw : n w with
      | none => rfl
      | some x =>
        exfalso
        have := joinNode_live pcall0 crypto codec st tr id n w hlive
          (by simp [hnw])
        simp only [n'] at hx'
        rw [hx'] at this; cases this
    rw [hnw]; exact ⟨rfl, rfl⟩
  | some x' =>
    obtain ⟨x, e, hx, -, hc⟩ :=
      joinNode_cases_at pcall0 crypto codec st tr id n hn w x' hx'
    rw [hx]
    simp only [Option.getD_some]
    rcases hc with hc | ⟨sp, hsp, -, hc⟩
    · subst hc; exact ⟨rfl, rfl⟩
    · subst hc hsp
      have htb : (JoinNetwork.transitionAt codec tr w).base = .global g := by
        simp only [JoinNetwork.transitionAt, hb, JoinNetwork.baseTransitionAt]
      rw [ViewStep.nextNodeLocal_pvote, ViewStep.nextNodeLocal_vproof, htb]
      exact ⟨rfl, rfl⟩

theorem joinNode_hpnew {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)
    (id : NodeID) (n : Node) (hn : HonestNode st.nodes id n)
    (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query)
    (ctx : ChainAPI.Context) (dest : NodeID)
    (jctx : JoinProgram.MapContext View HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ dest jctx l)
    (hk : ∀ w, jctx.kctx w =
      { ChainImplementation.viewReads ctx.toReads qy w with
        interrupt := ChainImplementation.viewInterrupt ctx w })
    (msgv : Option View) (entersNext : View → Prop)
    (hmsgv : ChainImplementation.messageView codec
      (EnumeratedNetwork.transitionEvent crypto tr.base) = msgv)
    (hS6 : ∀ u b qc e, ctx.interrupt () = .propose u b qc e →
      u ≤ ctx.curView () ∨ msgv = some u ∨
      ∃ v, u = v + 1 ∧ msgv = some v ∧ entersNext v) :
    let n' := ProofBuilder.treeOverNatVertexNode
      (AbstractHotStuffView.spec (Private := P) (Message := M) (Nonce := Nonce))
      crypto codec pcall0 st tr id n
    ∀ u val pay, (viewNode n' u).pvote = some (val, pay) →
      (viewNode n u).pvote = some (val, pay) ∨
      ((ChainImplementation.viewReads ctx.toReads qy u).mayVote pay = true ∧
        ((viewNode n u).vproof.isSome = true ∨ msgv = some u ∨
          u ≤ ctx.toReads.curView () ∨
          ∃ v, u = v + 1 ∧ msgv = some v ∧ entersNext v)) := by
  intro n' u val pay hp
  have hvn : ∀ (x' : AbstractHotStuffView.Node), n' u = some x' →
      viewNode n' u = x' := fun x' hx' => by simp [viewNode, hx']
  cases hx' : n' u with
  | none =>
    simp only [viewNode, hx', Option.getD_none] at hp
    simp [AbstractHotStuffView.initNode] at hp
  | some x' =>
    rw [hvn x' hx'] at hp
    obtain ⟨x, e, hx, -, hc⟩ :=
      joinNode_cases_at pcall0 crypto codec st tr id n hn u x' hx'
    have hvx : viewNode n u = x := by simp [viewNode, hx]
    rw [hvx]
    rcases hc with hc | ⟨sp, hsp, -, hc⟩
    · subst hc; exact Or.inl hp
    · rcases ViewStep.nextNodeLocal_pvote_cases _ crypto _ sp
          (JoinNetwork.transitionAt codec tr u) with h1 | h1
      · left; rw [← hsp, ← h1, ← hc]; exact hp
      · obtain ⟨-, val', pay', hp', hvp, d, c, l', htb, -, -, hmay, -⟩ := h1
        rw [hc, hp'] at hp
        simp only [Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨-, rfl⟩ := hp
        right
        simp only [JoinNetwork.transitionAt, hb] at htb
        have hc' := baseTransitionAt_ctx codec dest jctx l u d c l' htb
        rw [hc', hk u] at hmay
        refine ⟨hmay, ?_⟩
        by_cases hv : x.vproof.isSome = true
        · exact Or.inl hv
        · have h0 : (viewNode n u).vproof = none := by
            rw [hvx]; simpa using hv
          have h1 : (viewNode n' u).vproof.isSome = true := by
            rw [hvn x' hx', hc]; exact hvp
          rcases joinNode_vproof_new pcall0 crypto codec st tr id n hn qy ctx
              dest jctx l hb hk u h0 h1 with hm | ⟨b, qc, e', hi⟩
          · exact Or.inr (Or.inl (hmsgv ▸ hm))
          · rcases hS6 u b qc e' hi with h | h | h
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inr h))

theorem joinNode_votedAbove {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)
    (id : NodeID) (n : Node) (hn : HonestNode st.nodes id n)
    (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query)
    (ctx : ChainAPI.Context) (dest : NodeID)
    (jctx : JoinProgram.MapContext View HotStuffViewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ dest jctx l)
    (hk : ∀ w, jctx.kctx w =
      { ChainImplementation.viewReads ctx.toReads qy w with
        interrupt := ChainImplementation.viewInterrupt ctx w })
    (msgv : Option View) (entersNext : View → Prop)
    (hmsgv : ChainImplementation.messageView codec
      (EnumeratedNetwork.transitionEvent crypto tr.base) = msgv)
    (hold : VotedAboveAt n) (hcl : CommitVoteLockedAt n)
    (hheld : ∀ u, (viewNode n u).pvote.isSome = true →
      (viewNode n u).vproof.isSome = true)
    (hdec : ∀ u, ProofDecodes (viewNode n u))
    (hS1 : ∀ w c, (viewNode n w).lock = some c →
      ∃ l, ctx.lockedQC () = some l ∧ w ≤ l.view)
    (hS2 : AbstractChain.AcceptCovered (interpretNode n) ctx.toReads)
    (hS6 : ∀ u b qc e, ctx.interrupt () = .propose u b qc e →
      u ≤ ctx.curView () ∨ msgv = some u ∨
      ∃ v, u = v + 1 ∧ msgv = some v ∧ entersNext v)
    (hcnew : ∀ v, (viewNode (ProofBuilder.treeOverNatVertexNode
        (AbstractHotStuffView.spec (Private := P) (Message := M)
          (Nonce := Nonce)) crypto codec pcall0 st tr id n) v).cvote = true →
      (viewNode n v).cvote = true ∨
      (msgv = some v ∧ ¬ entersNext v ∧ ¬ ctx.curView () > v)) :
    VotedAboveAt (ProofBuilder.treeOverNatVertexNode
      (AbstractHotStuffView.spec (Private := P) (Message := M) (Nonce := Nonce))
      crypto codec pcall0 st tr id n) :=
  votedAbove_step_of_facts n _ ctx.toReads qy msgv entersNext hold hcl hS1
    (voteCovered_of_acceptCovered n ctx.toReads hheld hdec hS2)
    (heldCovered n ctx.toReads hdec hS2) hcnew
    (joinNode_hpnew pcall0 crypto codec st tr id n hn qy ctx dest jctx l hb hk
      msgv entersNext hmsgv hS6)

end ProofStep

end ChainRestriction
