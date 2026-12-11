import Lib4H.Chain.ContextLink

open Runtime (NodeID Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace RefStep

variable {M P Nonce : Type}

abbrev ChildTr (M P Nonce : Type) :=
  ProofBuilder.OverNatTransition
    (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
      P M) Nonce

abbrev ParentTr (P Nonce : Type) :=
  AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P)

noncomputable def joinNode (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P) (ctr : ChildTr M P Nonce) (id : NodeID) (n : Node) : Node :=
  ProofBuilder.treeOverNatVertexNode
    (AbstractHotStuffView.spec (Private := P) (Message := M) (Nonce := Nonce))
    crypto codec pcall0 st ctr id n

noncomputable def joinExtra (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P) (ctr : ChildTr M P Nonce) : ExtraState P :=
  ProofBuilder.treeOverNatVertexExtra
    (AbstractHotStuffView.spec (Private := P) (Message := M) (Nonce := Nonce))
    crypto codec pcall0 st ctr

def destViews (nodes : List (Option Node)) (d : NodeID) :
    View → AbstractChain.ViewNode :=
  match nodes[d]? with
  | some (some n) => (interpretNode n).views
  | _ => fun _ => AbstractChain.initViewNode

noncomputable def interpretTransition (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st st' : State P) (tr : ParentTr P Nonce) :
    AbstractChain.ExtraTransition (Private P) :=
  let apc := interpretPrivateCall pcall0 codec
  let evt := EnumeratedNetwork.transitionEvent crypto tr.base
  let wm : Option View := AbstractChain.msgViewOf apc evt
  let atW (f : View → Bool) : Bool :=
    match wm with
    | some w => f w
    | none => false
  let dest : NodeID := match tr.base with
    | .local_ d _ _ => d
    | .global _ => 0
  let pre := destViews st.nodes dest
  let post := destViews st'.nodes dest
  { priv := interpretPrivate st',
    msend := wm.bind fun w =>
      if ((st.extra w).bind (·.send)).isNone = true ∧
          ((st'.extra w).bind (·.send)).isSome = true
      then (tr.abs w).msend else none,
    certify := fun u => if interpretCertified st u = none then
      interpretCertified st' u else none,
    precommitted := atW (interpretPrecommitted st'),
    committed := atW (interpretCommitted st'),
    accept := atW fun w => (post w).accepted.isSome,
    voted := fun w => decide ((pre w).voted = false ∧ (post w).voted = true),
    prepared := atW fun w => (post w).prepared.isSome,
    locked := atW fun w => (post w).locked.isSome,
    enter := atW fun w => decide ((post w).entry.isSome = true ∧
      (post w).entry =
        AbstractChain.voteEntry apc (interpretPrivate st) dest evt w),
    leave := fun w => (post w).left,
    changed := fun w => (post w).changed,
    committing := fun w => match st'.extra w with
      | some e => e.committing
      | none => false }

noncomputable def ast (st : State P) : AbstractChain.State (Private P) :=
  { stable := st.stable, delay := st.delay, time := st.time,
    extra := interpretExtra st,
    nodes := st.nodes.map fun o => o.map interpretNode }

def NodeStepOk (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P) (ctr : ChildTr M P Nonce)
    (tr : ParentTr P Nonce) (id : NodeID) (n : Node) : Prop :=
  let st' : State P :=
    { st with extra := joinExtra pcall0 crypto codec st ctr,
              nodes := st.nodes.map fun o =>
                o.map (joinNode pcall0 crypto codec st ctr id) }
  interpretNode (joinNode pcall0 crypto codec st ctr id n) =
    AbstractChain.nextNode (interpretPrivateCall pcall0 codec) crypto (ast st)
      { base := tr.base,
        abs := interpretTransition pcall0 crypto codec st st' tr }
      id (interpretNode n)

def ExtraStepOk (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st st' : State P)
    (tr : ParentTr P Nonce) : Prop :=
  interpretExtra st' =
    AbstractChain.nextBase (interpretPrivateCall pcall0 codec) crypto (ast st)
      { base := tr.base,
        abs := interpretTransition pcall0 crypto codec st st' tr }

theorem baseTransitionAt_dest {C : Type} (codec : Codec.Bytes (View × M))
    (t : EnumeratedNetwork.Transition (JoinProgram.MapContext View C) Nonce)
    (w : View) {d : NodeID} {c : C} {l : EnumeratedNetwork.LocalTransition Nonce}
    (h : JoinNetwork.baseTransitionAt codec t w = .local_ d c l) :
    ∃ c' l', t = .local_ d c' l' := by
  cases t with
  | global g => simp [JoinNetwork.baseTransitionAt] at h
  | local_ dest ctx l0 =>
    refine ⟨ctx, l0, ?_⟩
    suffices hd : dest = d by rw [hd]
    unfold JoinNetwork.baseTransitionAt at h
    cases l0 <;> (dsimp only at h) <;> (repeat (split at h)) <;>
      ((try split_ifs at h) <;> simp_all)

theorem wrapTransition_dest {C AS AN : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (ctx0 : C)
    (st : ProofBuilder.AbstractState (Nat → Option AS) (Nat → Option AN))
    (t : EnumeratedNetwork.Transition C Nonce) {d : NodeID} {c : C}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (h : ProofBuilder.wrapTransition crypto codec ctx0 st t = .local_ d c l) :
    ∃ c' l', t = .local_ d c' l' := by
  cases t with
  | global g => simp [ProofBuilder.wrapTransition] at h
  | local_ dest ctx l0 =>
    refine ⟨ctx, l0, ?_⟩
    suffices hd : dest = d by rw [hd]
    unfold ProofBuilder.wrapTransition at h
    cases l0 <;> (dsimp only at h) <;> (repeat (split at h)) <;> simp_all

theorem joinNode_eq_of_not_dest (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P) (ctr : ChildTr M P Nonce) (id : NodeID) (n : Node)
    (hlive : ∀ w, (st.extra w).isSome = true)
    (hd : ∀ d c l, ctr.base = .local_ d c l → id ≠ d) :
    joinNode pcall0 crypto codec st ctr id n = n := by
  funext w
  unfold joinNode ProofBuilder.treeOverNatVertexNode
  split
  · rename_i hm
    obtain ⟨_, hmn⟩ := hm
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hmn
    rw [hx]
    congr 1
    have hgx : Dafny.IMap.get n w hmn = x := by simp [Dafny.IMap.get, hx]
    unfold ProofBuilder.treeOverNatVertexNodeKey
    simp only [hgx]
    split
    · rfl
    · simp only [AbstractHotStuffView.spec, ProofBuilder.Vertex.build,
        AbstractHotStuffView.nextNode]
      split
      · rename_i d c l hb
        obtain ⟨c1, l1, h1⟩ := baseTransitionAt_dest codec _ w hb
        obtain ⟨c2, l2, h2⟩ := wrapTransition_dest crypto codec _ st _ h1
        simp only [hd d c2 l2 h2, false_and, ite_false]
      · rfl
  · rename_i hm
    cases hnw : n w with
    | none => rfl
    | some x =>
      exact absurd ⟨hlive w, by simp [Dafny.IMap.Mem, hnw]⟩ hm

theorem node_other (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P) (ctr : ChildTr M P Nonce)
    (tr : ParentTr P Nonce) (id : NodeID) (n : Node)
    (hlive : ∀ w, (st.extra w).isSome = true)
    (hd : ∀ d c l, ctr.base = .local_ d c l → id ≠ d)
    (hd' : ∀ d c l, tr.base = .local_ d c l → id ≠ d) :
    NodeStepOk pcall0 crypto codec st ctr tr id n := by
  unfold NodeStepOk
  simp only
  rw [joinNode_eq_of_not_dest pcall0 crypto codec st ctr id n hlive hd]
  unfold AbstractChain.nextNode
  split
  · rename_i d c l hb
    simp only [hd' d c l hb, false_and, ite_false]
  · rfl

theorem node_global (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P) (ctr : ChildTr M P Nonce)
    (tr : ParentTr P Nonce) (id : NodeID) (n : Node)
    (hlive : ∀ w, (st.extra w).isSome = true)
    {g : EnumeratedNetwork.GlobalTransition} {g' : EnumeratedNetwork.GlobalTransition}
    (hg : ctr.base = .global g) (hg' : tr.base = .global g') :
    NodeStepOk pcall0 crypto codec st ctr tr id n :=
  node_other pcall0 crypto codec st ctr tr id n hlive
    (fun d c l h => by rw [hg] at h; cases h)
    (fun d c l h => by rw [hg'] at h; cases h)

theorem viewNextNodeLocal_time (pcall : AbstractHotStuffView.PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (sp : AbstractHotStuffView.StateProxy P)
    (trk : AbstractHotStuffView.Transition P Nonce) :
    (AbstractHotStuffView.nextNodeLocal pcall crypto codec sp trk).time =
      match trk.base with
      | .local_ _ _ (.timeout lt) =>
        if lt ≤ sp.time then max lt sp.node.time else sp.node.time
      | _ => sp.node.time := by
  unfold AbstractHotStuffView.nextNodeLocal
  cases hb : trk.base with
  | global _ => rfl
  | local_ dest ctx l =>
    cases l with
    | timeout lt =>
      simp only [AbstractHotStuffView.CommitReceiveTransitionOk,
        AbstractHotStuffView.TimeoutOk, hb, EnumeratedNetwork.transitionEvent]
      by_cases hlt : lt ≤ sp.time
      · simp only [hlt, ite_true]
        split_ifs <;> simp_all [max_def]
      · simp only [hlt, ite_false]
        split_ifs <;> simp_all
    | interrupt =>
      simp only [AbstractHotStuffView.TimeoutOk, hb]
      split_ifs <;> (try split) <;> rfl
    | message cr src msg ps =>
      simp only [AbstractHotStuffView.TimeoutOk, hb]
      split_ifs <;> (try split) <;> rfl

theorem viewNextNode_time (pcall : AbstractHotStuffView.PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (vst : AbstractHotStuffView.State P)
    (trk : AbstractHotStuffView.Transition P Nonce) (id : NodeID)
    (x : AbstractHotStuffView.Node) :
    (AbstractHotStuffView.nextNode pcall crypto codec vst trk id x).time =
      match trk.base with
      | .local_ d _ (.timeout lt) =>
        if id = d ∧ id < vst.nodes.length then
          (if lt ≤ vst.time then max lt x.time else x.time) else x.time
      | _ => x.time := by
  unfold AbstractHotStuffView.nextNode
  cases hb : trk.base with
  | global _ => rfl
  | local_ d c l =>
    simp only
    split_ifs with h
    · obtain ⟨rfl, h2⟩ := h
      rw [viewNextNodeLocal_time, hb]
      cases l with
      | timeout lt =>
        by_cases hlt : lt ≤ vst.time <;> simp [hlt, h2, AbstractHotStuffView.proxy]
      | _ => rfl
    · cases l <;> simp [h]

theorem joinNode_time_view0 (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P) (ctr : ChildTr M P Nonce) (d : NodeID) (n : Node)
    (x : AbstractHotStuffView.Node) (hlive : (st.extra 0).isSome = true)
    (hx : n 0 = some x) {cctx : ChainRestriction.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : ctr.base = .local_ d cctx l) (hd : d < st.nodes.length)
    (hs : (st.nodes[d]'hd).isSome = true) :
    (viewNode (joinNode pcall0 crypto codec st ctr d n) 0).time =
      match l with
      | .timeout lt => if lt ≤ st.time then max lt x.time else x.time
      | _ => x.time := by
  have hm : Dafny.IMap.Mem st.extra 0 ∧ Dafny.IMap.Mem n 0 :=
    ⟨hlive, by simp [Dafny.IMap.Mem, hx]⟩
  have hgx : Dafny.IMap.get n 0 hm.2 = x := by simp [Dafny.IMap.get, hx]
  simp only [viewNode, joinNode, ProofBuilder.treeOverNatVertexNode, hm,
    and_self, dite_true, Option.getD_some]
  unfold ProofBuilder.treeOverNatVertexNodeKey
  simp only [hgx]
  have hlen : (ProofBuilder.nodesOverNat st.nodes 0).length = st.nodes.length := by
    simp [ProofBuilder.nodesOverNat]
  split
  · cases l with
    | timeout lt =>
      exfalso
      rename_i hnoop
      simp [JoinNetwork.transitionAt, ProofBuilder.wrapTransition, hb, hd,
        hs, JoinNetwork.baseTransitionAt] at hnoop
    | _ => rfl
  · simp only [AbstractHotStuffView.spec, ProofBuilder.Vertex.build]
    rw [viewNextNode_time]
    simp only [JoinNetwork.transitionAt, ProofBuilder.wrapTransition, hb, hd,
      hs, dite_true, ite_true]
    cases l with
    | timeout lt => simp [JoinNetwork.baseTransitionAt, hlen, hd]
    | interrupt =>
      simp only [JoinNetwork.baseTransitionAt]
      split <;> (repeat' split at *) <;> simp_all
    | message cr src msg ps =>
      simp only [JoinNetwork.baseTransitionAt]
      split <;> (repeat' split at *) <;> simp_all

theorem node_time (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P) (ctr : ChildTr M P Nonce)
    (tr : ParentTr P Nonce) (abs : AbstractChain.ExtraTransition (Private P))
    (d : NodeID) (n : Node) (x : AbstractHotStuffView.Node)
    (hlive : (st.extra 0).isSome = true) (hx : n 0 = some x)
    {cctx : ChainRestriction.Context} {ctx : ChainAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : ctr.base = .local_ d cctx l) (hbp : tr.base = .local_ d ctx l)
    (hd : d < st.nodes.length) (hs : (st.nodes[d]'hd).isSome = true) :
    (interpretNode (joinNode pcall0 crypto codec st ctr d n)).time =
      (AbstractChain.nextNode (interpretPrivateCall pcall0 codec) crypto (ast st)
        { base := tr.base, abs := abs } d (interpretNode n)).time := by
  have h0 := joinNode_time_view0 pcall0 crypto codec st ctr d n x hlive hx hb
    hd hs
  simp only [interpretNode] at h0 ⊢
  rw [h0]
  have hl : (ast st).nodes.length = st.nodes.length := by simp [ast]
  simp only [AbstractChain.nextNode, hbp, true_and, hl, hd, ite_true,
    AbstractChain.nextNodeLocal, viewNode, hx, Option.getD_some]
  cases l with
  | timeout lt =>
    by_cases hlt : lt ≤ st.time <;> simp [hlt, ast]
  | _ => rfl

end RefStep

end ChainRestriction
