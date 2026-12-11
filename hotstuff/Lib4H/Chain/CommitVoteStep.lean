import Lib4H.Chain.VotedAbove

open Runtime (NodeID)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace ViewStep

open AbstractHotStuffView

variable {P M Nonce : Type}

theorem nextNodeLocal_cvote_new (pcall : PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (st : StateProxy P) (tr : AbstractHotStuffView.Transition P Nonce) :
    (nextNodeLocal pcall crypto codec st tr).cvote = true →
    st.node.cvote = true ∨
    ∃ dest ctx created src msg presigs,
      tr.base = .local_ dest ctx (.message created src msg presigs) ∧
      ¬ CommitReceiveTransitionOk codec pcall st dest
          (EnumeratedNetwork.transitionEvent crypto tr.base) ctx.unseal_ ∧
      ¬ NewViewReceiveTransitionOk codec pcall st dest
          (EnumeratedNetwork.transitionEvent crypto tr.base) ctx.unseal_
          ctx.checkEntry ctx.checkEarlierCertificate ∧
      NotStopped st.node ctx := by
  unfold nextNodeLocal
  cases hb : tr.base with
  | global _ => intro h; exact Or.inl h
  | local_ dest ctx l =>
    simp only
    split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
    all_goals try (intro h; exact Or.inl h)
    all_goals try (split <;> (intro h; exact Or.inl h))
    all_goals (
      intro h
      right
      obtain ⟨hmsg, -, -, hnv⟩ := h3
      cases l with
      | message created src msg presigs =>
        refine ⟨dest, ctx, created, src, msg, presigs, rfl, h1, hnv, ?_⟩
        simpa using h
      | _ => simp at hmsg)

end ViewStep

end ChainRestriction

namespace ChainRestriction

theorem baseTransitionAt_message {C Nonce M : Type}
    (codec : Codec.Bytes (View × M))
    (tr0 : EnumeratedNetwork.Transition (JoinProgram.MapContext View C) Nonce)
    (w : View) (dest : NodeID) (c : C) (created : Runtime.Time) (src : NodeID)
    (msg : Runtime.Message) (presigs : List (Runtime.Message × Nonce))
    (h : JoinNetwork.baseTransitionAt codec tr0 w =
      .local_ dest c (.message created src msg presigs)) :
    ∃ jctx m, tr0 = .local_ dest jctx (.message created src msg presigs) ∧
      codec.dec msg = some (w, m) ∧ c = jctx.kctx w := by
  cases tr0 with
  | global g => simp [JoinNetwork.baseTransitionAt] at h
  | local_ d jc l =>
    cases l with
    | timeout t => simp [JoinNetwork.baseTransitionAt] at h
    | interrupt =>
      simp only [JoinNetwork.baseTransitionAt] at h
      split_ifs at h <;> simp at h
    | message cr s ms ps =>
      simp only [JoinNetwork.baseTransitionAt] at h
      split at h
      · rename_i kmsg hk
        by_cases hw : kmsg.1 = w
        · simp only [hw, ite_true, EnumeratedNetwork.Transition.local_.injEq,
            EnumeratedNetwork.LocalTransition.message.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
          obtain ⟨k, m⟩ := kmsg
          simp only at hw
          subst hw
          exact ⟨jc, m, rfl, hk, rfl⟩
        · simp only [hw, ite_false] at h
          split_ifs at h <;> simp at h
      · split_ifs at h <;> simp at h

theorem wrapTransition_local_dest {M C NN AS AN : Type}
    (crypto : Cryptosystem NN) (codec : Codec.Bytes M) (ctx0 : C)
    (st : ProofBuilder.AbstractState (Nat → Option AS) (Nat → Option AN))
    (dest : NodeID) (ctx : C) (l : EnumeratedNetwork.LocalTransition NN) :
    ∃ c, ProofBuilder.wrapTransition crypto codec ctx0 st (.local_ dest ctx l) =
      .local_ dest c l := by
  simp only [ProofBuilder.wrapTransition]
  split_ifs <;> exact ⟨_, by cases l <;> rfl⟩

theorem wrapTransition_local {M C NN AS AN : Type}
    (crypto : Cryptosystem NN) (codec : Codec.Bytes M) (ctx0 : C)
    (st : ProofBuilder.AbstractState (Nat → Option AS) (Nat → Option AN))
    (dest : NodeID) (ctx : C) (l : EnumeratedNetwork.LocalTransition NN)
    (nd : Nat → Option AN) (hd : st.nodes[dest]? = some (some nd)) :
    ProofBuilder.wrapTransition crypto codec ctx0 st (.local_ dest ctx l) =
      .local_ dest ctx l := by
  have hlt : dest < st.nodes.length := by
    rcases Nat.lt_or_ge dest st.nodes.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hd; cases hd
  have hget : st.nodes[dest]'hlt = some nd := by
    rw [List.getElem?_eq_getElem hlt] at hd; simpa using hd
  simp only [ProofBuilder.wrapTransition, hlt, dite_true, hget,
    Option.isSome_some, ite_true]
  cases l <;> rfl

theorem wrapTransition_eq_local {M C NN AS AN : Type}
    (crypto : Cryptosystem NN) (codec : Codec.Bytes M) (ctx0 : C)
    (st : ProofBuilder.AbstractState (Nat → Option AS) (Nat → Option AN))
    (t : EnumeratedNetwork.Transition C NN) (dest : NodeID) (c : C)
    (l : EnumeratedNetwork.LocalTransition NN) (nd : Nat → Option AN)
    (hd : st.nodes[dest]? = some (some nd))
    (h : ProofBuilder.wrapTransition crypto codec ctx0 st t =
      .local_ dest c l) : t = .local_ dest c l := by
  cases t with
  | global g => simp [ProofBuilder.wrapTransition] at h
  | local_ d0 c0 l0 =>
    obtain ⟨c', hc'⟩ := wrapTransition_local_dest crypto codec ctx0 st d0 c0 l0
    have h' := h
    rw [hc'] at h'
    simp only [EnumeratedNetwork.Transition.local_.injEq] at h'
    obtain ⟨rfl, -, rfl⟩ := h'
    rw [wrapTransition_local crypto codec ctx0 st d0 c0 l0 nd hd] at h
    exact h

def joinViewState {P : Type} (st : State P)
    (e : AbstractHotStuffView.ExtraState P) (w : View) :
    AbstractHotStuffView.State P :=
  ⟨st.stable, st.delay, st.time, e, ProofBuilder.nodesOverNat st.nodes w⟩

theorem joinNode_cvote_new {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)
    (id : NodeID) (n : Node) (w : View) (hid : HonestNode st.nodes id n) :
    let n' := ProofBuilder.treeOverNatVertexNode
      (AbstractHotStuffView.spec (Private := P) (Message := M) (Nonce := Nonce))
      crypto codec pcall0 st tr id n
    (viewNode n' w).cvote = true →
    (viewNode n w).cvote = true ∨
    ∃ x e jctx created src msg presigs m,
      n w = some x ∧ st.extra w = some e ∧
      tr.base = .local_ id jctx (.message created src msg presigs) ∧
      codec.dec msg = some (w, m) ∧
      ¬ AbstractHotStuffView.CommitReceiveTransitionOk
          (JoinProgram.codecAt codec w) (pcallAt pcall0 codec w)
          (AbstractHotStuffView.proxy (joinViewState st e w) x) id
          (EnumeratedNetwork.transitionEvent crypto tr.base)
          (jctx.kctx w).unseal_ ∧
      ¬ AbstractHotStuffView.NewViewReceiveTransitionOk
          (JoinProgram.codecAt codec w) (pcallAt pcall0 codec w)
          (AbstractHotStuffView.proxy (joinViewState st e w) x) id
          (EnumeratedNetwork.transitionEvent crypto tr.base)
          (jctx.kctx w).unseal_ (jctx.kctx w).checkEntry
          (jctx.kctx w).checkEarlierCertificate ∧
      AbstractHotStuffView.NotStopped x (jctx.kctx w) := by
  intro n' h
  simp only [viewNode] at h ⊢
  cases hx' : n' w with
  | none => rw [hx'] at h; simp [AbstractHotStuffView.initNode] at h
  | some x' =>
    rw [hx'] at h
    simp only [Option.getD_some] at h
    simp only [n', ProofBuilder.treeOverNatVertexNode] at hx'
    split at hx'
    · rename_i hm
      obtain ⟨hme, hmn⟩ := hm
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hme
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hmn
      have hge : Dafny.IMap.get st.extra w hme = e := by
        simp [Dafny.IMap.get, he]
      have hgx : Dafny.IMap.get n w hmn = x := by
        simp [Dafny.IMap.get, hx]
      simp only [Option.some.injEq, hge, hgx] at hx'
      subst hx'
      rw [hx]
      simp only [Option.getD_some]
      unfold ProofBuilder.treeOverNatVertexNodeKey at h
      simp only at h
      split at h
      · exact Or.inl h
      · simp only [AbstractHotStuffView.spec, ProofBuilder.Vertex.build,
          AbstractHotStuffView.nextNode] at h
        split at h
        · rename_i dest0 ctx0' l0 hb0
          split_ifs at h with hg
          · obtain ⟨rfl, -⟩ := hg
            rcases ViewStep.nextNodeLocal_cvote_new _ crypto _ _ _ h with
              hold | ⟨d, c, created, src, msg, presigs, hb, hnc, hnv, hns⟩
            · exact Or.inl hold
            · right
              rw [hb] at hnc hnv
              obtain ⟨jctx0, m, hw, hdec, hc⟩ :=
                baseTransitionAt_message codec _ w d c created src msg presigs
                  hb
              cases htb : tr.base with
              | global g =>
                rw [htb] at hw; simp [ProofBuilder.wrapTransition] at hw
              | local_ d' jctx l' =>
                have hdid : d = id := by
                  rw [hb] at hb0
                  simp only [EnumeratedNetwork.Transition.local_.injEq] at hb0
                  exact hb0.1
                subst hdid
                have hw' := wrapTransition_eq_local crypto codec _ st _ d _ _ n
                  hid hw
                rw [htb] at hw'
                simp only [EnumeratedNetwork.Transition.local_.injEq] at hw'
                obtain ⟨hdd, hj1, hl1⟩ := hw'
                subst hdd hj1 hl1 hc
                exact ⟨x, e, _, created, src, msg, presigs, m, rfl, he,
                  rfl, hdec, hnc, hnv, hns⟩
          · exact Or.inl h
        · exact Or.inl h
    · cases hx'

end ChainRestriction

namespace ChainRestriction

def ViewLeftOk {Nonce : Type}
    (base : EnumeratedNetwork.Transition
      (JoinProgram.MapContext View HotStuffViewAPI.Context) Nonce)
    (r : ChainAPI.Reads) : Prop :=
  ∀ dest jctx l, base = .local_ dest jctx l →
    ∀ w, ((jctx.kctx w).left () = true ↔ r.curView () > w)

theorem context_viewLeftOk {M : Type} (codec : Codec.Bytes (View × M))
    (evt : Runtime.Event) (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query)
    (ctx : ChainAPI.Context) (w : View) :
    ((ChainImplementation.context codec evt qy ctx).kctx w).left () = true ↔
      ctx.curView () > w := by
  unfold ChainImplementation.context
  cases evt with
  | message emsg sigs =>
    simp only
    split <;> simp [ChainImplementation.viewReads]
  | _ => simp [ChainImplementation.viewReads]

def CertEntersCorr {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (base : EnumeratedNetwork.Transition
      (JoinProgram.MapContext View HotStuffViewAPI.Context) Nonce)
    (id : NodeID) (n : Node) (entersNext : View → Prop) : Prop :=
  ∀ w x e jctx created src msg presigs,
    n w = some x → st.extra w = some e →
    base = .local_ id jctx (.message created src msg presigs) →
    entersNext w →
    AbstractHotStuffView.CommitReceiveTransitionOk
        (JoinProgram.codecAt codec w) (pcallAt pcall0 codec w)
        (AbstractHotStuffView.proxy (joinViewState st e w) x) id
        (EnumeratedNetwork.transitionEvent crypto base) (jctx.kctx w).unseal_ ∨
    AbstractHotStuffView.NewViewReceiveTransitionOk
        (JoinProgram.codecAt codec w) (pcallAt pcall0 codec w)
        (AbstractHotStuffView.proxy (joinViewState st e w) x) id
        (EnumeratedNetwork.transitionEvent crypto base)
        (jctx.kctx w).unseal_ (jctx.kctx w).checkEntry
        (jctx.kctx w).checkEarlierCertificate

def ChainEntersNext {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) (r : ChainAPI.Reads)
    (n : Node) (id : NodeID) (evt : Runtime.Event) (v : View) : Prop :=
  AbstractChain.CommitStep (interpretPrivateCall pcall0 codec)
      (interpretExtra st) r ((interpretNode n).views v) id evt v ∨
    AbstractChain.ViewChangeStep (interpretPrivateCall pcall0 codec)
      (interpretPrivate st) r id evt v

theorem hcnew_of_join {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)
    (id : NodeID) (n : Node) (hid : HonestNode st.nodes id n)
    (r : ChainAPI.Reads) (entersNext : View → Prop)
    (hleft : ViewLeftOk tr.base r)
    (hcorr : CertEntersCorr pcall0 crypto codec st tr.base id n entersNext) :
    let n' := ProofBuilder.treeOverNatVertexNode
      (AbstractHotStuffView.spec (Private := P) (Message := M) (Nonce := Nonce))
      crypto codec pcall0 st tr id n
    ∀ v, (viewNode n' v).cvote = true →
      (viewNode n v).cvote = true ∨
      (AbstractChain.msgViewOf (interpretPrivateCall pcall0 codec)
          (EnumeratedNetwork.transitionEvent crypto tr.base) = some v ∧
        ¬ entersNext v ∧ ¬ r.curView () > v) := by
  intro n' v hv
  rcases joinNode_cvote_new pcall0 crypto codec st tr id n v hid hv with
    hold | ⟨x, e, jctx, created, src, msg, presigs, m, hx, he, hb, hdec, hnc,
      hnv, hns⟩
  · exact Or.inl hold
  · right
    refine ⟨?_, fun hen => ?_, fun hgt => ?_⟩
    · rw [hb]
      simp [EnumeratedNetwork.transitionEvent, AbstractChain.msgViewOf,
        interpretPrivateCall, hdec]
    · rcases hcorr v x e jctx created src msg presigs hx he hb hen with h | h
      · exact hnc h
      · exact hnv h
    · exact hns.2 ((hleft id jctx _ hb v).mpr hgt)

end ChainRestriction
