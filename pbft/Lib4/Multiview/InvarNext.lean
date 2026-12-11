import Lib4.Multiview.Invar

open Runtime (NodeID Time Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace MultiviewRestriction

theorem mv_perf_nextNodeLocal_vproof {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (tr : AbstractView.Transition Private Nonce) :
    (AbstractView.nextNodeLocal pcall crypto codec st tr).vproof =
      AbstractView.nextNodeViewProof pcall crypto codec st tr := by
  rcases tr with ⟨base, abs⟩
  rcases base with g | ⟨d, c, l⟩
  · simp only [AbstractView.nextNodeLocal, AbstractView.nextNodeViewProof,
      AbstractView.TimeoutOk, false_and, ↓reduceIte, ite_self]
  · rcases l with _ | t | ⟨cr, src, msg, ps⟩
    · unfold AbstractView.nextNodeLocal
      generalize AbstractView.nextNodeViewProof pcall crypto codec st _ = vp
      simp [AbstractView.TimeoutOk, EnumeratedNetwork.transitionEvent,
        AbstractView.CommitReceiveTransitionOk]
    · have hT : AbstractView.nextNodeViewProof pcall crypto codec st
          ⟨.local_ d c (.timeout t), abs⟩ = st.node.vproof := by
        simp [AbstractView.nextNodeViewProof]
      unfold AbstractView.nextNodeLocal
      rw [hT]
      simp only [AbstractView.TimeoutOk, EnumeratedNetwork.transitionEvent,
        AbstractView.CommitReceiveTransitionOk, false_and, ↓reduceIte,
        apply_ite AbstractView.Node.vproof, ite_self]
    · unfold AbstractView.nextNodeLocal
      generalize AbstractView.nextNodeViewProof pcall crypto codec st _ = vp
      simp [AbstractView.TimeoutOk, EnumeratedNetwork.transitionEvent,
        AbstractView.CommitReceiveTransitionOk,
        apply_ite AbstractView.Node.vproof]

theorem mv_perf_nextNodeViewProof_timeout {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (tr : AbstractView.Transition Private Nonce)
    (d : Nat) (c : ViewAPI.Context) (t : Time)
    (hb : tr.base = .local_ d c (.timeout t)) :
    AbstractView.nextNodeViewProof pcall crypto codec st tr =
      st.node.vproof := by
  unfold AbstractView.nextNodeViewProof
  simp only [hb]
  split_ifs <;> rfl

theorem mvf1_nextNodeLocal_vcsent {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (tr : AbstractView.Transition Private Nonce) (h : st.node.vcsent = true) :
    (AbstractView.nextNodeLocal pcall crypto codec st tr).vcsent = true ∧
    (AbstractView.nextNodeLocal pcall crypto codec st tr).pcert =
      st.node.pcert := by
  rcases tr with ⟨base, abs⟩
  rcases base with g | ⟨dest, ctx, l⟩
  · unfold AbstractView.nextNodeLocal
    simp only [AbstractView.TimeoutOk]
    simp [h]
  · unfold AbstractView.nextNodeLocal
    generalize AbstractView.nextNodeViewProof pcall crypto codec st _ = vp
    cases l with
    | timeout t =>
      simp
        only [EnumeratedNetwork.transitionEvent, AbstractView.CommitReceiveTransitionOk,
        AbstractView.NodeFirstSendOk, h, not_true_eq_false, false_and,
          and_false, ite_false,
        apply_ite AbstractView.Node.vcsent, apply_ite AbstractView.Node.pcert,
          ite_self,
        Bool.true_or, and_self]
    | interrupt =>
      simp
        only [EnumeratedNetwork.transitionEvent, AbstractView.CommitReceiveTransitionOk,
        AbstractView.TimeoutOk, false_and, ite_false]
      simp [h]
    | message cr src m ps =>
      simp only [EnumeratedNetwork.transitionEvent, AbstractView.NodeEarlySendOk,
                 AbstractView.TimeoutOk, h, not_true_eq_false, false_and,
          and_false, ↓reduceIte,
        apply_ite AbstractView.Node.vcsent, apply_ite AbstractView.Node.pcert,
          ite_self,
        Bool.true_or, and_self]

theorem mvf1_nextNodeView_vcsent {P M Nonce : Type} (args : NextArgs' P M Nonce)
    (h : args.node.vcsent = true) : (nextNodeView' args).vcsent = true ∧
      (nextNodeView' args).pcert = args.node.pcert := by
  unfold nextNodeView'
  dsimp only
  split
  · exact mvf1_nextNodeLocal_vcsent _ _ _ _ _ h
  · simp [AbstractView.proxy_old, h]

def Mvf1NodeOk {P : Type} (pcertx : P → ValueCertificate → Option ViewValue)
    (epcertx : ValueCertificate → Option ViewValue)
    (priv : P) (view : View) (time : Time) (node : AbstractView.Node) : Prop :=
  (node.vproof.isSome = true ∧ node.vproof.get!.2.2.isSome = true →
    node.vproof.get!.2.2.get!.view < view ∧
    epcertx node.vproof.get!.2.2.get! = some node.vproof.get!.2.1) ∧
  (node.vcsent = true → node.vproof.isSome = true) ∧
  (node.time ≤ time) ∧
  (node.pcert.isSome = true → node.pcert.get!.1.view ≤ view ∧
    node.vproof.isSome = true ∧
    (node.pcert.get!.1.view > 0 →
      AbstractView.privateCertificateValueHelper pcertx epcertx priv view
        node.pcert.get!.1 = some node.pcert.get!.2)) ∧
  (node.pcommit = true → node.pcert.isSome = true ∧
      node.pcert.get!.1.view = view)

private theorem mvf1_set_view_ok {P : Type}
    {pcertx : P → ValueCertificate → Option ViewValue}
    {E : ValueCertificate → Option ViewValue}
    {priv : P} {view : View} {time : Time} {n : AbstractView.Node}
    {vp : Option (ViewProof × ViewValue × Option ValueCertificate)}
    {pc : Option (ValueCertificate × ViewValue)} {s : Time}
    {cc : Option ViewValue}
    (hvp1 : vp.isSome = true ∧ vp.get!.2.2.isSome = true →
      vp.get!.2.2.get!.view < view ∧ E vp.get!.2.2.get! = some vp.get!.2.1)
    (hvs : vp.isSome = true) (k3 : n.time ≤ time) (hpc : pc.isSome = true)
    (hx : pcertx priv (AbstractView.setCertificateView pc view).get!.1 =
      some (AbstractView.setCertificateView pc view).get!.2) :
    Mvf1NodeOk pcertx E priv view time
      { n with start := s, vproof := vp, pcert :=
                AbstractView.setCertificateView pc view,
               pcommit := true, ccert := cc } := by
  obtain ⟨p, rfl⟩ := Option.isSome_iff_exists.mp hpc
  simp only [AbstractView.setCertificateView, Option.isSome_some, ite_true,
             Option.get!_some] at hx ⊢
  simp only [Mvf1NodeOk, Option.isSome_some, Option.get!_some, le_refl,
      true_and, and_true]
  exact ⟨hvp1, fun _ => hvs, k3, fun _ => ⟨hvs, fun _ => by
    simp only [AbstractView.privateCertificateValueHelper, ite_true]; exact hx⟩,
        fun _ => trivial⟩

theorem mvf1_node_local_ok {P Message Nonce : Type}
    (pcall : AbstractView.PrivateCall P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy P)
    (tr : AbstractView.Transition P Nonce) (E : ValueCertificate →
        Option ViewValue)
    (d : Nat) (c : ViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l) (hok : Mvf1NodeOk pcall.pcertx E
      (if AbstractView.NextCheckCertificateValid pcall st.extra.priv tr.abs.priv then tr.abs.priv
        else st.extra.priv) st.extra.params.view st.time st.node)
    (hfresh : st.node.vproof = none →
      let vp := AbstractView.nextNodeViewProof pcall crypto codec st tr
      vp.isSome = true ∧ vp.get!.2.2.isSome = true →
      vp.get!.2.2.get!.view < st.extra.params.view ∧
        E vp.get!.2.2.get! = some vp.get!.2.1) :
    Mvf1NodeOk pcall.pcertx E
      (if AbstractView.NextCheckCertificateValid pcall st.extra.priv tr.abs.priv then tr.abs.priv
        else st.extra.priv) st.extra.params.view st.time
      (AbstractView.nextNodeLocal pcall crypto codec st tr) := by
  have hvp : st.node.vproof.isSome = true →
      AbstractView.nextNodeViewProof pcall crypto codec st tr =
        st.node.vproof := by
    intro h; simp [AbstractView.nextNodeViewProof, h]
  generalize hpv :
    (if AbstractView.NextCheckCertificateValid pcall st.extra.priv tr.abs.priv
    then tr.abs.priv else st.extra.priv) = priv' at hok ⊢
  rcases tr with ⟨base, abs⟩
  simp only at hb; subst hb
  unfold AbstractView.nextNodeLocal
  simp only [hpv]
  clear hpv
  obtain ⟨k1, k2, k3, k4, k5⟩ := hok
  have k1' : st.node.vproof.isSome = true ∧
      st.node.vproof.get!.2.2.isSome = true →
      st.node.vproof.get!.2.2.get!.view ≤ st.extra.params.view :=
        fun h => Nat.le_of_lt (k1 h).1
  cases l with
  | timeout t =>
    have hvT : AbstractView.nextNodeViewProof pcall crypto codec st
        (⟨.local_ d c (.timeout t), abs⟩ : AbstractView.Transition P Nonce) =
          st.node.vproof := by
      simp [AbstractView.nextNodeViewProof]
    rw [hvT]
    clear hvT hvp hfresh
    simp only [EnumeratedNetwork.transitionEvent, AbstractView.CommitReceiveTransitionOk,
      false_and, ↓reduceIte]
    have hT : AbstractView.TimeoutOk st.node st.time
        (⟨.local_ d c (.timeout t), abs⟩ : AbstractView.Transition P Nonce) →
          t ≤ st.time := fun h => h.2
    have hF : AbstractView.NodeFirstSendOk st
        (⟨.local_ d c (.timeout t), abs⟩ : AbstractView.Transition P Nonce) →
        st.node.vproof.isSome = true := by
      intro h; simp only [AbstractView.NodeFirstSendOk] at h; exact h.2.2.2
    have hno : ∀ o : Option (ViewProof × ViewValue × Option ValueCertificate),
          (o.isNone = true ∧ o.isSome = true) ↔ False := by
      intro o; cases o <;> simp
    have key : ∀ {q : Prop} [Decidable q] {x y : AbstractView.Node},
        (q → Mvf1NodeOk pcall.pcertx E priv' st.extra.params.view st.time x) →
        (¬ q → Mvf1NodeOk pcall.pcertx E priv' st.extra.params.view st.time y) →
        Mvf1NodeOk pcall.pcertx E priv' st.extra.params.view st.time
          (if q then x else y) := by
      intro q _ x y hx hy; split_ifs with h; exacts [hx h, hy h]
    by_cases hTO : AbstractView.TimeoutOk st.node st.time
        (⟨.local_ d c (.timeout t), abs⟩ : AbstractView.Transition P Nonce)
    · simp only [hTO, ite_true]
      have ht : (if t > st.node.time then t else st.node.time) ≤ st.time := by
        split_ifs; exacts [hT hTO, k3]
      by_cases hFF : st.node.pcert.isNone = true ∧
          AbstractView.NodeFirstSendOk st
          (⟨.local_ d c (.timeout t), abs⟩ : AbstractView.Transition P Nonce)
      · have hv := hF hFF.2
        have hpn := Option.isNone_iff_eq_none.mp hFF.1
        simp only [hFF, and_self, ↓reduceIte]
        simp only [hv, ite_true]
        simp only [Mvf1NodeOk]
        refine ⟨k1, fun _ => hv, ht, fun h => ?_, fun h => by
          simpa [hpn] using (k5 h).1⟩
        split_ifs at h ⊢ with hc
        · have := k1 ⟨hv, hc⟩
          simp only [Option.get!_some]
          refine ⟨Nat.le_of_lt this.1, hv, fun _ => ?_⟩
          simp only [AbstractView.privateCertificateValueHelper,
              Nat.ne_of_lt this.1, ↓reduceIte]
          exact this.2
        · simp at h
      · simp only [hFF, ↓reduceIte]
        refine key (fun hv =>
          ⟨k1, fun h => ?_, ht, fun h => ⟨(k4 h).1, hv, (k4 h).2.2⟩, k5⟩)
          (fun _ => ⟨k1, k2, ht, k4, k5⟩)
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h
        exact h.elim k2 hF
    · simp only [hTO, ↓reduceIte, hno]
      exact ⟨k1, k2, k3, k4, k5⟩
  | interrupt =>
    generalize AbstractView.nextNodeViewProof pcall crypto codec st _ =
        vp at hvp hfresh ⊢
    simp only [EnumeratedNetwork.transitionEvent, AbstractView.CommitReceiveTransitionOk,
      false_and, ↓reduceIte, AbstractView.TimeoutOk]
    have hvp1 : vp.isSome = true ∧ vp.get!.2.2.isSome = true →
        vp.get!.2.2.get!.view < st.extra.params.view ∧
          E vp.get!.2.2.get! = some vp.get!.2.1 := by
      rcases hv : st.node.vproof with _ | v
      · exact hfresh hv
      · rw [hvp (by simp [hv]), hv]; rw [hv] at k1; exact k1
    have hvp2 : st.node.vproof.isSome = true → vp.isSome = true := by
      intro h; rw [hvp h]; exact h
    simp only [Mvf1NodeOk]
    refine ⟨hvp1, fun h => hvp2 (k2 h), k3, fun h =>
        ⟨(k4 h).1, hvp2 (k4 h).2.1, (k4 h).2.2⟩, k5⟩
  | message cr src m ps =>
    generalize AbstractView.nextNodeViewProof pcall crypto codec st _ =
        vp at hvp hfresh ⊢
    have hvp1 : vp.isSome = true ∧ vp.get!.2.2.isSome = true →
        vp.get!.2.2.get!.view < st.extra.params.view ∧
          E vp.get!.2.2.get! = some vp.get!.2.1 := by
      rcases hv : st.node.vproof with _ | v
      · exact hfresh hv
      · rw [hvp (by simp [hv]), hv]; rw [hv] at k1; exact k1
    have hvp1' : vp.isSome = true ∧ vp.get!.2.2.isSome = true →
        vp.get!.2.2.get!.view ≤ st.extra.params.view :=
          fun h => Nat.le_of_lt (hvp1 h).1
    have hvp2 : st.node.vproof.isSome = true → vp.isSome = true := by
      intro h; rw [hvp h]; exact h
    clear hvp hfresh k1 k1'
    have hT : ¬ AbstractView.TimeoutOk st.node st.time
        (⟨.local_ d c (.message cr src m ps), abs⟩ :
            AbstractView.Transition P Nonce) := by
      simp [AbstractView.TimeoutOk]
    simp only [EnumeratedNetwork.transitionEvent, hT,
      ↓reduceIte, true_and]
    have easy :
        ∀ s c', Mvf1NodeOk pcall.pcertx E priv' st.extra.params.view st.time
        { st.node with start := s, vproof := vp, ccert := c' } :=
      fun _ _ => ⟨hvp1, fun h => hvp2 (k2 h), k3,
        fun h => ⟨(k4 h).1, hvp2 (k4 h).2.1, (k4 h).2.2⟩, k5⟩
    have key : ∀ {q : Prop} [Decidable q] {x y : AbstractView.Node},
        (q → Mvf1NodeOk pcall.pcertx E priv' st.extra.params.view st.time x) →
        (¬ q → Mvf1NodeOk pcall.pcertx E priv' st.extra.params.view st.time y) →
        Mvf1NodeOk pcall.pcertx E priv' st.extra.params.view st.time
          (if q then x else y) := by
      intro q _ x y hx hy; split_ifs with h; exacts [hx h, hy h]
    refine key (fun _ => easy _ _)
        (fun _ => key (fun hvs => ?_) (fun _ => easy _ _))
    refine key (fun hP => key (fun hc => ?_) (fun _ => easy _ _)) (fun hP => ?_)
    all_goals clear key easy hT
    · exact mvf1_set_view_ok hvp1 hvs k3
          (by split_ifs; exacts [rfl, hP.1]) hc.2.2.2.1
    · simp only [Mvf1NodeOk]
      refine ⟨hvp1, fun _ => hvs, k3, fun h => ?_, fun h => ?_⟩
      · split_ifs at h ⊢ with hE hv
        · have := hvp1 ⟨hvs, hv⟩
          simp only [Option.get!_some]
          refine ⟨Nat.le_of_lt this.1, hvs, fun _ => ?_⟩
          simp only [AbstractView.privateCertificateValueHelper,
              Nat.ne_of_lt this.1, ↓reduceIte]
          exact this.2
        · simp at h
        · exact ⟨(k4 h).1, hvs, (k4 h).2.2⟩
      · have h5 := k5 h
        have hE :
            ¬ (st.node.pcert.isNone = true ∧ AbstractView.NodeEarlySendOk st
            (⟨.local_ d c (.message cr src m ps), abs⟩ : AbstractView.Transition
                P Nonce)) := by
          intro hE; rw [Option.isNone_iff_eq_none]
              at hE; rw [hE.1] at h5; simp at h5
        simp only [hE, ↓reduceIte]
        exact h5

theorem mvf1_nodeInvar_iff {P M : Type} (epcertx : ValueCertificate →
        Option ViewValue) (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : AbstractView.State P) (view : View)
    (id : NodeID) : NodeInvarAt1 epcertx pcall0 codec st view id ↔
      (id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
        Mvf1NodeOk (pcall0 (JoinProgram.codecAt codec view)).pcertx epcertx
          st.extra.priv view st.time st.nodes[id]!.get!) := Iff.rfl

theorem mvf1NodeOk_transfer {P : Type} (pcertx : P → ValueCertificate →
        Option ViewValue) (epcertx epcertx' : ValueCertificate →
        Option ViewValue) (priv priv' : P) (view : View) (time : Time)
    (node : AbstractView.Node)
    (h : Mvf1NodeOk pcertx epcertx priv view time node)
    (he : ∀ c v, epcertx c = some v → epcertx' c = some v)
    (hp : AbstractView.CheckPrepareCertificateMonotonic pcertx priv priv') :
    Mvf1NodeOk pcertx epcertx' priv' view time node := by
  obtain ⟨k1, k2, k3, k4, k5⟩ := h
  refine ⟨fun h => ⟨(k1 h).1, he _ _ (k1 h).2⟩, k2, k3, fun h =>
      ⟨(k4 h).1, (k4 h).2.1, ?_⟩, k5⟩
  intro hv
  have := (k4 h).2.2 hv
  simp only [AbstractView.privateCertificateValueHelper] at this ⊢
  split_ifs at this ⊢
  · rw [← hp _ (by rw [this]; rfl)]; exact this
  · exact he _ _ this

theorem mvf1_epcertx_mono (epcertx epcertx' : ValueCertificate →
        Option ViewValue) (h6 : epcertx = epcertx' ∨
      AbstractView.CheckEarlierPrepareCertificateMonotonic epcertx epcertx') :
    ∀ c v, epcertx c = some v → epcertx' c = some v := by
  intro c v h
  rcases h6 with rfl | h6
  · exact h
  · rw [h6 c (by rw [h]; rfl)]; exact h

theorem mvf1_viewProof_fresh {P Message Nonce : Type}
    (pcall : AbstractView.PrivateCall P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy P)
    (tr : AbstractView.Transition P Nonce) (E : ValueCertificate →
        Option ViewValue) (V : View)
    (d : Nat) (c : ViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l)
    (hu : ∀ vp, (c.pp.unseal_ vp ()).get!.2.isSome = true →
      (c.pp.unseal_ vp ()).get!.2.get!.view < V ∧
      E (c.pp.unseal_ vp ()).get!.2.get! = some (c.pp.unseal_ vp ()).get!.1)
    (hi : ∀ val pay ocert, c.pp.interrupt () = .send val pay ocert →
      ocert.isSome = true → ocert.get!.view < V ∧ E ocert.get! = some val)
    (hn : st.node.vproof = none) :
    let vp := AbstractView.nextNodeViewProof pcall crypto codec st tr
    vp.isSome = true ∧ vp.get!.2.2.isSome = true →
      vp.get!.2.2.get!.view < V ∧ E vp.get!.2.2.get! = some vp.get!.2.1 := by
  intro vp hv
  let R : Option (ViewProof × ViewValue ×
      Option ValueCertificate) → Prop := fun v =>
    v = none ∨ (∃ val pay ocert, c.pp.interrupt () = .send val pay ocert ∧
      v = some (pay, val, ocert)) ∨
        (∃ x, v = some (x, (c.pp.unseal_ x ()).get!.1,
        (c.pp.unseal_ x ()).get!.2))
  have ite' : ∀ {q : Prop} [Decidable q] {x y}, R x → R y →
      R (if q then x else y) := by
    intro q _ x y hx hy; split_ifs; exacts [hx, hy]
  have key : R vp := by
    simp only [vp, AbstractView.nextNodeViewProof, hn, hb, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte]
    refine ite' (.inl rfl)
      (ite' ?_ (ite' ?_ (ite' (ite' (.inr (.inr ⟨_, rfl⟩)) (.inl rfl))
      (.inl rfl))))
    · split
      · rename_i val pay ocert he; exact .inr (.inl ⟨val, pay, ocert, he, rfl⟩)
      · exact .inl rfl
    · split
      · exact .inr (.inr ⟨_, rfl⟩)
      · exact .inl rfl
  rcases key with e | ⟨val, pay, ocert, he, e⟩ | ⟨x, e⟩
  · rw [e] at hv; simp at hv
  · rw [e] at hv ⊢; simp only [Option.get!_some]
               at hv ⊢; exact hi val pay ocert he hv.2
  · rw [e] at hv ⊢; simp only [Option.get!_some] at hv ⊢; exact hu x hv.2

theorem mvf1_context_kctx {Message : Type}
    (codec : Codec.Bytes (View × Message))
    (evt : Event) (qy : Query) (ctx : MultiviewAPI.Context) (view : View) :
    (MultiviewImplementation.context codec evt qy ctx).kctx view =
      { pp := MultiviewImplementation.preprepareContext qy view ctx,
        checkEarlierPrepareCertificate :=
          MultiviewImplementation.checkEarlierPrepareCertificateImpl
            qy view } := by
  unfold MultiviewImplementation.context
  cases evt with
  | message m s => simp only; split <;> rfl
  | _ => rfl

theorem mvf1_baseV_local {M Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (qy : Query) (view : View)
    (d : Nat) (c : ViewAPI.Context) (l' : EnumeratedNetwork.LocalTransition Nonce)
    (h : baseV' crypto codec (.local_ dest ctx l) qy view = .local_ d c l') :
    d = dest ∧ c = (⟨MultiviewImplementation.preprepareContext qy view ctx,
        MultiviewImplementation.checkEarlierPrepareCertificateImpl qy view⟩ :
          ViewAPI.Context) := by
  simp only [baseV'] at h
  rw [← mvf1_context_kctx codec
      (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) qy ctx view]
  generalize MultiviewImplementation.context codec _ qy ctx = mc at h
  cases l with
  | timeout t =>
    simp only [JoinNetwork.baseTransitionAt, EnumeratedNetwork.Transition.local_.injEq]
        at h
    exact ⟨h.1.symm, h.2.1.symm⟩
  | interrupt =>
    simp only [JoinNetwork.baseTransitionAt] at h
    split_ifs at h <;> simp only [EnumeratedNetwork.Transition.local_.injEq] at h <;>
      exact ⟨h.1.symm, h.2.1.symm⟩
  | message cr src m ps =>
    simp only [JoinNetwork.baseTransitionAt] at h
    split at h
    · split_ifs at h <;> simp only [EnumeratedNetwork.Transition.local_.injEq] at h <;>
        exact ⟨h.1.symm, h.2.1.symm⟩
    · split_ifs at h <;> simp only [EnumeratedNetwork.Transition.local_.injEq] at h <;>
        exact ⟨h.1.symm, h.2.1.symm⟩

theorem mvf1_unseal_ok (epcertx : ValueCertificate → Option ViewValue)
    (qy : Query) (ctx : MultiviewAPI.Context) (view : View)
    (h8 : view > 0 → EarlierUnsealWellFormedAt epcertx qy ctx view)
    (vp : ViewProof)
    (h : (MultiviewImplementation.unsealImpl qy view ctx.unseal_ vp
        ()).get!.2.isSome = true) :
    (MultiviewImplementation.unsealImpl qy view ctx.unseal_ vp
        ()).get!.2.get!.view < view ∧
    epcertx (MultiviewImplementation.unsealImpl qy view ctx.unseal_ vp
      ()).get!.2.get! =
      some (MultiviewImplementation.unsealImpl qy view ctx.unseal_ vp
          ()).get!.1 := by
  rcases Nat.eq_zero_or_pos view with hv | hv
  · exfalso
    subst hv
    revert h
    simp only [MultiviewImplementation.unsealImpl, ↓reduceIte,
               MultiviewImplementation.unsealImplZero]
    split_ifs <;> simp; rfl
  · have hs :
        (MultiviewImplementation.unsealImpl qy view ctx.unseal_ vp ()).isSome =
        true := by
      revert h
      cases MultiviewImplementation.unsealImpl qy view ctx.unseal_ vp () <;>
          simp
      rfl
    have := h8 hv vp ⟨hs, h⟩
    exact ⟨this.2, this.1⟩

theorem mvf1_interrupt_ok (epcertx : ValueCertificate → Option ViewValue)
    (qy : Query) (ctx : MultiviewAPI.Context) (view : View)
    (h9 : view > 0 → EarlierInterruptWellFormedAt epcertx qy ctx view)
    (val : ViewValue) (pay : ViewProof) (ocert : Option ValueCertificate)
    (he : MultiviewImplementation.interruptImpl qy view ctx () =
        .send val pay ocert) (h : ocert.isSome = true) :
    ocert.get!.view < view ∧ epcertx ocert.get! = some val := by
  rcases Nat.eq_zero_or_pos view with hv | hv
  · exfalso
    subst hv
    revert he
    simp only [MultiviewImplementation.interruptImpl, ↓reduceIte]
    split <;> (try split_ifs) <;> intro he <;>
      simp only [PreprepareAPI.InterruptR.send.injEq, reduceCtorEq] at he
    obtain ⟨-, -, rfl⟩ := he
    simp at h
  · have := h9 hv
    simp only [EarlierInterruptWellFormedAt, he] at this
    have := this h
    exact ⟨this.2, this.1⟩

theorem mvf1_extra_priv {P M Nonce : Type} (args : NextArgs' P M Nonce)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.ca.tr.base = .local_ dest ctx l)
    (h3 : dest < args.stk.nodes.length)
    (h4 : args.stk.nodes[dest]!.isSome = true) :
    let pcall := args.ca.pcall0 (JoinProgram.codecAt args.ca.codec args.view)
    let ab := args.ca.tr.abs args.view
    (∀ d c l', baseV' args.ca.crypto args.ca.codec args.ca.tr.base
        args.ca.qy args.view = .local_ d c l' → (nextExtraView' args).priv =
        if AbstractView.NextCheckCertificateValid pcall
        args.stk.extra.priv ab.priv then ab.priv else args.stk.extra.priv) ∧
    (∀ g, baseV' args.ca.crypto args.ca.codec args.ca.tr.base
        args.ca.qy args.view =
        .global g → (nextExtraView' args).priv = args.stk.extra.priv) := by
  intro pcall ab
  constructor
  · intro d c l' hb
    unfold nextExtraView'
    simp only [hloc, h3, h4, and_self, ↓reduceIte, AbstractView.nextExtra]
    rw [hloc] at hb
    simp only [hb]
    rfl
  · intro g hb
    unfold nextExtraView'
    simp only [hloc, h3, h4, and_self, ↓reduceIte, AbstractView.nextExtra]
    rw [hloc] at hb
    simp only [hb]
    rfl

private theorem mvf1_set_view_some (pc : Option (ValueCertificate × ViewValue))
    (v : View) (h : pc.isSome = true) :
    (AbstractView.setCertificateView pc v).isSome = true := by
  simp [AbstractView.setCertificateView, h]

theorem mvf1_node_local_facts {P Message Nonce : Type}
    (pcall : AbstractView.PrivateCall P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy P)
    (tr : AbstractView.Transition P Nonce)
    (d : Nat) (c : ViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l)
    (hpc0 : st.node.pcommit = true → st.node.pcert.isSome = true) :
    let n' := AbstractView.nextNodeLocal pcall crypto codec st tr
    ((∀ t, l ≠ .timeout t) →
      n'.vproof = AbstractView.nextNodeViewProof pcall crypto codec st tr) ∧
    (st.node.vproof.isSome = true → n'.vproof = st.node.vproof) ∧
    ((n'.pcert.isSome && n'.pcommit) = true →
      (st.node.pcert.isSome && st.node.pcommit) = true ∨
        st.extra.send.isSome = true) ∧
    ((st.node.pcert.isSome && st.node.pcommit) = true →
        (n'.pcert.isSome && n'.pcommit) = true) := by
  intro n'
  refine ⟨fun _ => mv_perf_nextNodeLocal_vproof pcall crypto codec st tr,
      fun h => ?_, ?_⟩
  · rw [mv_perf_nextNodeLocal_vproof]; simp [AbstractView.nextNodeViewProof, h]
  rcases tr with ⟨base, abs⟩
  simp only at hb; subst hb
  simp only [n']
  unfold AbstractView.nextNodeLocal
  generalize AbstractView.nextNodeViewProof pcall crypto codec st _ = vp
  let Q : AbstractView.Node → Prop := fun n =>
    ((n.pcert.isSome && n.pcommit) = true →
      (st.node.pcert.isSome && st.node.pcommit) = true ∨
        st.extra.send.isSome = true) ∧
    ((st.node.pcert.isSome && st.node.pcommit) = true →
        (n.pcert.isSome && n.pcommit) = true)
  show Q _
  have key : ∀ {q : Prop} [Decidable q] {x y : AbstractView.Node},
      (q → Q x) → (¬ q → Q y) → Q (if q then x else y) := by
    intro q _ x y hx hy; split_ifs with h; exacts [hx h, hy h]
  have keep : ∀ n : AbstractView.Node, n.pcert = st.node.pcert →
      n.pcommit = st.node.pcommit → Q n := by
    intro n h1 h2; simp only [Q, h1, h2]; exact ⟨.inl, id⟩
  cases l with
  | timeout t =>
    simp only [EnumeratedNetwork.transitionEvent, AbstractView.CommitReceiveTransitionOk,
      false_and, ↓reduceIte]
    refine key (fun _ => key (fun _ => ?_) (fun _ => keep _ rfl rfl))
        (fun _ => keep _ rfl rfl)
    by_cases hFF : st.node.pcert.isNone = true ∧ AbstractView.NodeFirstSendOk st
        (⟨.local_ d c (.timeout t), abs⟩ : AbstractView.Transition P Nonce)
    · have hpcf : st.node.pcommit = false := by
        cases h : st.node.pcommit
        · rfl
        · simpa [Option.isNone_iff_eq_none.mp hFF.1] using hpc0 h
      simp [Q, hFF, hpcf]
    · simp only [hFF, ↓reduceIte]
      exact keep _ rfl rfl
  | interrupt =>
    simp only [EnumeratedNetwork.transitionEvent, AbstractView.CommitReceiveTransitionOk,
      false_and, ↓reduceIte, AbstractView.TimeoutOk]
    exact ⟨fun h => .inl h, fun h => h⟩
  | message cr src m ps =>
    have hT : ¬ AbstractView.TimeoutOk st.node st.time
        (⟨.local_ d c (.message cr src m ps), abs⟩ :
            AbstractView.Transition P Nonce) := by
      simp [AbstractView.TimeoutOk]
    simp only [EnumeratedNetwork.transitionEvent, hT,
      ↓reduceIte, true_and]
    refine key (fun _ => keep _ rfl rfl)
        (fun _ => key (fun _ => ?_) (fun _ => keep _ rfl rfl))
    refine key (fun hP => key (fun hc => ?_)
      (fun _ => keep _ rfl rfl)) (fun _ => ?_)
    · simp only [Q, Bool.and_true]
      exact ⟨fun _ => .inr hc.2.2.1, fun _ => mvf1_set_view_some _ _
          (by split_ifs; exacts [rfl, hP.1])⟩
    · simp only [Q]
      constructor
      · intro h
        by_cases hE : st.node.pcert.isNone = true ∧
            AbstractView.NodeEarlySendOk st
            (⟨.local_ d c (.message cr src m ps), abs⟩ :
                AbstractView.Transition P Nonce)
        · rw [Option.isNone_iff_eq_none] at hE
          simp only [Bool.and_eq_true] at h
          have := hpc0 h.2
          simp [hE.1] at this
        · simp only [hE, ↓reduceIte] at h
          exact .inl h
      · intro h
        have hE :
            ¬ (st.node.pcert.isNone = true ∧ AbstractView.NodeEarlySendOk st
            (⟨.local_ d c (.message cr src m ps), abs⟩ : AbstractView.Transition
                P Nonce)) := by
          intro hE; rw [Option.isNone_iff_eq_none] at hE
          simp [hE.1] at h
        simp only [hE, ↓reduceIte]
        exact h

theorem mvf1_extra_shape {P M Nonce : Type} (args : NextArgs' P M Nonce)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.ca.tr.base = .local_ dest ctx l)
    (h3 : dest < args.stk.nodes.length)
    (h4 : args.stk.nodes[dest]!.isSome = true) :
    let pcall := args.ca.pcall0 (JoinProgram.codecAt args.ca.codec args.view)
    let stv := AbstractView.proxy pcall args.ca.crypto args.stk args.node
    let trv : AbstractView.Transition P Nonce :=
      ⟨baseV' args.ca.crypto args.ca.codec args.ca.tr.base args.ca.qy args.view,
        args.ca.tr.abs args.view⟩
    (∀ g, trv.base = .global g →
      nextExtraView' args = args.stk.extra ∧ nextNodeView' args = args.node) ∧
    (∀ d c l', trv.base = .local_ d c l' →
      nextExtraView' args = AbstractView.nextExtra pcall args.ca.crypto
        (JoinProgram.codecAt args.ca.codec args.view) stv trv
        (AbstractView.summarize args.stk.time args.stk.delay
          args.stk.extra.params
          (args.stk.nodes.set dest (some (nextNodeView' args))))) := by
  intro pcall stv trv
  constructor
  · intro g hb
    simp only [trv] at hb
    constructor
    · unfold nextExtraView'
      simp only [hloc, h3, h4, and_self, ↓reduceIte, AbstractView.nextExtra]
      rw [hloc] at hb
      simp only [hb]
      rfl
    · unfold nextNodeView'
      simp only [hb]
      rfl
  · intro d c l' hb
    simp only [trv] at hb
    unfold nextExtraView'
    split
    next dd cc ll he =>
      rw [hloc] at he
      simp only [EnumeratedNetwork.Transition.local_.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      simp only [h3, h4, and_self, ↓reduceIte]
      rfl
    · rename_i g he; rw [hloc] at he; cases he

theorem mvf1_nextSend_shape {P Nonce : Type} (st : AbstractView.StateProxy P)
    (tr : AbstractView.Transition P Nonce)
    (d : Nat) (c : ViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l) :
    let s' := AbstractView.nextSend st tr
    (st.extra.send.isSome = true → s' = st.extra.send) ∧
    (st.extra.send = none → s'.isSome = true → (∀ t, l ≠ .timeout t) ∧
      ((∃ val pay ocert, c.pp.interrupt () = .send val pay ocert ∧
       s' = some (val, some pay)) ∨
       ((c.pp.unseal_ tr.abs.msend.get! ()).isSome = true ∧
        s' = some ((c.pp.unseal_ tr.abs.msend.get! ()).get!.1, none)))) := by
  intro s'
  rcases tr with ⟨base, abs⟩
  simp only at hb; subst hb
  constructor
  · intro h; simp [s', AbstractView.nextSend, h]
  · intro hn hs
    simp only [s', AbstractView.nextSend, hn, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte] at hs ⊢
    split_ifs at hs ⊢ with hh hm
    · cases l with
      | interrupt =>
        simp only [AbstractView.HonestSendTransitionOk] at hh
        refine ⟨(fun t h => by cases h), .inl ?_⟩
        split
        · rename_i val pay ocert he; exact ⟨val, pay, ocert, he, rfl⟩
        · rename_i he; rw [he] at hh; simp at hh
      | _ => simp [AbstractView.HonestSendTransitionOk] at hh
    · cases l with
      | message cr src m ps =>
        simp only [AbstractView.MaliciousSendTransitionOk] at hm
        exact ⟨(fun t h => by cases h), .inr ⟨hm.2.2.2, rfl⟩⟩
      | _ => simp [AbstractView.MaliciousSendTransitionOk] at hm
    · simp at hs

theorem mvf1_pcerts_shape {P Nonce : Type} (pcall : AbstractView.PrivateCall P)
    (crypto : Cryptosystem Nonce) (st : AbstractView.StateProxy P)
    (tr : AbstractView.Transition P Nonce)
    (d : Nat) (c : ViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l) (p : ValueCertificate × ViewValue)
    (hp : p ∈ AbstractView.nextPrepareCertificates pcall crypto st tr) :
    p ∈ st.extra.pcerts ∨
    AbstractView.checkCertificate pcall.pcertx c.checkEarlierPrepareCertificate
      st.extra.params.view st.extra.priv p.1 = some p.2 := by
  rcases tr with ⟨base, abs⟩
  simp only at hb; subst hb
  cases l with
  | message cr src m ps =>
    simp only [AbstractView.nextPrepareCertificates, EnumeratedNetwork.transitionEvent]
        at hp
    split_ifs at hp with hc
    · rcases Finset.mem_union.mp hp with h | h
      · exact .inl h
      · right
        rw [Finset.mem_singleton] at h
        subst h
        simp only
        generalize AbstractView.checkCertificate _ _ _ _ _ = x at hc ⊢
        cases x <;> simp_all
    · exact .inl hp
  | _ => exact .inl hp

theorem mvf1_pcvh_transfer {P : Type} (pcertx : P → ValueCertificate →
        Option ViewValue) (epcertx epcertx' : ValueCertificate →
        Option ViewValue) (priv priv' : P) (view : View)
    (cert : ValueCertificate) (v : ViewValue)
    (h : AbstractView.privateCertificateValueHelper pcertx epcertx priv
        view cert = some v)
    (he : ∀ c v, epcertx c = some v → epcertx' c = some v)
    (hp : AbstractView.CheckPrepareCertificateMonotonic pcertx priv priv') :
    AbstractView.privateCertificateValueHelper pcertx epcertx' priv' view cert =
      some v := by
  simp only [AbstractView.privateCertificateValueHelper] at h ⊢
  split_ifs at h ⊢
  · rw [← hp _ (by rw [h]; rfl)]; exact h
  · exact he _ _ h

theorem mvf1_majoritySent_mono (nodes : List (Option AbstractView.Node))
    (dest : Nat) (n' : AbstractView.Node) (h3 : dest < nodes.length)
    (h4 : nodes[dest]!.isSome = true)
    (hv : nodes[dest]!.get!.vcsent = true → n'.vcsent = true)
    (h : AbstractView.MajoritySent nodes) :
    AbstractView.MajoritySent (nodes.set dest (some n')) := by
  have hh : AbstractView.seqHonest (nodes.set dest (some n')) =
      AbstractView.seqHonest nodes := by
    apply List.ext_getElem
    · simp [AbstractView.seqHonest, EnumeratedNetwork.honestNodes]
    · intro i h1 h2
      simp only [AbstractView.seqHonest, EnumeratedNetwork.honestNodes, List.getElem_map]
      by_cases hi : i = dest
      · subst hi; rw [getElem!_pos nodes i h3] at h4; simp [h4]
      · rw [List.getElem_set_ne (Ne.symm hi)]
  have hs : Partition.sub_ (AbstractView.nodesSent nodes)
      (AbstractView.nodesSent (nodes.set dest (some n'))) = true := by
    rw [Partition.sub_iff]
    refine ⟨by simp [AbstractView.nodesSent], ?_⟩
    intro i hi hi' hf
    simp only [AbstractView.nodesSent, Dafny.Seq.getElem_gen, Fin.getElem_fin,
      Bool.and_eq_true] at hf ⊢
    by_cases hd : i = dest
    · subst hd
      simp only [List.getElem_set_self, Option.isSome_some,
          Option.get!_some, true_and]
      rw [getElem!_pos nodes i h3] at hv
      exact hv hf.2
    · rw [List.getElem_set_ne (Ne.symm hd)]; exact hf
  unfold AbstractView.MajoritySent at h ⊢
  rw [hh]
  exact Quorum.majority_monotonic _ _ _ (Partition.less_eq _ _ hs) h

theorem mvf1_deadline_ok {P Nonce : Type} (st : AbstractView.StateProxy P)
    (xz' : AbstractView.Summary) (tr : AbstractView.Transition P Nonce)
    (b : Bool) (N' : List (Option AbstractView.Node))
    (hold : st.extra.vdeadline.isSome = true → AbstractView.MajoritySent N' ∧
      st.extra.vdeadline.get! ≤ st.time + st.delay + st.delay + 2 ∧
      st.time ≤ st.extra.vdeadline.get! + 1)
    (hmsent : xz'.msent = true → AbstractView.MajoritySent N')
    (hs : (AbstractView.nextViewDeadline st xz' tr b).isSome = true) :
    AbstractView.MajoritySent N' ∧
    (AbstractView.nextViewDeadline st xz' tr b).get! ≤ st.time +
      st.delay + st.delay + 2 ∧
    st.time ≤ (AbstractView.nextViewDeadline st xz' tr b).get! + 1 := by
  have hVA : AbstractView.ValidAcquireDeadline st.time st.delay tr.abs →
      tr.abs.vdeadline.get! ≤ st.time + st.delay + st.delay + 2 ∧
      st.time ≤ tr.abs.vdeadline.get! + 1 := by
    intro h; simp only [AbstractView.ValidAcquireDeadline] at h
    obtain ⟨-, k1, k2⟩ := h
    constructor <;> (simp only [Time] at *; omega)
  revert hs
  unfold AbstractView.nextViewDeadline
  unfold Time at *
  by_cases c1 : xz'.nvdelivered = true
  · rw [ite_eq_left c1]; intro hs; simp at hs
  rw [ite_eq_right c1]
  by_cases c2 : st.stable = true ∧ b = true ∧ st.xz.msent = true ∧
      st.extra.vdeadline.isSome = true
  · rw [ite_eq_left c2]
    intro _
    obtain ⟨hM, h1, h2⟩ := hold c2.2.2.2
    simp only [Option.get!_some]
    refine ⟨hM, ?_, ?_⟩ <;> split <;> omega
  rw [ite_eq_right c2]
  by_cases c3 : st.stable = true ∧ b = true ∧ ¬ st.xz.msent = true ∧
      xz'.msent = true
  · rw [ite_eq_left c3]
    intro _
    simp only [Option.get!_some]
    refine ⟨hmsent c3.2.2.2, ?_⟩
    by_cases hV : AbstractView.ValidAcquireDeadline st.time st.delay tr.abs
    · have := hVA hV
      rw [ite_eq_left hV]; omega
    · rw [ite_eq_right hV]; omega
  rw [ite_eq_right c3]
  by_cases hm : xz'.msent = true
  swap
  · rw [ite_eq_left hm]; intro hs; simp at hs
  rw [ite_eq_right (not_not_intro hm)]
  by_cases c5 : tr.abs.vdeadline.isSome = true
  swap
  · rw [ite_eq_right c5]; intro hs; exact absurd hs c5
  rw [ite_eq_left c5]
  intro _
  refine ⟨hmsent hm, ?_⟩
  dsimp only
  by_cases hV : AbstractView.ValidAcquireDeadline st.time st.delay tr.abs
  · have := hVA hV
    rw [ite_eq_left hV]
    split
    · rename_i hc; obtain ⟨-, h1, h2⟩ := hold hc.1; omega
    · simp only [Option.get!_some]; omega
  · rw [ite_eq_right hV]
    by_cases hv : st.extra.vdeadline.isSome = true
    · obtain ⟨-, h1, h2⟩ := hold hv
      rw [ite_eq_left hv]
      split <;> (try simp only [Option.get!_some]) <;> omega
    · rw [ite_eq_right hv]
      simp only [hv, Bool.false_eq_true, false_and,
          ↓reduceIte, Option.get!_some]
      omega

theorem mvf1_interrupt_zero (qy : Query) (ctx : MultiviewAPI.Context)
    (val : ViewValue) (pay : ViewProof) (ocert : Option ValueCertificate)
    (he : MultiviewImplementation.interruptImpl qy 0 ctx () =
        .send val pay ocert) : Option.isSome val = true := by
  revert he
  simp only [MultiviewImplementation.interruptImpl, ↓reduceIte]
  split <;> (try split_ifs) <;> intro he <;>
    simp only [PreprepareAPI.InterruptR.send.injEq, reduceCtorEq] at he
  obtain ⟨rfl, -, -⟩ := he
  assumption

theorem mvf1_unseal_zero (qy : Query) (u : MultiviewAPI.UnsealQ)
    (vp : ViewProof)
    (h : (MultiviewImplementation.unsealImpl qy 0 u vp ()).isSome = true) :
    Option.isSome (MultiviewImplementation.unsealImpl qy 0 u vp ()).get!.1 =
      true := by
  revert h
  simp only [MultiviewImplementation.unsealImpl, ↓reduceIte,
      MultiviewImplementation.unsealImplZero]
  split_ifs with hh <;> simp_all

theorem simple_invar_next1_node {P M Nonce : Type} (args : NextArgs' P M Nonce)
    (epcertx epcertx' : ValueCertificate → Option ViewValue) (id : NodeID)
    (h1 : ViewStateInvar1 epcertx args.ca.pcall0 args.stk
        args.ca.codec args.view) (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.ca.tr.base = .local_ dest ctx l)
    (h3 : dest < args.stk.nodes.length)
    (h4 : args.stk.nodes[dest]!.isSome = true)
    (h5 : args.node = args.stk.nodes[dest]!.get!) (h6 : epcertx = epcertx' ∨
      AbstractView.CheckEarlierPrepareCertificateMonotonic epcertx epcertx')
    (h7 :
      let eccheck := MultiviewImplementation.checkEarlierPrepareCertificateImpl
        args.ca.qy args.view
      AbstractView.CheckPrepareCertificateLocalizes eccheck epcertx)
    (h8 : args.view > 0 → EarlierUnsealWellFormedAt epcertx
        args.ca.qy ctx args.view)
    (h9 : args.view > 0 → EarlierInterruptWellFormedAt epcertx
        args.ca.qy ctx args.view)
    (h10 :
      let evt := EnumeratedNetwork.transitionEvent args.ca.crypto args.ca.tr.base
      let evtv := JoinProgram.eventFor args.view args.ca.codec.dec evt
      let vcodec := JoinProgram.codecAt args.ca.codec args.view
      AbstractView.QueryValidHelper (args.ca.pcall0 vcodec) args.ca.crypto
        vcodec args.stk dest evtv (args.ca.qy.fn args.view)) :
    let nodes' := args.stk.nodes.set dest (some (nextNodeView' args))
    let stk' := { args.stk with extra := nextExtraView' args, nodes := nodes' }

    id < stk'.nodes.length ∧
    NodesInvar1 epcertx args.ca.pcall0 args.ca.codec args.stk args.view
    →
    NodeInvarAt1 epcertx' args.ca.pcall0 args.ca.codec stk' args.view id := by
  intro nodes' stk' ⟨_, hinv⟩
  rw [mvf1_nodeInvar_iff]
  rintro ⟨hid', hs'⟩
  have hview : args.stk.extra.params.view = args.view := h1.1
  have he := mvf1_epcertx_mono epcertx epcertx' h6
  obtain ⟨hpL, hpG⟩ := mvf1_extra_priv args dest ctx l hloc h3 h4
  have hmono : AbstractView.CheckPrepareCertificateMonotonic
      (args.ca.pcall0 (JoinProgram.codecAt args.ca.codec args.view)).pcertx
        args.stk.extra.priv
      (nextExtraView' args).priv := by
    intro cert hc
    generalize hb : baseV' args.ca.crypto args.ca.codec args.ca.tr.base
        args.ca.qy args.view = b
    rcases b with g | ⟨d, c, l'⟩
    · rw [hpG g hb]
    · rw [hpL d c l' hb]
      split_ifs with hv
      · exact hv.1 cert hc
      · rfl
  have hold : ∀ i, i < args.stk.nodes.length →
      args.stk.nodes[i]!.isSome = true → Mvf1NodeOk
        (args.ca.pcall0 (JoinProgram.codecAt args.ca.codec args.view)).pcertx
        epcertx
        args.stk.extra.priv args.view args.stk.time args.stk.nodes[i]!.get! :=
    fun i hi hs => (mvf1_nodeInvar_iff _ _ _ _ _ _).1 (hinv i) ⟨hi, hs⟩
  have hlen :
      stk'.nodes.length = args.stk.nodes.length := by simp [stk', nodes']
  by_cases hd : id = dest
  · subst hd
    have hn : stk'.nodes[id]!.get! = nextNodeView' args := by
      simp only [stk', nodes']
      rw [getElem!_pos _ id (by simpa using h3), List.getElem_set_self]; rfl
    rw [hn]
    have ho := hold id h3 h4
    rw [← h5] at ho
    show Mvf1NodeOk _ epcertx' (nextExtraView' args).priv args.view
        args.stk.time _
    unfold nextNodeView'
    dsimp only
    split
    next d c l' hb =>
      have hb' := hb
      rw [hloc] at hb'
      obtain ⟨-, hc⟩ := mvf1_baseV_local _ _ _ _ _ _ _ _ _ _ hb'
      rw [hpL d c l' hb]
      have hok : Mvf1NodeOk
          (args.ca.pcall0 (JoinProgram.codecAt args.ca.codec args.view)).pcertx
          epcertx' (if AbstractView.NextCheckCertificateValid
            (args.ca.pcall0 (JoinProgram.codecAt args.ca.codec args.view))
              args.stk.extra.priv
            (args.ca.tr.abs args.view).priv then (args.ca.tr.abs args.view).priv
            else args.stk.extra.priv) args.view args.stk.time args.node :=
        mvf1NodeOk_transfer _ _ _ _ _ _ _ _ ho he (by
        intro cert hcert
        split_ifs with hv
        · exact hv.1 cert hcert
        · rfl)
      have hfresh := fun hn => mvf1_viewProof_fresh
        (args.ca.pcall0 (JoinProgram.codecAt args.ca.codec args.view))
          args.ca.crypto
        (JoinProgram.codecAt args.ca.codec args.view)
        (AbstractView.proxy
          (args.ca.pcall0 (JoinProgram.codecAt args.ca.codec args.view))
          args.ca.crypto args.stk args.node)
        ⟨baseV' args.ca.crypto args.ca.codec args.ca.tr.base
          args.ca.qy args.view,
          args.ca.tr.abs args.view⟩ epcertx' args.view d c l' hb
        (by
          intro vp hvp
          rw [hc] at hvp ⊢
          have := mvf1_unseal_ok epcertx args.ca.qy ctx args.view h8 vp hvp
          exact ⟨this.1, he _ _ this.2⟩)
        (by
          intro val pay ocert hi hs
          rw [hc] at hi
          have := mvf1_interrupt_ok epcertx args.ca.qy ctx args.view h9 val
              pay ocert hi hs
          exact ⟨this.1, he _ _ this.2⟩)
        hn
      have := mvf1_node_local_ok
        (args.ca.pcall0 (JoinProgram.codecAt args.ca.codec args.view))
        args.ca.crypto (JoinProgram.codecAt args.ca.codec args.view)
        (AbstractView.proxy
          (args.ca.pcall0 (JoinProgram.codecAt args.ca.codec args.view))
          args.ca.crypto args.stk args.node)
        ⟨baseV' args.ca.crypto args.ca.codec args.ca.tr.base
          args.ca.qy args.view, args.ca.tr.abs args.view⟩
        epcertx' d c l' hb
          (by simp only [AbstractView.proxy_old, hview]; convert hok using 2)
        (by simpa only [AbstractView.proxy_old, hview] using hfresh)
      simp only [AbstractView.proxy_old, hview] at this
      convert this using 2
      exact AbstractView.proxy_old _ _ _ _
    next g hb =>
      rw [hpG g hb]
      exact mvf1NodeOk_transfer _ _ _ _ _ _ _ _ ho he (fun _ _ => rfl)
  · have hn : stk'.nodes[id]! = args.stk.nodes[id]! := by
      have hi : id < args.stk.nodes.length := hlen ▸ hid'
      simp only [stk', nodes']
      rw [getElem!_pos _ id (by simpa using hi), getElem!_pos _ id hi,
        List.getElem_set_ne (Ne.symm hd)]
    rw [hn] at hs' ⊢
    exact mvf1NodeOk_transfer _ _ _ _ _ _ _ _
        (hold id (hlen ▸ hid') hs') he hmono

theorem simple_invar_next1 {P M Nonce : Type} (args : NextArgs' P M Nonce)
    (epcertx epcertx' : ValueCertificate → Option ViewValue)
    (h1 : ViewStateInvar1 epcertx args.ca.pcall0 args.stk
        args.ca.codec args.view) (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.ca.tr.base = .local_ dest ctx l)
    (h3 : dest < args.stk.nodes.length)
    (h4 : args.stk.nodes[dest]!.isSome = true)
    (h5 : args.node = args.stk.nodes[dest]!.get!) (h6 : epcertx = epcertx' ∨
      AbstractView.CheckEarlierPrepareCertificateMonotonic epcertx epcertx')
    (h7 :
      let eccheck := MultiviewImplementation.checkEarlierPrepareCertificateImpl
        args.ca.qy args.view
      AbstractView.CheckPrepareCertificateLocalizes eccheck epcertx)
    (h8 : args.view > 0 → EarlierUnsealWellFormedAt epcertx
        args.ca.qy ctx args.view)
    (h9 : args.view > 0 → EarlierInterruptWellFormedAt epcertx
        args.ca.qy ctx args.view)
    (h10 :
      let evt := EnumeratedNetwork.transitionEvent args.ca.crypto args.ca.tr.base
      let evtv := JoinProgram.eventFor args.view args.ca.codec.dec evt
      let vcodec := JoinProgram.codecAt args.ca.codec args.view
      AbstractView.QueryValidHelper (args.ca.pcall0 vcodec) args.ca.crypto
        vcodec args.stk dest evtv (args.ca.qy.fn args.view)) :
    let nodes' := args.stk.nodes.set dest (some (nextNodeView' args))
    let stk' := { args.stk with extra := nextExtraView' args, nodes := nodes' }
    ViewStateInvar1 epcertx' args.ca.pcall0 stk' args.ca.codec args.view := by
  intro nodes' stk'
  have hnodes :
      NodesInvar1 epcertx' args.ca.pcall0 args.ca.codec stk' args.view := by
    intro id
    by_cases hid : id < stk'.nodes.length
    · exact simple_invar_next1_node args epcertx epcertx' id h1 dest ctx l
        hloc h3 h4 h5 h6 h7 h8 h9 h10 ⟨hid, h1.2.2.2.2.2.2⟩
    · rw [mvf1_nodeInvar_iff]; intro h; exact absurd h.1 hid
  obtain ⟨h1a, h1b, h1c, h1d, h1e, h1f, h1g⟩ := h1
  have he := mvf1_epcertx_mono epcertx epcertx' h6
  obtain ⟨hpL, hpG⟩ := mvf1_extra_priv args dest ctx l hloc h3 h4
  obtain ⟨hG, hL⟩ := mvf1_extra_shape args dest ctx l hloc h3 h4
  have hdest : args.stk.nodes[dest]! = some args.node := by
    rw [h5]; rcases hn : args.stk.nodes[dest]! with _ | n
    · rw [hn] at h4; cases h4
    · rfl
  generalize hb :
    baseV' args.ca.crypto args.ca.codec args.ca.tr.base args.ca.qy args.view = b
    at hpL hpG hG hL
  rcases b with g | ⟨d, c, l'⟩
  · obtain ⟨hx, hn⟩ := hG g rfl
    have hns : nodes' = args.stk.nodes := by
      simp only [nodes', hn]
      rw [← hdest, getElem!_pos _ dest h3]
      exact List.set_getElem_self h3
    have hstk : stk' = { args.stk with extra := args.stk.extra } := by
      simp only [stk', hx, hns]
    rw [hstk]
    refine ⟨h1a, h1b, h1c, h1d, ?_, h1f, ?_⟩
    · intro p hp
      exact mvf1_pcvh_transfer _ _ _ _ _ _ _ _ (h1e p hp) he (fun _ _ => rfl)
    · rw [← hstk]; exact hnodes
  · have hx := hL d c l' rfl
    have hb' := hb
    rw [hloc] at hb'
    obtain ⟨rfl, hc⟩ := mvf1_baseV_local _ _ _ _ _ _ _ _ _ _ hb'
    have hNV : nextNodeView' args = AbstractView.nextNodeLocal
        (args.ca.pcall0 (JoinProgram.codecAt args.ca.codec args.view))
          args.ca.crypto
        (JoinProgram.codecAt args.ca.codec args.view)
        (AbstractView.proxy
          (args.ca.pcall0 (JoinProgram.codecAt args.ca.codec args.view))
          args.ca.crypto args.stk args.node)
            ⟨.local_ d c l', args.ca.tr.abs args.view⟩ := by
      unfold nextNodeView'
      dsimp only
      rw [hb]
    have hpar : (nextExtraView' args).params = args.stk.extra.params := by
      rw [hx]; rfl
    have hsend := congrArg (·.send) hx
    have hpcerts := congrArg (·.pcerts) hx
    have hdl := congrArg (·.vdeadline) hx
    simp only [AbstractView.nextExtra] at hsend hpcerts hdl
    have hold := (mvf1_nodeInvar_iff _ _ _ _ _ _).1 (h1g d) ⟨h3, h4⟩
    rw [hdest, Option.get!_some] at hold
    have hnd : nodes'[d]! = some (nextNodeView' args) := by
      simp only [nodes']; rw
          [getElem!_pos _ d (by simpa using h3), List.getElem_set_self]
    obtain ⟨F1, F2, F3, F4⟩ := mvf1_node_local_facts
      (args.ca.pcall0 (JoinProgram.codecAt args.ca.codec args.view))
        args.ca.crypto
      (JoinProgram.codecAt args.ca.codec args.view)
      (AbstractView.proxy
        (args.ca.pcall0 (JoinProgram.codecAt args.ca.codec args.view))
        args.ca.crypto args.stk args.node)
          ⟨.local_ d c l', args.ca.tr.abs args.view⟩ d c l'
      rfl (fun h => (hold.2.2.2.2 h).1)
    rw [← hNV] at F1 F2 F3 F4
    have hPn : (AbstractView.proxy
        (args.ca.pcall0 (JoinProgram.codecAt args.ca.codec args.view))
        args.ca.crypto args.stk args.node).node = args.node := rfl
    have hPe : (AbstractView.proxy
        (args.ca.pcall0 (JoinProgram.codecAt args.ca.codec args.view))
        args.ca.crypto args.stk args.node).extra = args.stk.extra := rfl
    simp only [hPn, hPe] at F2 F3 F4 hsend
    have hkeep : args.stk.extra.send.isSome = true →
        (nextExtraView' args).send = args.stk.extra.send := by
      intro hs
      rw [hsend]
      split_ifs
      · exact (mvf1_nextSend_shape _ _ d c l' rfl).1 hs
      · rfl
    have hsc : (nextExtraView' args).send = args.stk.extra.send ∨
        ((nextExtraView' args).send = AbstractView.nextSend
          (AbstractView.proxy
            (args.ca.pcall0 (JoinProgram.codecAt args.ca.codec args.view))
            args.ca.crypto args.stk args.node)
              ⟨.local_ d c l', args.ca.tr.abs args.view⟩ ∧
         (args.node.vproof.isNone = true →
          (AbstractView.nextNodeViewProof
            (args.ca.pcall0 (JoinProgram.codecAt args.ca.codec args.view))
            args.ca.crypto (JoinProgram.codecAt args.ca.codec args.view)
            (AbstractView.proxy
              (args.ca.pcall0 (JoinProgram.codecAt args.ca.codec args.view))
              args.ca.crypto args.stk args.node)
            ⟨.local_ d c l', args.ca.tr.abs args.view⟩).isSome = true)) := by
      rw [hsend]
      split_ifs with hh
      · exact .inr ⟨rfl, hh⟩
      · exact .inl rfl
    have hfresh : args.stk.extra.send = none →
        (nextExtraView' args).send.isSome = true → (∀ t, l' ≠ .timeout t) ∧
        (nextNodeView' args).vproof.isSome = true ∧
        ((∃ val pay ocert, c.pp.interrupt () = .send val pay ocert ∧
            (nextExtraView' args).send = some (val, some pay)) ∨
         ((c.pp.unseal_ (args.ca.tr.abs args.view).msend.get! ()).isSome =
          true ∧ (nextExtraView' args).send = some
              ((c.pp.unseal_ (args.ca.tr.abs args.view).msend.get! ()).get!.1,
                none))) := by
      intro hn hs
      rcases hsc with e | ⟨e, hv⟩
      · rw [e, hn] at hs; cases hs
      · rw [e] at hs
        obtain ⟨hl, hw⟩ := (mvf1_nextSend_shape _ _ d c l' rfl).2 hn hs
        rw [← e] at hw
        refine ⟨hl, ?_, hw⟩
        rw [F1 hl]
        rcases hvo : args.node.vproof with _ | v
        · exact hv (by rw [hvo]; rfl)
        · have := F2 (by rw [hvo]; rfl)
          rw [F1 hl] at this
          rw [this, hvo]; rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hnodes⟩
    · show (nextExtraView' args).params.view = args.view
      rw [hpar]; exact h1a
    · show args.view = 0 ∧ (nextExtraView' args).send.isSome = true →
        Option.isSome (nextExtraView' args).send.get!.1 = true
      rintro ⟨hv0, hs⟩
      by_cases hsO : args.stk.extra.send.isSome = true
      · rw [hkeep hsO]; exact h1b ⟨hv0, hsO⟩
      · have hn : args.stk.extra.send = none := by simpa using hsO
        obtain ⟨-, -, hw⟩ := hfresh hn hs
        rcases hw with ⟨val, pay, ocert, hi, e⟩ | ⟨hu, e⟩
        · rw [e]
          rw [hc] at hi
          simp only [MultiviewImplementation.preprepareContext] at hi
          rw [hv0] at hi
          exact mvf1_interrupt_zero _ _ _ _ _ hi
        · rw [e]
          rw [hc] at hu ⊢
          simp only [MultiviewImplementation.preprepareContext] at hu ⊢
          rw [hv0] at hu ⊢
          exact mvf1_unseal_zero _ _ _ hu
    · show CommittableView1 nodes' → (nextExtraView' args).send.isSome = true
      intro hC
      by_cases hO : CommittableView1 args.stk.nodes
      · rw [hkeep (h1c hO)]; exact h1c hO
      · obtain ⟨-, -, hne⟩ :=
          committableView1_changes args d ctx l hloc h3 h4 h5
          (fun hh => hO (hh.1 hC))
        change (args.stk.nodes[d]!.get!.pcert.isSome &&
          args.stk.nodes[d]!.get!.pcommit) ≠
          (nodes'[d]!.get!.pcert.isSome && nodes'[d]!.get!.pcommit) at hne
        rw [hnd, hdest] at hne
        simp only [Option.get!_some] at hne
        cases hN :
            ((nextNodeView' args).pcert.isSome && (nextNodeView' args).pcommit)
        · rw [hN] at hne
          have hO' : (args.node.pcert.isSome && args.node.pcommit) =
              true := by simpa using hne
          rw [F4 hO'] at hN; cases hN
        · rcases F3 hN with h | h
          · rw [h, hN] at hne; exact absurd rfl hne
          · rw [hkeep h]; exact h
    · show (nextExtraView' args).send.isSome = true →
          ¬ NoNodesStartedView1 nodes'
      intro hs hN
      by_cases hsO : args.stk.extra.send.isSome = true
      · apply h1d hsO
        rintro id ⟨hid, hsid⟩
        by_cases hd : id = d
        · subst hd
          rw [hdest, Option.get!_some]
          have := hN id ⟨by simpa [nodes'] using hid, by rw [hnd]; rfl⟩
          rw [hnd, Option.get!_some] at this
          rcases hv : args.node.vproof with _ | v
          · rfl
          · rw [F2 (by rw [hv]; rfl), hv] at this; cases this
        · have e : nodes'[id]! = args.stk.nodes[id]! := by
            simp only [nodes']
            rw [getElem!_pos _ id (by simpa using hid), getElem!_pos _ id hid,
              List.getElem_set_ne (Ne.symm hd)]
          have := hN id ⟨by simpa [nodes'] using hid, by rw [e]; exact hsid⟩
          rwa [e] at this
      · have hn : args.stk.extra.send = none := by simpa using hsO
        obtain ⟨-, hv, -⟩ := hfresh hn hs
        have := hN d ⟨by simpa [nodes'] using h3, by rw [hnd]; rfl⟩
        rw [hnd, Option.get!_some, Option.isNone_iff_eq_none] at this
        rw [this] at hv; cases hv
    · show AbstractView.CheckPrepareCertificateConsistent
        (AbstractView.privateCertificateValue
          (args.ca.pcall0 (JoinProgram.codecAt args.ca.codec args.view)).pcertx
            epcertx'
          (nextExtraView' args).priv (nextExtraView' args).params.view)
        (nextExtraView' args).pcerts
      rw [hpar, hpcerts]
      have hmono : AbstractView.CheckPrepareCertificateMonotonic
          (args.ca.pcall0 (JoinProgram.codecAt args.ca.codec args.view)).pcertx
            args.stk.extra.priv
          (nextExtraView' args).priv := by
        intro cert hcert
        rw [hpL d c l' rfl]
        split_ifs with hv
        · exact hv.1 cert hcert
        · rfl
      intro p hp
      rcases mvf1_pcerts_shape _ _ _ _ d c l' rfl p hp with hp | hp
      · exact mvf1_pcvh_transfer _ _ _ _ _ _ _ _ (h1e p hp) he hmono
      · simp only [hPe, AbstractView.checkCertificate] at hp
        simp only [AbstractView.privateCertificateValue,
            AbstractView.privateCertificateValueHelper]
        split_ifs at hp ⊢
        · rw [← hmono _ (by rw [hp]; rfl)]; exact hp
        · rw [hc] at hp
          have := h7 p.1
          simp only at this hp
          rw [this] at hp
          exact he _ _ hp
    · show (nextExtraView' args).vdeadline.isSome = true →
        AbstractView.MajoritySent nodes' ∧
        (nextExtraView' args).vdeadline.get! ≤ args.stk.time + args.stk.delay +
          args.stk.delay + 2 ∧
        args.stk.time ≤ (nextExtraView' args).vdeadline.get! + 1
      rw [hdl]
      intro hs
      apply mvf1_deadline_ok _ _ _ _ nodes' _ _ hs
      · intro hv
        obtain ⟨hm, hb1, hb2⟩ := h1f hv
        refine ⟨?_, hb1, hb2⟩
        apply mvf1_majoritySent_mono _ d _ h3 h4 _ hm
        rw [hdest, Option.get!_some]
        exact fun h => (mvf1_nextNodeView_vcsent args h).1
      · intro hm
        simpa [AbstractView.summarize] using hm

theorem mvf2_extra_params {P M Nonce : Type} (a : NextArgs' P M Nonce) :
    (nextExtraView' a).params = a.stk.extra.params := by
  unfold nextExtraView' AbstractView.nextExtra
  have hshape : (∃ g, baseV' a.ca.crypto a.ca.codec a.ca.tr.base a.ca.qy
      a.view = .global g) ∨
      ∃ d c l, baseV' a.ca.crypto a.ca.codec a.ca.tr.base a.ca.qy a.view =
        .local_ d c l := by
    rcases baseV' a.ca.crypto a.ca.codec a.ca.tr.base a.ca.qy
        a.view with g | ⟨d, c, l⟩
    · exact .inl ⟨g, rfl⟩
    · exact .inr ⟨d, c, l, rfl⟩
  rcases hshape with ⟨g, hb⟩ | ⟨d, c, l, hb⟩ <;> simp only [hb] <;> split <;> (try split_ifs) <;>
    rfl

theorem mvf2_extra_priv {P M Nonce : Type} (a : NextArgs' P M Nonce) :
    (nextExtraView' a).priv = a.stk.extra.priv ∨
    AbstractView.CheckCertificateMonotonic
      (a.ca.pcall0 (JoinProgram.codecAt a.ca.codec a.view))
      a.stk.extra.priv (nextExtraView' a).priv := by
  unfold nextExtraView'
  split
  · dsimp only
    split_ifs
    · have hshape : (∃ g, baseV' a.ca.crypto a.ca.codec a.ca.tr.base a.ca.qy
          a.view = .global g) ∨
          ∃ d c l, baseV' a.ca.crypto a.ca.codec a.ca.tr.base a.ca.qy a.view =
            .local_ d c l := by
        rcases baseV' a.ca.crypto a.ca.codec a.ca.tr.base a.ca.qy
            a.view with g | ⟨d, c, l⟩
        · exact .inl ⟨g, rfl⟩
        · exact .inr ⟨d, c, l, rfl⟩
      rcases hshape with ⟨g, hb⟩ | ⟨d, c, l, hb⟩
      · left; simp only [hb, AbstractView.nextExtra]; rfl
      · simp only [hb, AbstractView.nextExtra]
        split_ifs with hc
        · exact .inr hc
        · exact .inl rfl
    · exact .inl rfl
  · exact .inl rfl

theorem mvf2_ite {α : Type} {c : Prop} [Decidable c] (a b : α) (P : α → Prop)
    (h1 : c → P a) (h2 : ¬ c → P b) : P (if c then a else b) := by
  by_cases h : c
  · simp only [h, ite_true]; exact h1 h
  · simp only [h, ↓reduceIte]; exact h2 h

theorem mvf2_baseV_shape {P M Nonce : Type} (a : NextArgs' P M Nonce) :
    (∃ g, baseV' a.ca.crypto a.ca.codec a.ca.tr.base a.ca.qy
        a.view = .global g) ∨
    ∃ d c l, baseV' a.ca.crypto a.ca.codec a.ca.tr.base a.ca.qy a.view =
      .local_ d c l := by
  rcases baseV' a.ca.crypto a.ca.codec a.ca.tr.base a.ca.qy
      a.view with g | ⟨d, c, l⟩
  · exact .inl ⟨g, rfl⟩
  · exact .inr ⟨d, c, l, rfl⟩

theorem mvf2_send_cases {P M Nonce : Type} (args : NextArgs' P M Nonce)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.ca.tr.base = .local_ dest ctx l)
    (h3 : dest < args.stk.nodes.length)
    (h4 : args.stk.nodes[dest]!.isSome = true)
    (hs : (nextExtraView' args).send.isSome = true) :
    (args.stk.extra.send.isSome = true ∧ (nextExtraView' args).send =
        args.stk.extra.send) ∨ (args.stk.extra.send = none ∧
      ((∃ val pay ocert, (MultiviewImplementation.preprepareContext args.ca.qy
          args.view ctx).interrupt () = .send val pay ocert ∧
            (nextExtraView' args).send = some (val, some pay)) ∨
       (((MultiviewImplementation.preprepareContext args.ca.qy
          args.view ctx).unseal_
          (args.ca.tr.abs args.view).msend.get! ()).isSome = true ∧
        (nextExtraView' args).send =
          some (((MultiviewImplementation.preprepareContext args.ca.qy
          args.view ctx).unseal_ (args.ca.tr.abs args.view).msend.get!
            ()).get!.1, none)))) := by
  have hsh := mvf1_extra_shape args dest ctx l hloc h3 h4
  simp only at hsh
  rcases mvf2_baseV_shape args with ⟨g, hb⟩ | ⟨d, c, l', hb⟩
  · left
    rw [(hsh.1 g hb).1] at hs ⊢
    exact ⟨hs, rfl⟩
  · have he := hsh.2 d c l' hb
    have hbl := hb
    rw [hloc] at hbl
    obtain ⟨-, hc⟩ := mvf1_baseV_local _ _ _ _ _ _ _ _ _ _ hbl
    subst hc
    have hshape := mvf1_nextSend_shape
      (AbstractView.proxy
        (args.ca.pcall0 (JoinProgram.codecAt args.ca.codec args.view))
        args.ca.crypto args.stk args.node)
      (⟨baseV' args.ca.crypto args.ca.codec args.ca.tr.base
        args.ca.qy args.view,
        args.ca.tr.abs args.view⟩ : AbstractView.Transition P Nonce) d _ l' hb
    simp only [AbstractView.proxy_old, hb] at hshape
    rw [he] at hs ⊢
    unfold AbstractView.nextExtra at hs ⊢
    simp only [hb] at hs ⊢
    by_cases hso : args.stk.extra.send.isSome = true
    · left
      refine ⟨hso, ?_⟩
      simp only [AbstractView.proxy_old]
      apply mvf2_ite (P := fun x => x = args.stk.extra.send)
      · intro _; exact hshape.1 hso
      · intro _; rfl
    · right
      have hn : args.stk.extra.send = none := by simpa using hso
      refine ⟨hn, ?_⟩
      simp only [AbstractView.proxy_old] at hs ⊢
      revert hs
      apply mvf2_ite (P := fun x => x.isSome = true →
        (∃ val pay ocert, (MultiviewImplementation.preprepareContext args.ca.qy
          args.view ctx).interrupt
          () = .send val pay ocert ∧ x = some (val, some pay)) ∨
       (((MultiviewImplementation.preprepareContext args.ca.qy
          args.view ctx).unseal_
          (args.ca.tr.abs args.view).msend.get! ()).isSome = true ∧
        x = some (((MultiviewImplementation.preprepareContext args.ca.qy
          args.view ctx).unseal_ (args.ca.tr.abs args.view).msend.get!
            ()).get!.1, none)))
      · intro _ hs; exact (hshape.2 hn hs).2
      · intro _ hs; rw [hn] at hs; simp at hs

theorem mvf2_composite_mono {P : Type} (pcertx : P → ValueCertificate →
        Option ViewValue)
    (priv priv' : P) (epcertx epcertx' : ValueCertificate →
        Option ViewValue) (view : View)
    (h1 : AbstractView.CheckEarlierPrepareCertificateMonotonic epcertx epcertx')
    (h2 : priv' = priv ∨ AbstractView.CheckPrepareCertificateMonotonic
        pcertx priv priv') :
    AbstractView.CheckEarlierPrepareCertificateMonotonic
      (AbstractView.privateCertificateValue pcertx epcertx priv view)
      (AbstractView.privateCertificateValue pcertx epcertx' priv' view) := by
  intro pcert hs
  simp only [AbstractView.privateCertificateValue,
    AbstractView.privateCertificateValueHelper] at hs ⊢
  split_ifs at hs ⊢
  · rcases h2 with rfl | h2
    · rfl
    · exact (h2 pcert hs).symm
  · exact h1 pcert hs

theorem mvf2_vcertx_transport {P : Type} (pcall : AbstractView.PrivateCall P)
    (priv priv' : P) (epcertx epcertx' : ValueCertificate → Option ViewValue)
    (view : View) (vproof : ViewProof)
    (hv : AbstractView.PrivateViewProofCheckMonotonic pcall.vcertx)
    (hmono : AbstractView.CheckEarlierPrepareCertificateMonotonic
        epcertx epcertx')
    (hpriv : priv' = priv ∨ AbstractView.CheckCertificateMonotonic
        pcall priv priv') (hs : (pcall.vcertx priv
      (AbstractView.privateCertificateValue pcall.pcertx epcertx priv view)
      vproof).isSome = true) : pcall.vcertx priv'
      (AbstractView.privateCertificateValue pcall.pcertx epcertx' priv' view)
      vproof = pcall.vcertx priv
      (AbstractView.privateCertificateValue pcall.pcertx epcertx priv view)
      vproof := by
  have hm :=
    mvf2_composite_mono pcall.pcertx priv priv' epcertx epcertx' view hmono
    (hpriv.imp id (fun h => h.1))
  rcases hpriv with e | h
  · subst e; exact hv _ _ _ _ hm hs
  · exact (h.2 _ _ vproof ⟨hm, hs⟩).symm

theorem mvf2_sealed_transport {P M : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (stk stk' : AbstractView.State P)
    (send : ViewValue) (view : View) (vproof : ViewProof) (epcertx epcertx' :
      ValueCertificate → Option ViewValue)
    (hv : AbstractView.PrivateViewProofCheckMonotonic
        (pcall0 (JoinProgram.codecAt codec view)).vcertx)
    (hmono : AbstractView.CheckEarlierPrepareCertificateMonotonic
        epcertx epcertx') (hpriv : stk'.extra.priv = stk.extra.priv ∨
      AbstractView.CheckCertificateMonotonic
        (pcall0 (JoinProgram.codecAt codec view))
        stk.extra.priv stk'.extra.priv)
    (h : SendSealedIn epcertx pcall0 stk send codec view vproof) :
    SendSealedIn epcertx' pcall0 stk' send codec view vproof := by
  unfold SendSealedIn at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  have e := mvf2_vcertx_transport _ _ _ _ _ view vproof hv hmono hpriv h1
  simp only at e ⊢
  rw [e]
  refine ⟨h1, fun hp => ?_, h3⟩
  obtain ⟨hv1, hv2⟩ := h2 hp
  split_ifs at hv1 hv2 ⊢ with hvw
  · rcases hpriv with ep | hp'
    · rw [ep]; exact ⟨hv1, hv2⟩
    · rw [← hp'.1 _ hv1]; exact ⟨hv1, hv2⟩
  · rw [hmono _ hv1]; exact ⟨hv1, hv2⟩

theorem mvf2_sealed_from_sendable {P M Nonce : Type}
    (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (stk : AbstractView.State P) (dest : Nat) (evt : Event)
    (query : ViewAPI.Query) (epcertx : ValueCertificate →
        Option ViewValue) (view : View)
    (eccheck : ViewChangeVoteAPI.CheckPrepareCertificateQ)
    (unseal_ : PreprepareAPI.UnsealQ) (val : ViewValue)
    (oc : Option ValueCertificate)
    (pay : ViewProof) (hq : AbstractView.QueryValidHelper
      (pcall0 (JoinProgram.codecAt codec view)) crypto
      (JoinProgram.codecAt codec view) stk dest evt query)
    (hd : dest < stk.nodes.length) (hds : stk.nodes[dest]!.isSome = true)
    (hloc : AbstractView.CheckPrepareCertificateLocalizes eccheck epcertx)
    (hcons : AbstractView.CheckPrepareCertificateConsistent
      (AbstractView.privateCertificateValue
        (pcall0 (JoinProgram.codecAt codec view)).pcertx epcertx
        stk.extra.priv stk.extra.params.view) stk.extra.pcerts)
    (hpv : stk.extra.params.view = view)
    (hns : query.checkSendableNewViewMessage eccheck
      (ViewAPI.checkViewProof unseal_) () = some (val, oc, pay)) :
    SendSealedIn epcertx pcall0 stk val codec view pay ∧
    SendValidationInvar epcertx pcall0 stk codec view val pay := by
  have hok := (hq.1 _ (honestNode_iff_get!.2 ⟨hd, hds, rfl⟩)).2.2.2 eccheck
      unseal_ epcertx
  rw [hns] at hok
  have hm := hok.2 rfl
  split at hm
  · obtain ⟨-, -, -, hm4⟩ := hm
    obtain ⟨hpc, hiff, -, hnone, hsome⟩ := hm4 ⟨hloc, hcons⟩
    simp only [Option.get!_some, hpv] at hpc hiff hnone hsome
    have key :
        ∀ pc, (pcall0 (JoinProgram.codecAt codec view)).vcertx stk.extra.priv
        (AbstractView.privateCertificateValue
          (pcall0 (JoinProgram.codecAt codec view)).pcertx
          epcertx stk.extra.priv view) pay = some (some pc) →
        AbstractView.privateCertificateValueHelper
          (pcall0 (JoinProgram.codecAt codec view)).pcertx
          epcertx stk.extra.priv view pc = some val := by
      intro pc he
      rw [he] at hsome
      have := (hsome rfl).2
      simp only [Option.get!_some] at this
      exact this.symm
    refine ⟨⟨hpc, fun hs => ?_, hnone⟩, ⟨hpc, hnone, fun hs => ?_⟩⟩
    · obtain ⟨pc, hpc'⟩ :
          ∃ pc, (pcall0 (JoinProgram.codecAt codec view)).vcertx stk.extra.priv
          (AbstractView.privateCertificateValue
            (pcall0 (JoinProgram.codecAt codec view)).pcertx
            epcertx stk.extra.priv view) pay = some (some pc) := by
        revert hpc hs
        rcases (pcall0 (JoinProgram.codecAt codec view)).vcertx _ _
            pay with _ | ⟨_ | pc⟩ <;> simp
      have := key pc hpc'
      simp only [AbstractView.privateCertificateValueHelper] at this
      simp only [hpc', Option.get!_some, this, Option.isSome_some, true_and]
    · obtain ⟨pc, hpc'⟩ :
          ∃ pc, (pcall0 (JoinProgram.codecAt codec view)).vcertx stk.extra.priv
          (AbstractView.privateCertificateValue
            (pcall0 (JoinProgram.codecAt codec view)).pcertx
            epcertx stk.extra.priv view) pay = some (some pc) := by
        revert hpc hs
        rcases (pcall0 (JoinProgram.codecAt codec view)).vcertx _ _
            pay with _ | ⟨_ | pc⟩ <;> simp
      have := key pc hpc'
      simp only [hpc', Option.get!_some, hpv, this,
          Option.isSome_some, true_and]
  · exact hm.elim

theorem mvf2_composite_loc {P : Type}
    (pcall : AbstractView.PrivateCall P) (priv : P) (qy : Query)
    (epcertx : ValueCertificate → Option ViewValue) (view : View)
    (h1 : AbstractView.CheckCurrentPrepareCertificateLocalizes priv
      (qy.fn view).checkCurrentPrepareCertificate pcall.pcertx)
    (h2 : AbstractView.CheckPrepareCertificateLocalizes
      (MultiviewImplementation.checkEarlierPrepareCertificateImpl qy view)
        epcertx) : AbstractView.CheckPrepareCertificateLocalizes
      (MultiviewImplementation.checkEarlierPrepareCertificateImpl qy (view+1))
      (AbstractView.privateCertificateValue pcall.pcertx epcertx
          priv view) := by
  intro cert
  have h2c := h2 cert
  simp only [MultiviewImplementation.checkEarlierPrepareCertificateImpl,
    MultiviewImplementation.checkEarlierPrepareCertificateHelper] at h2c ⊢
  simp only [AbstractView.privateCertificateValue,
      AbstractView.privateCertificateValueHelper]
  by_cases hv : cert.view = view
  · subst hv
    have : ¬ cert.view ≥ cert.view + 1 := by unfold View at *; omega
    simp only [this, ↓reduceIte]
    exact h1 cert
  · simp only [hv, ↓reduceIte]
    rw [← h2c]
    by_cases hl : cert.view < view
    · have a : ¬ cert.view ≥ view + 1 := by unfold View at *; omega
      have b : ¬ cert.view ≥ view := by unfold View at *; omega
      simp only [a, b, ↓reduceIte]
    · have a : cert.view ≥ view + 1 := by unfold View at *; omega
      have b : cert.view ≥ view := by unfold View at *; omega
      simp only [a, b, ite_true]

theorem mvf2_sealed_from_unseal {P M Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (stk : AbstractView.State P) (dest : Nat) (evt : Event) (qy : Query)
    (epcertx : ValueCertificate → Option ViewValue)
    (view : View) (u : MultiviewAPI.UnsealQ)
    (vp : ViewProof) (hq : AbstractView.QueryValidHelper
      (pcall0 (JoinProgram.codecAt codec view)) crypto
      (JoinProgram.codecAt codec view) stk dest evt (qy.fn view))
    (hloc : AbstractView.CheckPrepareCertificateLocalizes
      (MultiviewImplementation.checkEarlierPrepareCertificateImpl qy view)
        epcertx) (hpv : stk.extra.params.view = view)
    (hs : (MultiviewImplementation.unsealImpl qy (view+1) u vp ()).isSome =
        true) : SendSealedIn epcertx pcall0 stk
      (MultiviewImplementation.unsealImpl qy (view+1) u vp ()).get!.1
      codec view vp := by
  have hl := mvf2_composite_loc (pcall0 (JoinProgram.codecAt codec view))
    stk.extra.priv qy epcertx view hq.2.2.2.1 hloc
  have hla := hq.2.1.1 epcertx
    (MultiviewImplementation.checkEarlierPrepareCertificateImpl qy (view+1)) vp
  simp only [hpv] at hla
  have hv1 : ¬ (view + 1 = 0) := by unfold View; omega
  simp only [MultiviewImplementation.unsealImpl, hv1, ↓reduceIte,
    MultiviewImplementation.unsealImplNonzero,
      MultiviewImplementation.unsealImplHelper,
    MultiviewImplementation.unsealHelper2, Nat.add_sub_cancel] at hs ⊢
  obtain ⟨hiff, hpc⟩ := hla hl
  unfold SendSealedIn
  dsimp only
  generalize (qy.fn view).checkReceivedNewViewMessage
    (MultiviewImplementation.checkEarlierPrepareCertificateImpl qy (view + 1))
      vp () = r
    at hs hiff hpc ⊢
  generalize (pcall0 (JoinProgram.codecAt codec view)).vcertx stk.extra.priv
    (AbstractView.privateCertificateValue
      (pcall0 (JoinProgram.codecAt codec view)).pcertx epcertx
      stk.extra.priv view) vp = pc at hiff hpc ⊢
  rcases r with _ | ⟨_ | ⟨val, c⟩⟩
  · simp at hs
  · rcases pc with _ | ⟨_ | c'⟩
    · simp at hiff
    · simp
    · simp at hpc
  · rcases pc with _ | ⟨_ | c'⟩
    · simp at hiff
    · simp at hpc
    · simp only [Option.get!_some, Option.isSome_some,
        Option.isNone_some, true_implies,
        Bool.false_eq_true, false_implies, true_and] at hpc
      obtain ⟨hc, hval⟩ := hpc
      subst hc
      have e : (if c.view = view then (pcall0
                                        (JoinProgram.codecAt codec view)).pcertx
          stk.extra.priv c else epcertx c) = some val := hval.symm
      refine ⟨rfl, fun _ => ?_, fun h => by simp at h⟩
      show (if c.view = view then (pcall0
                                    (JoinProgram.codecAt codec view)).pcertx
          stk.extra.priv c else epcertx c).isSome = true ∧
        val = (if c.view = view then (pcall0
                                       (JoinProgram.codecAt codec view)).pcertx
          stk.extra.priv c else epcertx c).get!
      rw [e]; simp

theorem mvf2_svi_transport {P M : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (stk stk' : AbstractView.State P)
    (view : View) (vval : ViewValue) (vproof : ViewProof) (epcertx epcertx' :
      ValueCertificate → Option ViewValue)
    (hv : AbstractView.PrivateViewProofCheckMonotonic
        (pcall0 (JoinProgram.codecAt codec view)).vcertx)
    (hmono : AbstractView.CheckEarlierPrepareCertificateMonotonic
        epcertx epcertx') (hpriv : stk'.extra.priv = stk.extra.priv ∨
      AbstractView.CheckCertificateMonotonic
        (pcall0 (JoinProgram.codecAt codec view))
        stk.extra.priv stk'.extra.priv)
    (hparams : stk'.extra.params = stk.extra.params)
    (h : SendValidationInvar epcertx pcall0 stk codec view vval vproof) :
    SendValidationInvar epcertx' pcall0 stk' codec view vval vproof := by
  unfold SendValidationInvar at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  have e := mvf2_vcertx_transport _ _ _ _ _ view vproof hv hmono hpriv h1
  simp only at e ⊢
  rw [e, hparams]
  refine ⟨h1, h2, fun hp => ?_⟩
  obtain ⟨hv1, hv2⟩ := h3 hp
  simp only [AbstractView.privateCertificateValueHelper] at hv1 hv2 ⊢
  split_ifs at hv1 hv2 ⊢ with hvw
  · rcases hpriv with ep | hp'
    · rw [ep]; exact ⟨hv1, hv2⟩
    · rw [← hp'.1 _ hv1]; exact ⟨hv1, hv2⟩
  · rw [hmono _ hv1]; exact ⟨hv1, hv2⟩

theorem mvf2_interrupt_send (q : Query) (v : View) (ctx : MultiviewAPI.Context)
    (val : ViewValue) (pay : ViewProof) (oc : Option ValueCertificate)
    (h : (MultiviewImplementation.preprepareContext q (v+1) ctx).interrupt () =
        .send val pay oc) : (q.fn v).checkSendableNewViewMessage
      (MultiviewImplementation.checkEarlierPrepareCertificateImpl q v)
      (ViewAPI.checkViewProof
          (MultiviewImplementation.unsealImpl q v ctx.unseal_)) () =
      some (val, oc, pay) := by
  have hv1 : ¬ (v + 1 = 0) := by unfold View; omega
  simp only [MultiviewImplementation.preprepareContext,
    MultiviewImplementation.interruptImpl, hv1, ↓reduceIte,
      Nat.add_sub_cancel, MultiviewImplementation.checkViewProofImpl] at h
  revert h
  rcases (q.fn v).checkSendableNewViewMessage _ _ () with _ | ⟨a, b, c⟩
  · simp
  · simp only [Option.isSome_some, ite_true, Option.get!_some,
        PreprepareAPI.InterruptR.send.injEq]
    rintro ⟨rfl, rfl, rfl⟩; rfl

theorem simple_invar_nextSend_sealed {P M Nonce : Type}
    (args args1 : NextArgs' P M Nonce) (epcertx epcertx1 epcertx' :
      ValueCertificate → Option ViewValue)
    (h1 : args.ca = args1.ca) (h2 : args.view+1 = args1.view)
    (h3 : ViewStateInvar1 epcertx args.ca.pcall0 args.stk
        args.ca.codec args.view)
    (h4 : ViewStateInvar1 epcertx1 args.ca.pcall0 args1.stk
        args.ca.codec (args.view+1))
    (h5 : ViewStateInvar2 epcertx args.ca.pcall0 args.stk args1.stk
        args.ca.codec args.view) (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.ca.tr.base = .local_ dest ctx l)
    (h7 : dest < args.stk.nodes.length)
    (h8 : args.stk.nodes[dest]!.isSome = true)
    (h9 : args.node = args.stk.nodes[dest]!.get!)
    (dest1 : Nat) (ctx1 : MultiviewAPI.Context)
    (l1 : EnumeratedNetwork.LocalTransition Nonce)
    (hloc1 : args1.ca.tr.base = .local_ dest1 ctx1 l1)
    (h11 : dest1 < args1.stk.nodes.length)
    (h12 : args1.stk.nodes[dest1]!.isSome = true)
    (h13 : args1.node = args1.stk.nodes[dest1]!.get!) (h14 :
      let evt := EnumeratedNetwork.transitionEvent args.ca.crypto args.ca.tr.base
      let evtv := JoinProgram.eventFor args.view args.ca.codec.dec evt
      let vcodec := JoinProgram.codecAt args.ca.codec args.view
      AbstractView.QueryValidHelper (args.ca.pcall0 vcodec) args.ca.crypto
        vcodec args.stk dest evtv (args.ca.qy.fn args.view))
    (h15 :
      let evt := EnumeratedNetwork.transitionEvent args1.ca.crypto args1.ca.tr.base
      let evtv := JoinProgram.eventFor args1.view args1.ca.codec.dec evt
      let vcodec := JoinProgram.codecAt args1.ca.codec args1.view
      AbstractView.QueryValidHelper (args1.ca.pcall0 vcodec) args1.ca.crypto
        vcodec args1.stk dest1 evtv (args1.ca.qy.fn args1.view))
    (h16 : AbstractView.CheckEarlierPrepareCertificateMonotonic
        epcertx epcertx')
    (h17 :
      let eccheck := MultiviewImplementation.checkEarlierPrepareCertificateImpl
        args.ca.qy args.view
      AbstractView.CheckPrepareCertificateLocalizes eccheck epcertx) :
    let nodes' := args.stk.nodes.set dest (some (nextNodeView' args))
    let nodes1' := args1.stk.nodes.set dest1 (some (nextNodeView' args1))
    let stk' := { args.stk with extra := nextExtraView' args, nodes := nodes' }
    let stk1' :=
      { args1.stk with extra := nextExtraView' args1, nodes := nodes1' }
    (stk1'.extra.send.isSome = true →
      SendSealedInValidCertificate epcertx' args.ca.pcall0 stk'
        stk1'.extra.send.get!.1 args.ca.codec args.view) := by
  intro nodes' nodes1' stk' stk1' hs1
  have hl1 := hloc1
  rw [← h1, hloc] at hl1
  injection hl1 with e1 e2 e3
  subst e1 e2 e3
  have hv := h14.2.2.2.2.1
  have hpriv := mvf2_extra_priv args
  rcases mvf2_send_cases args1 dest ctx l (h1 ▸ hloc) h11 h12 hs1 with
    ⟨hso, he⟩ | ⟨hn, ⟨val, pay, oc, hi, he⟩ | ⟨hu, he⟩⟩
  · obtain ⟨vp, hsealed⟩ := h5.2.2.1 hso
    refine ⟨vp, ?_⟩
    simp only [stk1', he]
    exact mvf2_sealed_transport _ _ _ _ _ _ _ _ _ hv h16 hpriv hsealed
  · rw [← h2, ← h1] at hi
    have hns := mvf2_interrupt_send args.ca.qy args.view ctx val pay oc hi
    have hs :=
      (mvf2_sealed_from_sendable args.ca.pcall0 args.ca.crypto args.ca.codec
      args.stk dest _ _
      epcertx args.view _ _ val oc pay h14 h7 h8 h17 h3.2.2.2.2.1 h3.1 hns).1
    refine ⟨pay, ?_⟩
    simp only [stk1', he, Option.get!_some]
    exact mvf2_sealed_transport _ _ _ _ _ _ _ _ _ hv h16 hpriv hs
  · rw [← h2, ← h1] at hu he
    simp only [MultiviewImplementation.preprepareContext] at hu he
    have hs :=
      mvf2_sealed_from_unseal args.ca.pcall0 args.ca.crypto args.ca.codec
      args.stk dest _ args.ca.qy epcertx args.view ctx.unseal_ _ h14 h17 h3.1 hu
    refine ⟨(args.ca.tr.abs (args.view + 1)).msend.get!, ?_⟩
    simp only [stk1', he, Option.get!_some]
    exact mvf2_sealed_transport _ _ _ _ _ _ _ _ _ hv h16 hpriv hs

theorem sendValidationInvar_next {P M Nonce : Type}
    (args args1 : NextArgs' P M Nonce) (epcertx epcertx1 epcertx' :
      ValueCertificate → Option ViewValue)
    (h1 : args.ca = args1.ca) (h2 : args.view+1 = args1.view)
    (h3 : args.stk.nodes.length = args1.stk.nodes.length)
    (h4 : ViewStateInvar1 epcertx args.ca.pcall0 args.stk
        args.ca.codec args.view)
    (h5 : ViewStateInvar1 epcertx1 args.ca.pcall0 args1.stk
        args.ca.codec (args.view+1))
    (h6 : ViewStateInvar2 epcertx args.ca.pcall0 args.stk args1.stk
        args.ca.codec args.view) (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.ca.tr.base = .local_ dest ctx l)
    (h8 : dest < args.stk.nodes.length)
    (h9 : args.stk.nodes[dest]!.isSome = true)
    (h10 : args.node = args.stk.nodes[dest]!.get!)
    (dest1 : Nat) (ctx1 : MultiviewAPI.Context)
    (l1 : EnumeratedNetwork.LocalTransition Nonce)
    (hloc1 : args1.ca.tr.base = .local_ dest1 ctx1 l1)
    (h12 : dest1 < args1.stk.nodes.length)
    (h13 : args1.stk.nodes[dest1]!.isSome = true)
    (h14 : args1.node = args1.stk.nodes[dest1]!.get!)
    (h15 : epcertx = epcertx' ∨
      AbstractView.CheckEarlierPrepareCertificateMonotonic epcertx epcertx')
    (h16 :
      let eccheck := MultiviewImplementation.checkEarlierPrepareCertificateImpl
        args.ca.qy args.view
      AbstractView.CheckPrepareCertificateLocalizes eccheck epcertx)
    (h17 :
      let evt := EnumeratedNetwork.transitionEvent args.ca.crypto args.ca.tr.base
      let evtv := JoinProgram.eventFor args.view args.ca.codec.dec evt
      let vcodec := JoinProgram.codecAt args.ca.codec args.view
      AbstractView.QueryValidHelper (args.ca.pcall0 vcodec) args.ca.crypto
        vcodec args.stk dest evtv (args.ca.qy.fn args.view))
    (h18 :
      let evt := EnumeratedNetwork.transitionEvent args1.ca.crypto args1.ca.tr.base
      let evtv := JoinProgram.eventFor args1.view args1.ca.codec.dec evt
      let vcodec := JoinProgram.codecAt args1.ca.codec args1.view
      AbstractView.QueryValidHelper (args1.ca.pcall0 vcodec) args1.ca.crypto
        vcodec args1.stk dest1 evtv (args1.ca.qy.fn args1.view))
    (h19 :
      let nodes1' := args1.stk.nodes.set dest1 (some (nextNodeView' args1))
      let stk1' :=
        { args1.stk with extra := nextExtraView' args1, nodes := nodes1' }
      stk1'.extra.send.isSome = true ∧ stk1'.extra.send.get!.2.isSome = true) :
    let nodes' := args.stk.nodes.set dest (some (nextNodeView' args))
    let nodes1' := args1.stk.nodes.set dest1 (some (nextNodeView' args1))
    let stk' := { args.stk with extra := nextExtraView' args, nodes := nodes' }
    let stk1' :=
      { args1.stk with extra := nextExtraView' args1, nodes := nodes1' }
    SendValidationInvar epcertx' args.ca.pcall0 stk' args.ca.codec args.view
      stk1'.extra.send.get!.1 stk1'.extra.send.get!.2.get! := by
  intro nodes' nodes1' stk' stk1'
  have hl1 := hloc1
  rw [← h1, hloc] at hl1
  injection hl1 with e1 e2 e3
  subst e1 e2 e3
  have hv := h17.2.2.2.2.1
  have hpriv := mvf2_extra_priv args
  have hmono : AbstractView.CheckEarlierPrepareCertificateMonotonic
      epcertx epcertx' := by
    rcases h15 with rfl | h
    · intro _ _; rfl
    · exact h
  have hparams : stk'.extra.params = args.stk.extra.params :=
      mvf2_extra_params args
  rcases mvf2_send_cases args1 dest ctx l (h1 ▸ hloc) h12 h13 h19.1 with
    ⟨hso, he⟩ | ⟨hn, ⟨val, pay, oc, hi, he⟩ | ⟨hu, he⟩⟩
  · have h19' := h19
    simp only [stk1', he] at h19' ⊢
    exact mvf2_svi_transport _ _ _ _ _ _ _ _ _ hv hmono hpriv hparams
        (h6.2.2.2.1 h19')
  · rw [← h2, ← h1] at hi
    have hns := mvf2_interrupt_send args.ca.qy args.view ctx val pay oc hi
    have hs :=
      (mvf2_sealed_from_sendable args.ca.pcall0 args.ca.crypto args.ca.codec
      args.stk dest _ _
      epcertx args.view _ _ val oc pay h17 h8 h9 h16 h4.2.2.2.2.1 h4.1 hns).2
    simp only [stk1', he, Option.get!_some]
    exact mvf2_svi_transport _ _ _ _ _ _ _ _ _ hv hmono hpriv hparams hs
  · have h19' := h19.2
    simp only [he, Option.get!_some] at h19'
    simp at h19'

theorem sendFresh_monotonic {P M Nonce : Type} (args : NextArgs' P M Nonce)
    (ocert : Option ValueCertificate) (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.ca.tr.base = .local_ dest ctx l)
    (h2 : dest < args.stk.nodes.length)
    (h3 : args.stk.nodes[dest]!.isSome = true)
    (h4 : args.stk.nodes[dest]!.get! = args.node) :
    let nodes' := args.stk.nodes.set dest (some (nextNodeView' args))
    let fpart := AbstractView.sendFreshPartition args.stk.nodes ocert
    let fpart' := AbstractView.sendFreshPartition nodes' ocert
    Partition.sub_ fpart fpart' = true := by
  intro nodes' fpart fpart'
  rw [Partition.sub_iff]
  refine ⟨by simp [fpart, fpart', nodes', AbstractView.sendFreshPartition], ?_⟩
  intro i hi hi' hf
  simp only [fpart, fpart', AbstractView.sendFreshPartition,
    Dafny.Seq.getElem_gen,
    Fin.getElem_fin, Bool.and_eq_true, decide_eq_true_eq] at hf ⊢
  by_cases hd : i = dest
  · subst hd
    simp only [nodes', List.getElem_set_self, Option.isSome_some,
        Option.get!_some, true_and]
    rw [getElem!_pos _ i h2] at h4
    rcases hn : args.stk.nodes[i] with _ | n
    · simp [hn] at hf
    · rw [hn] at h4 hf
      simp only [Option.get!_some] at h4 hf
      subst h4
      obtain ⟨k1, k2⟩ := mvf1_nextNodeView_vcsent args hf.1.2
      exact ⟨k1, by rw [k2]; exact hf.2⟩
  · simp only [nodes']
    rw [List.getElem_set_ne (Ne.symm hd)]
    exact hf

theorem mv_nextExtraView'_params {P M Nonce : Type} (a : NextArgs' P M Nonce) :
    (nextExtraView' a).params = a.stk.extra.params := by
  unfold nextExtraView' AbstractView.nextExtra
  have hshape : (∃ g, baseV' a.ca.crypto a.ca.codec a.ca.tr.base a.ca.qy
      a.view = .global g) ∨
      ∃ d c l, baseV' a.ca.crypto a.ca.codec a.ca.tr.base a.ca.qy a.view =
        .local_ d c l := by
    rcases baseV' a.ca.crypto a.ca.codec a.ca.tr.base a.ca.qy
        a.view with g | ⟨d, c, l⟩
    · exact .inl ⟨g, rfl⟩
    · exact .inr ⟨d, c, l, rfl⟩
  rcases hshape with ⟨g, hb⟩ | ⟨d, c, l, hb⟩ <;> simp only [hb] <;> split <;> (try split_ifs) <;>
    rfl

theorem mv_baseV_shape {P M Nonce : Type} (a : NextArgs' P M Nonce) :
    (∃ g, baseV' a.ca.crypto a.ca.codec a.ca.tr.base a.ca.qy
        a.view = .global g) ∨
    ∃ d c l, baseV' a.ca.crypto a.ca.codec a.ca.tr.base a.ca.qy a.view =
      .local_ d c l := by
  rcases baseV' a.ca.crypto a.ca.codec a.ca.tr.base a.ca.qy
      a.view with g | ⟨d, c, l⟩
  · exact .inl ⟨g, rfl⟩
  · exact .inr ⟨d, c, l, rfl⟩

theorem mv_nextExtraView'_send_some {P M Nonce : Type} (a : NextArgs' P M Nonce)
    (h : a.stk.extra.send.isSome = true) : (nextExtraView' a).send.isSome =
      true := by
  unfold nextExtraView'
  split
  · dsimp only
    split_ifs
    · rcases mv_baseV_shape a with ⟨g, hb⟩ | ⟨d, c, l, hb⟩
      · simp only [hb, AbstractView.nextExtra]; exact h
      · simp only [hb, AbstractView.nextExtra]
        split_ifs
        · simp only [AbstractView.nextSend, AbstractView.proxy_old]
          simp only [h, ite_true]
        · exact h
    · exact h
  · exact h

theorem mv_nextNodeLocal_nvrecv {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (tr : AbstractView.Transition Private Nonce)
    (h : (AbstractView.nextNodeLocal pcall crypto codec st tr).nvrecv = true)
    (h0 : ¬ st.node.nvrecv = true) :
    ∃ d c cr src msg ps, tr.base = .local_ d c (.message cr src msg ps) ∧
      AbstractView.NewViewReceiveTransitionOk codec pcall st d
        (EnumeratedNetwork.transitionEvent crypto tr.base) c.pp.unseal_
          c.checkEarlierPrepareCertificate := by
  revert h
  rcases tr with ⟨base, abs⟩
  unfold AbstractView.nextNodeLocal
  generalize AbstractView.nextNodeViewProof pcall crypto codec st _ = vproof
  rcases base with g | ⟨d, c, l⟩
  · simp only [AbstractView.TimeoutOk, false_and, ↓reduceIte]
    intro h; exact absurd h h0
  · rcases l with _ | t | ⟨cr, src, msg, ps⟩
    · simp only [AbstractView.TimeoutOk, EnumeratedNetwork.transitionEvent,
        AbstractView.CommitReceiveTransitionOk, false_and, ↓reduceIte]
      intro h; exact absurd h h0
    · simp only [AbstractView.TimeoutOk, EnumeratedNetwork.transitionEvent,
        AbstractView.CommitReceiveTransitionOk, false_and, ↓reduceIte,
        apply_ite AbstractView.Node.nvrecv, ite_self]
      intro h; exact absurd h h0
    · simp only [AbstractView.TimeoutOk, EnumeratedNetwork.transitionEvent,
        ↓reduceIte, true_and, apply_ite AbstractView.Node.nvrecv, ite_self]
      intro h
      split_ifs at h
      all_goals first
        | exact absurd h h0
        | (simp only [Bool.or_eq_true] at h
           rcases h with h | h
           · exact absurd h h0
           · exact ⟨d, c, cr, src, msg, ps, rfl, of_decide_eq_true h⟩)

theorem mv_baseV_message {M Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (q : Query)
    (d : Nat) (trctx : MultiviewAPI.Context) (cr : Time) (src : NodeID)
    (msg : Runtime.Message) (ps : List (Runtime.Message × Nonce))
    (k : View) (d' : Nat) (c : ViewAPI.Context) (cr' : Time) (src' : NodeID)
    (msg' : Runtime.Message) (ps' : List (Runtime.Message × Nonce))
    (h : baseV' crypto codec (.local_ d trctx (.message cr src msg ps)) q k =
      .local_ d' c (.message cr' src' msg' ps')) :
    (∃ m, codec.dec msg = some (k, m)) ∧ d' = d ∧ cr' = cr ∧ src' = src ∧
      msg' = msg ∧ ps' = ps ∧
      c = (MultiviewImplementation.context codec (EnumeratedNetwork.transitionEvent crypto
            (.local_ d trctx (.message cr src msg ps))) q trctx).kctx k := by
  unfold baseV' at h
  simp only [JoinNetwork.baseTransitionAt] at h
  split at h
  next kmsg hd =>
    split_ifs at h with hk
    · injection h with e1 e2 e3
      injection e3 with e4 e5 e6 e7
      exact ⟨⟨kmsg.2, by rw [hd, ← hk]⟩, e1.symm, e4.symm, e5.symm, e6.symm,
          e7.symm, e2.symm⟩
    all_goals cases h
  · split_ifs at h <;> cases h

theorem mv_baseV_next {M Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (q : Query)
    (d : Nat) (trctx : MultiviewAPI.Context) (cr : Time) (src : NodeID)
    (msg : Runtime.Message) (ps : List (Runtime.Message × Nonce))
    (k : View) (m : M) (hd : codec.dec msg = some (k, m)) :
    baseV' crypto codec (.local_ d trctx (.message cr src msg ps)) q (k+1) =
      .local_ d ((MultiviewImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto
          (.local_ d trctx (.message cr src msg ps))) q trctx).kctx
          (k+1)) .interrupt := by
  unfold baseV'
  simp only [JoinNetwork.baseTransitionAt, hd]
  have hk : ¬ k = k + 1 := by unfold View; omega
  simp only [hk, ↓reduceIte]
  have hc : (MultiviewImplementation.context codec
      (EnumeratedNetwork.transitionEvent crypto
          (.local_ d trctx (.message cr src msg ps))) q trctx).iter =
      [k, k+1] := by
    simp only [MultiviewImplementation.context, EnumeratedNetwork.transitionEvent, hd]
  rw [hc]
  have hl : [k, k+1].length = (JoinProgram.setOf_ [k, k+1]).card := by
    simp [JoinProgram.setOf_, Dafny.Seq.set_]
  simp [hl]

theorem mv_nextExtraView'_send_interrupt {P M Nonce : Type}
    (a : NextArgs' P M Nonce)
    (d : Nat) (trctx : MultiviewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hctx : a.ca.tr.base = .local_ d trctx l) (c : ViewAPI.Context)
    (hb : baseV' a.ca.crypto a.ca.codec a.ca.tr.base a.ca.qy a.view =
        .local_ d c .interrupt)
    (hd : d < a.stk.nodes.length) (hs : a.stk.nodes[d]!.isSome = true)
    (hsend : a.stk.extra.send = none)
    (hlead : d = AbstractView.leader a.stk.extra.params a.stk.nodes.length)
    (val : ViewValue) (pay : ViewProof) (oc : Option ValueCertificate)
    (hint : c.pp.interrupt () = .send val pay oc) :
    (nextExtraView' a).send.isSome = true := by
  unfold nextExtraView'
  simp only [hb]
  simp only [hctx, hd, hs, and_self, ite_true]
  simp only [AbstractView.nextExtra]
  have hv :
      (AbstractView.proxy (a.ca.pcall0 (JoinProgram.codecAt a.ca.codec a.view))
      a.ca.crypto a.stk a.node).node.vproof.isNone = true →
      (AbstractView.nextNodeViewProof
        (a.ca.pcall0 (JoinProgram.codecAt a.ca.codec a.view))
        a.ca.crypto (JoinProgram.codecAt a.ca.codec a.view)
        (AbstractView.proxy
          (a.ca.pcall0 (JoinProgram.codecAt a.ca.codec a.view)) a.ca.crypto
          a.stk a.node)
        ({ base := .local_ d c .interrupt, abs := a.ca.tr.abs a.view } :
            AbstractView.Transition P Nonce)).isSome = true := by
    intro hn
    unfold AbstractView.nextNodeViewProof
    have hn' : ¬ (AbstractView.proxy
        (a.ca.pcall0 (JoinProgram.codecAt a.ca.codec a.view))
        a.ca.crypto a.stk a.node).node.vproof.isSome = true := by
      simpa [Option.isNone_iff_eq_none] using hn
    simp only [hn', ↓reduceIte]
    have hw : AbstractView.InterruptWakeTransitionOk
        (AbstractView.proxy
          (a.ca.pcall0 (JoinProgram.codecAt a.ca.codec a.view)) a.ca.crypto
          a.stk a.node)
            ({ base := .local_ d c .interrupt, abs := a.ca.tr.abs a.view } :
              AbstractView.Transition P Nonce) := by
      simp only [AbstractView.InterruptWakeTransitionOk,
          AbstractView.proxy_old, hint]
      exact ⟨hd, hn, trivial⟩
    simp only [hw, ite_true, hint]
    simp
  simp only [eq_true hv, ite_true]
  have hh : AbstractView.HonestSendTransitionOk
      (AbstractView.proxy (a.ca.pcall0 (JoinProgram.codecAt a.ca.codec a.view))
        a.ca.crypto a.stk a.node)
      ({ base := .local_ d c .interrupt, abs := a.ca.tr.abs a.view } :
        AbstractView.Transition P Nonce) := by
    simp only [AbstractView.HonestSendTransitionOk,
        AbstractView.proxy_old, hint, hsend]
    refine ⟨hlead, ?_, rfl, trivial⟩
    rw [← hlead]
    rw [getElem!_pos _ d hd] at hs
    simp [hd, hs]
  unfold AbstractView.nextSend
  simp only [AbstractView.proxy_old, hsend, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte] at hh ⊢
  simp only [hh, ite_true, hint, Option.isSome_some]

theorem mv_nextNodeLocal_time {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (tr : AbstractView.Transition Private Nonce)
    (d : Nat) (c : ViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l) :
    (AbstractView.nextNodeLocal pcall crypto codec st tr).time =
      match l with
      | .timeout t => if st.node.time < t ∧ t ≤ st.time then
          (if t > st.node.time then t else st.node.time) else st.node.time
      | _ => st.node.time := by
  rcases tr with ⟨base, abs⟩
  simp only at hb; subst hb
  unfold AbstractView.nextNodeLocal
  generalize AbstractView.nextNodeViewProof pcall crypto codec st _ = vp
  rcases l with _ | t | ⟨cr, src, msg, ps⟩
  · simp only [AbstractView.TimeoutOk, EnumeratedNetwork.transitionEvent,
      AbstractView.CommitReceiveTransitionOk, false_and, ↓reduceIte]
  · simp only [AbstractView.TimeoutOk, EnumeratedNetwork.transitionEvent,
      AbstractView.CommitReceiveTransitionOk, false_and, ↓reduceIte,
      apply_ite AbstractView.Node.time, ite_self]
  · simp only [AbstractView.TimeoutOk, EnumeratedNetwork.transitionEvent,
      ↓reduceIte, true_and, apply_ite AbstractView.Node.time, ite_self]

theorem mv_nextNodeLocal_vproof_some {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (tr : AbstractView.Transition Private Nonce)
    (h : st.node.vproof.isSome = true) :
    (AbstractView.nextNodeLocal pcall crypto codec st tr).vproof =
      st.node.vproof := by
  rw [mv_perf_nextNodeLocal_vproof]
  simp [AbstractView.nextNodeViewProof, h]

theorem mv_baseV_timeout {M Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (q : Query)
    (d : Nat) (ctx : MultiviewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (k : View) (d' : Nat) (c : ViewAPI.Context) (t : Time)
    (h : baseV' crypto codec (.local_ d ctx l) q k = .local_ d' c
        (.timeout t)) : l = .timeout t := by
  unfold baseV' at h
  rcases l with _ | t' | ⟨cr, src, msg, ps⟩
  · simp only [JoinNetwork.baseTransitionAt] at h
    split_ifs at h <;> cases h
  · simp only [JoinNetwork.baseTransitionAt] at h
    injection h with _ _ e
  · simp only [JoinNetwork.baseTransitionAt] at h
    split at h
    · split_ifs at h <;> cases h
    · split_ifs at h <;> cases h

theorem mv_nextNodeView'_time {P M Nonce : Type} (a : NextArgs' P M Nonce)
    (d : Nat) (ctx : MultiviewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : a.ca.tr.base = .local_ d ctx l) : (nextNodeView' a).time =
      match l with
      | .timeout t => if a.node.time < t ∧ t ≤ a.stk.time then
          (if t > a.node.time then t else a.node.time) else a.node.time
      | _ => a.node.time := by
  unfold nextNodeView'
  dsimp only
  rcases mv_baseV_shape a with ⟨g, hb⟩ | ⟨d', c, l', hb⟩
  · simp only [hb, AbstractView.proxy_old]
    rcases l with _ | t | _
    · rfl
    · rw [hloc] at hb; simp [baseV', JoinNetwork.baseTransitionAt] at hb
    · rfl
  · simp only [hb]
    rw [mv_nextNodeLocal_time _ _ _ _ _ d' c l' rfl]
    simp only [AbstractView.proxy_old]
    rcases l' with _ | t' | _
    · rcases l with _ | t | _
      · rfl
      · rw [hloc] at hb; simp [baseV', JoinNetwork.baseTransitionAt] at hb
      · rfl
    · rw [hloc] at hb
      have := mv_baseV_timeout _ _ _ _ _ _ _ _ _ _ hb
      subst this
      rfl
    · rcases l with _ | t | _
      · rfl
      · rw [hloc] at hb; simp [baseV', JoinNetwork.baseTransitionAt] at hb
      · rfl

theorem mv_nextNodeView'_vproof_interrupt {P M Nonce : Type}
    (a : NextArgs' P M Nonce) (d : Nat) (c : ViewAPI.Context)
    (hb : baseV' a.ca.crypto a.ca.codec a.ca.tr.base a.ca.qy a.view =
        .local_ d c .interrupt) (hd : d < a.stk.nodes.length)
    (val : ViewValue) (pay : ViewProof) (oc : Option ValueCertificate)
    (hint : c.pp.interrupt () = .send val pay oc) :
    (nextNodeView' a).vproof.isSome = true := by
  unfold nextNodeView'
  simp only [hb]
  by_cases hs : a.node.vproof.isSome = true
  · rw [mv_nextNodeLocal_vproof_some _ _ _ _ _
        (by simpa [AbstractView.proxy_old] using hs)]
    simpa [AbstractView.proxy_old] using hs
  · unfold AbstractView.nextNodeLocal
    simp only [EnumeratedNetwork.transitionEvent, AbstractView.CommitReceiveTransitionOk,
      false_and, ↓reduceIte, AbstractView.TimeoutOk]
    unfold AbstractView.nextNodeViewProof
    have hs' : ¬ (AbstractView.proxy
        (a.ca.pcall0 (JoinProgram.codecAt a.ca.codec a.view))
        a.ca.crypto a.stk a.node).node.vproof.isSome = true := by
      simpa [AbstractView.proxy_old] using hs
    have hw : AbstractView.InterruptWakeTransitionOk
        (AbstractView.proxy
          (a.ca.pcall0 (JoinProgram.codecAt a.ca.codec a.view)) a.ca.crypto
          a.stk a.node)
        ({ base := .local_ d c .interrupt, abs := a.ca.tr.abs a.view } :
          AbstractView.Transition P Nonce) := by
      simp only [AbstractView.InterruptWakeTransitionOk,
          AbstractView.proxy_old, hint]
      refine ⟨hd, ?_, trivial⟩
      simpa [Option.isNone_iff_eq_none, Option.isSome_iff_ne_none] using hs
    simp only [hs', ↓reduceIte, hw, hint,
        Bool.false_eq_true, Option.isSome_some]

theorem mv_nvrecv_interrupt {P M Nonce : Type}
    (args args1 : NextArgs' P M Nonce)
    (h1 : args.ca = args1.ca) (h2 : args.view + 1 = args1.view)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.ca.tr.base = .local_ dest ctx l)
    (h8 : dest < args.stk.nodes.length)
    (h9 : args.stk.nodes[dest]!.isSome = true)
    (h10 : args.node = args.stk.nodes[dest]!.get!) (epcertx : ValueCertificate →
        Option ViewValue) (h18 :
      let evt := EnumeratedNetwork.transitionEvent args.ca.crypto args.ca.tr.base
      let evtv := JoinProgram.eventFor args.view args.ca.codec.dec evt
      let vcodec := JoinProgram.codecAt args.ca.codec args.view
      AbstractView.QueryValidHelper (args.ca.pcall0 vcodec) args.ca.crypto
        vcodec args.stk dest evtv (args.ca.qy.fn args.view))
    (hnv : (nextNodeView' args).nvrecv = true)
    (hold : ¬ args.node.nvrecv = true) :
    ∃ c val pay oc, baseV' args1.ca.crypto args1.ca.codec args1.ca.tr.base
        args1.ca.qy args1.view = .local_ dest c .interrupt ∧
      c.pp.interrupt () = .send val pay oc := by
  unfold nextNodeView' at hnv
  rcases mv_baseV_shape args with ⟨g, hb⟩ | ⟨d, c, l', hb⟩
  · simp only [hb] at hnv; exact absurd hnv hold
  · simp only [hb] at hnv
    obtain ⟨d2, c2, cr, src, msg, ps, hb2, hnew⟩ :=
      mv_nextNodeLocal_nvrecv _ _ _ _ _ hnv hold
    simp only at hb2
    injection hb2 with e1 e2 e3
    subst e1 e2 e3
    have hb' := hb
    rw [hloc] at hb'
    rcases l with _ | t | ⟨cr0, src0, msg0, ps0⟩
    · simp only [baseV', JoinNetwork.baseTransitionAt] at hb'
      split_ifs at hb' <;> cases hb'
    · simp only [baseV', JoinNetwork.baseTransitionAt] at hb'
      cases hb'
    · obtain ⟨⟨m, hdec⟩, ed, ecr, esrc, emsg, eps, ec⟩ :=
          mv_baseV_message (h := hb')
      subst ed ecr esrc emsg eps
      rw [mv_impl_context_at] at ec
      subst ec
      have hq := (h18.1 _ (honestNode_iff_get!.2 ⟨h8, h9, rfl⟩)).2.2.2
        (MultiviewImplementation.checkEarlierPrepareCertificateImpl
            args.ca.qy args.view)
        (MultiviewImplementation.unsealImpl args.ca.qy args.view ctx.unseal_)
        epcertx
      have hevt : JoinProgram.eventFor args.view args.ca.codec.dec
          (EnumeratedNetwork.transitionEvent args.ca.crypto args.ca.tr.base) =
          EnumeratedNetwork.transitionEvent args.ca.crypto
            (EnumeratedNetwork.Transition.local_ d
              ({ pp := MultiviewImplementation.preprepareContext
                  args.ca.qy args.view ctx,
                 checkEarlierPrepareCertificate :=
                   MultiviewImplementation.checkEarlierPrepareCertificateImpl
                     args.ca.qy args.view } : ViewAPI.Context)
              (.message cr src msg ps)) := by
        rw [hloc]
        simp only [EnumeratedNetwork.transitionEvent, JoinProgram.eventFor,
            hdec, ite_true]
      rw [hevt] at hq
      have hns := hq.1.2 (by rw [← h10]; exact hnew)
      have hb1 := mv_baseV_next args.ca.crypto args.ca.codec args.ca.qy d
        ctx cr src msg ps args.view m hdec
      rw [← hloc, h2, h1] at hb1
      rw [mv_impl_context_at] at hb1
      generalize hns' : (args.ca.qy.fn args.view).checkSendableNewViewMessage
        (MultiviewImplementation.checkEarlierPrepareCertificateImpl
            args.ca.qy args.view)
        (ViewAPI.checkViewProof
          (MultiviewImplementation.unsealImpl args.ca.qy args.view ctx.unseal_))
            () = ns at hns
      obtain ⟨⟨val, oc, pay⟩, rfl⟩ := Option.isSome_iff_exists.mp hns
      refine ⟨_, val, pay, oc, hb1, ?_⟩
      simp only [MultiviewImplementation.preprepareContext,
        MultiviewImplementation.interruptImpl, ← h2, ← h1]
      have hv1 : ¬ (args.view + 1 = 0) := by unfold View; omega
      simp only [hv1, ↓reduceIte, Nat.add_sub_cancel,
        MultiviewImplementation.checkViewProofImpl,
        hns', Option.isSome_some, Option.get!_some]

theorem mv_nextNodeView'_vproof_some {P M Nonce : Type}
    (a : NextArgs' P M Nonce)
    (h : a.node.vproof.isSome = true) : (nextNodeView' a).vproof.isSome =
      true := by
  unfold nextNodeView'
  dsimp only
  split
  · rw [mv_nextNodeLocal_vproof_some _ _ _ _ _
        (by simpa [AbstractView.proxy_old] using h)]
    simpa [AbstractView.proxy_old] using h
  · simpa [AbstractView.proxy_old] using h

theorem mvf3_node_local_timeout_vproof {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (tr : AbstractView.Transition Private Nonce)
    (d : Nat) (c : ViewAPI.Context) (t : Time)
    (hb : tr.base = .local_ d c (.timeout t)) :
    (AbstractView.nextNodeLocal pcall crypto codec st tr).vproof =
      st.node.vproof := by
  rw [mv_perf_nextNodeLocal_vproof,
      mv_perf_nextNodeViewProof_timeout pcall crypto codec st tr d c t hb]

theorem mvf3_seqHonest_set (nodes : List (Option AbstractView.Node))
    (dest : Nat) (n' : AbstractView.Node) (h3 : dest < nodes.length)
    (h4 : nodes[dest]!.isSome = true) :
    AbstractView.seqHonest (nodes.set dest (some n')) =
      AbstractView.seqHonest nodes := by
  apply List.ext_getElem
  · simp [AbstractView.seqHonest, EnumeratedNetwork.honestNodes]
  · intro i h1 h2
    simp only [AbstractView.seqHonest, EnumeratedNetwork.honestNodes, List.getElem_map]
    by_cases he : i = dest
    · subst he
      rw [getElem!_pos nodes i h3] at h4
      simp [h4]
    · rw [List.getElem_set_ne (Ne.symm he)]

theorem mvf3_fresh_next {P M Nonce : Type} (args : NextArgs' P M Nonce)
    (p : Option ValueCertificate) (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.ca.tr.base = .local_ dest ctx l)
    (h2 : dest < args.stk.nodes.length)
    (h3 : args.stk.nodes[dest]!.isSome = true)
    (h4 : args.node = args.stk.nodes[dest]!.get!)
    (h : AbstractView.NodesSendsFresh args.stk.nodes p) :
    AbstractView.NodesSendsFresh
      (args.stk.nodes.set dest (some (nextNodeView' args))) p := by
  unfold AbstractView.NodesSendsFresh at h ⊢
  rw [mvf3_seqHonest_set _ _ _ h2 h3]
  exact Quorum.majority_monotonic _ _ _ (Partition.less_eq _ _
    (sendFresh_monotonic args p dest ctx l hloc h2 h3 h4.symm)) h

theorem mvf3_majoritySent_next {P M Nonce : Type} (args : NextArgs' P M Nonce)
    (dest : Nat) (h2 : dest < args.stk.nodes.length)
    (h3 : args.stk.nodes[dest]!.isSome = true)
    (h4 : args.node = args.stk.nodes[dest]!.get!)
    (h : AbstractView.MajoritySent args.stk.nodes) : AbstractView.MajoritySent
      (args.stk.nodes.set dest (some (nextNodeView' args))) :=
  mvf1_majoritySent_mono _ dest _ h2 h3
    (fun hv => (mvf1_nextNodeView_vcsent args (by rw [h4]; exact hv)).1) h

theorem mvf3_majority_of_fresh (nodes : List (Option AbstractView.Node))
    (p : Option ValueCertificate) (h : AbstractView.NodesSendsFresh nodes p) :
      AbstractView.MajoritySent nodes := by
  unfold AbstractView.NodesSendsFresh at h
  unfold AbstractView.MajoritySent
  refine Quorum.majority_monotonic _ _ _ (Partition.less_eq _ _ ?_) h
  rw [Partition.sub_iff]
  refine ⟨by simp [AbstractView.sendFreshPartition, AbstractView.nodesSent],
              fun i hi hi' hf => ?_⟩
  simp only [AbstractView.sendFreshPartition, AbstractView.nodesSent,
    Dafny.Seq.getElem_gen,
    Fin.getElem_fin, Bool.and_eq_true, decide_eq_true_eq] at hf ⊢
  exact ⟨hf.1.1, hf.1.2⟩

theorem mvf3_node_view'_vproof_keep {P M Nonce : Type} (a : NextArgs' P M Nonce)
    (h : a.node.vproof.isSome = true) : (nextNodeView' a).vproof =
      a.node.vproof := by
  unfold nextNodeView'
  dsimp only
  split
  · rw [mv_nextNodeLocal_vproof_some _ _ _ _ _
        (by simpa [AbstractView.proxy_old] using h)]
    rfl
  · rfl

theorem mvf3_nodes1_vproof {P M Nonce : Type} (args1 : NextArgs' P M Nonce)
    (dest1 id : Nat) (h11 : dest1 < args1.stk.nodes.length)
    (h13 : args1.node = args1.stk.nodes[dest1]!.get!)
    (hid : id < args1.stk.nodes.length)
    (h21 : args1.stk.nodes[id]!.get!.vproof.isSome = true) :
    ((args1.stk.nodes.set dest1 (some (nextNodeView' args1)))[id]!).get!.vproof
      = args1.stk.nodes[id]!.get!.vproof := by
  by_cases he : id = dest1
  · subst he
    rw [getElem!_pos _ id (by simpa using hid), List.getElem_set_self,
        Option.get!_some]
    rw [mvf3_node_view'_vproof_keep args1 (by rw [h13]; exact h21), h13]
  · rw
      [getElem!_pos _ id (by simpa using hid), List.getElem_set_ne (Ne.symm he),
      getElem!_pos _ id hid]

theorem mvf3_node_local_vproof_eq {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (tr : AbstractView.Transition Private Nonce)
    (d : Nat) (c : ViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l) (hl : ∀ t, l ≠ .timeout t) :
    (AbstractView.nextNodeLocal pcall crypto codec st tr).vproof =
      AbstractView.nextNodeViewProof pcall crypto codec st tr :=
  mv_perf_nextNodeLocal_vproof pcall crypto codec st tr

theorem mvf3_viewProof_cases {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (tr : AbstractView.Transition Private Nonce)
    (d : Nat) (c : ViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l) (hn : st.node.vproof = none)
    (hs : (AbstractView.nextNodeViewProof pcall crypto codec st tr).isSome =
        true) : (∃ val pay oc, c.pp.interrupt () = .send val pay oc ∧
      AbstractView.nextNodeViewProof pcall crypto codec st tr =
        some (pay, val, oc)) ∨ (∃ vp, (c.pp.unseal_ vp ()).isSome = true ∧
      AbstractView.nextNodeViewProof pcall crypto codec st tr = some
          (vp, (c.pp.unseal_ vp ()).get!.1, (c.pp.unseal_ vp ()).get!.2)) := by
  revert hs
  unfold AbstractView.nextNodeViewProof
  simp only [hn, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hb]
  split_ifs with h1 h2 h3 h4
  · intro hs; simp at hs
  · rcases hi : c.pp.interrupt () with ⟨val, pay, oc⟩ | _
    · intro _; exact .inl ⟨val, pay, oc, rfl, rfl⟩
    · intro hs; simp at hs
  · generalize hev :
        EnumeratedNetwork.transitionEvent crypto (EnumeratedNetwork.Transition.local_ d c l) =
        evt at h3 ⊢
    rcases evt with _ | _ | ⟨msg, sigs⟩
    · simp [AbstractView.CheckViewProof] at h3
    · simp [AbstractView.CheckViewProof] at h3
    · intro _
      simp only [AbstractView.CheckViewProof, hn, Option.isNone_none,
          true_implies] at h3
      exact .inr ⟨_, h3.2, rfl⟩
  · intro _
    exact .inr ⟨_, h4.2.2, by simp⟩
  · intro hs; simp at hs
  · intro hs; simp at hs

theorem mvf3_freshFrom_unseal {P M Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (stk : AbstractView.State P) (dest : Nat) (evt : Event) (qy : Query)
    (epcertx : ValueCertificate → Option ViewValue)
    (view : View) (u : MultiviewAPI.UnsealQ)
    (vp : ViewProof) (hq : AbstractView.QueryValidHelper
      (pcall0 (JoinProgram.codecAt codec view)) crypto
      (JoinProgram.codecAt codec view) stk dest evt (qy.fn view))
    (hloc : AbstractView.CheckPrepareCertificateLocalizes
      (MultiviewImplementation.checkEarlierPrepareCertificateImpl qy view)
        epcertx) (hpv : stk.extra.params.view = view)
    (hs : (MultiviewImplementation.unsealImpl qy (view+1) u vp ()).isSome =
        true) : AbstractView.NodesSendsFresh stk.nodes
      (MultiviewImplementation.unsealImpl qy (view+1) u vp ()).get!.2 := by
  have hl := mvf2_composite_loc (pcall0 (JoinProgram.codecAt codec view))
    stk.extra.priv qy epcertx view hq.2.2.2.1 hloc
  have hla := hq.2.1.1 epcertx
    (MultiviewImplementation.checkEarlierPrepareCertificateImpl qy (view+1)) vp
  simp only [hpv] at hla
  have hsec := hq.2.1.2 vp (AbstractView.privateCertificateValue
    (pcall0 (JoinProgram.codecAt codec view)).pcertx epcertx
      stk.extra.priv view)
  have hv1 : ¬ (view + 1 = 0) := by unfold View; omega
  simp only [MultiviewImplementation.unsealImpl, hv1, ↓reduceIte,
    MultiviewImplementation.unsealImplNonzero,
      MultiviewImplementation.unsealImplHelper,
    MultiviewImplementation.unsealHelper2, Nat.add_sub_cancel] at hs ⊢
  obtain ⟨hiff, hpc⟩ := hla hl
  generalize (qy.fn view).checkReceivedNewViewMessage
    (MultiviewImplementation.checkEarlierPrepareCertificateImpl qy (view + 1))
      vp () = r
    at hs hiff hpc ⊢
  generalize (pcall0 (JoinProgram.codecAt codec view)).vcertx stk.extra.priv
    (AbstractView.privateCertificateValue
      (pcall0 (JoinProgram.codecAt codec view)).pcertx epcertx
      stk.extra.priv view) vp = pc at hiff hpc hsec ⊢
  rcases r with _ | ⟨_ | ⟨val, c⟩⟩
  · simp at hs
  · rcases pc with _ | ⟨_ | c'⟩
    · simp at hiff
    · simpa using hsec rfl
    · simp at hpc
  · rcases pc with _ | ⟨_ | c'⟩
    · simp at hiff
    · simp at hpc
    · simp only [Option.get!_some, Option.isSome_some,
        Option.isNone_some, true_implies,
        Bool.false_eq_true, false_implies, true_and] at hpc
      obtain ⟨hc, -⟩ := hpc
      subst hc
      simpa using hsec rfl

theorem mvf3_freshFrom_sendable {P M Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (stk : AbstractView.State P) (dest : Nat) (evt : Event)
    (query : ViewAPI.Query) (epcertx : ValueCertificate →
        Option ViewValue) (view : View)
    (eccheck : ViewChangeVoteAPI.CheckPrepareCertificateQ)
    (unseal_ : PreprepareAPI.UnsealQ) (val : ViewValue)
    (oc : Option ValueCertificate)
    (pay : ViewProof) (hq : AbstractView.QueryValidHelper
      (pcall0 (JoinProgram.codecAt codec view)) crypto
      (JoinProgram.codecAt codec view) stk dest evt query)
    (hd : dest < stk.nodes.length) (hds : stk.nodes[dest]!.isSome = true)
    (hns : query.checkSendableNewViewMessage eccheck
      (ViewAPI.checkViewProof unseal_) () =
      some (val, oc, pay)) : AbstractView.NodesSendsFresh stk.nodes oc := by
  have hok := (hq.1 _ (honestNode_iff_get!.2 ⟨hd, hds, rfl⟩)).2.2.2 eccheck
      unseal_ epcertx
  rw [hns] at hok
  have hm := hok.2 rfl
  split at hm
  · simpa using hm.2.1
  · exact hm.elim

def Mvf3NewSendGoal {Private : Type} (st : AbstractView.StateProxy Private)
    {Nonce : Type} (l : EnumeratedNetwork.LocalTransition Nonce) (r : AbstractView.Node) :
      Prop :=
  (r.pcert.isSome = true ∨ r.vcsent = true) →
  r.vproof.isSome = true ∧
  ((if r.pcert.isSome = true then some r.pcert.get!.1 else none) =
   r.vproof.get!.2.2 ∨
   ((∃ cr src msg ps, l = .message cr src msg ps) ∧ r.pcert.isSome = true ∧
     r.pcert.get!.1.view = st.extra.params.view))

theorem mvf3_new_send {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (tr : AbstractView.Transition Private Nonce)
    (d : Nat) (c : ViewAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (hb : tr.base = .local_ d c l) (hp : st.node.pcert = none)
    (hv : st.node.vcsent = false) (hn :
      (AbstractView.nextNodeLocal pcall crypto codec st tr).pcert.isSome =
      true ∨
      (AbstractView.nextNodeLocal pcall crypto codec st tr).vcsent = true) :
    let r := AbstractView.nextNodeLocal pcall crypto codec st tr
    r.vproof.isSome = true ∧
    ((if r.pcert.isSome = true then some r.pcert.get!.1 else none) =
     r.vproof.get!.2.2 ∨
     ((∃ cr src msg ps, l = .message cr src msg ps) ∧ r.pcert.isSome = true ∧
       r.pcert.get!.1.view = st.extra.params.view)) := by
  revert hn
  rcases tr with ⟨base, abs⟩
  simp only at hb; subst hb
  unfold AbstractView.nextNodeLocal
  generalize AbstractView.nextNodeViewProof pcall crypto codec st _ = vp
  have hpn : st.node.pcert.isNone = true := by simp [hp]
  rcases l with _ | t | ⟨cr, src, msg, ps⟩
  · simp only [false_and, ↓reduceIte, AbstractView.TimeoutOk]
    by_cases hA : AbstractView.CommitReceiveTransitionOk codec pcall st d
        (EnumeratedNetwork.transitionEvent crypto (.local_ d c .interrupt)) c.pp.unseal_
    · simp [AbstractView.CommitReceiveTransitionOk, EnumeratedNetwork.transitionEvent]
          at hA
    · simp only [hA, ↓reduceIte, hp, hv]; simp
  · simp only [EnumeratedNetwork.transitionEvent, AbstractView.CommitReceiveTransitionOk,
      false_and, ↓reduceIte]
    by_cases hT : AbstractView.TimeoutOk st.node st.time
        (⟨.local_ d c (.timeout t), abs⟩ :
        AbstractView.Transition Private Nonce)
    · simp only [hT, ite_true]
      by_cases hV : st.node.vproof.isSome = true
      · simp only [hV, ite_true]
        by_cases hF : AbstractView.NodeFirstSendOk st
            (⟨.local_ d c (.timeout t), abs⟩ :
            AbstractView.Transition Private Nonce)
        · simp only [hpn, hF, and_self, ↓reduceIte]
          intro _
          refine ⟨by simp, .inl ?_⟩
          rcases st.node.vproof.get!.2.2 with _ | x <;> simp
        · simp only [hF, and_false, ↓reduceIte, hv, hp,
              decide_false, Bool.or_false]
          simp
      · simp only [hV, Bool.false_eq_true, ↓reduceIte, hp, hv]; simp
    · simp only [hT, ↓reduceIte, hp, hv]; simp
  · by_cases hA : AbstractView.CommitReceiveTransitionOk codec pcall st d
        (EnumeratedNetwork.transitionEvent crypto (.local_ d c (.message cr src msg ps)))
          c.pp.unseal_
    · simp only [hA, ite_true]
      split
      · simp [hp, hv]
      · rename_i hne; exact (hne _ _ _ _ _ rfl rfl).elim
    · simp only [hA, ↓reduceIte, true_and]
      by_cases hB : vp.isSome = true
      · simp only [hB, ite_true]
        by_cases hC : (abs.prepare.isSome = true ∧
            ¬ AbstractView.NewViewReceiveTransitionOk codec pcall st d
              (EnumeratedNetwork.transitionEvent crypto
                  (.local_ d c (.message cr src msg ps)))
              c.pp.unseal_ c.checkEarlierPrepareCertificate)
        · simp only [hC, not_false_eq_true, and_self, ite_true]
          show Mvf3NewSendGoal st (.message cr src msg ps) _
          apply mvf2_ite (P := Mvf3NewSendGoal st (.message cr src msg ps))
          · intro _ h
            simp only [hv, Bool.false_eq_true, or_false] at h
            refine ⟨hB, .inr ⟨⟨cr, src, msg, ps, rfl⟩, h, ?_⟩⟩
            revert h
            unfold AbstractView.setCertificateView
            split_ifs <;> simp
          · intro _ h
            simp only [hp, hv, Option.isSome_none, Bool.false_eq_true, or_self]
                at h
        · simp only [hC, ↓reduceIte]
          simp only [hp, hv]
          by_cases hE : AbstractView.NodeEarlySendOk st
              (⟨.local_ d c (.message cr src msg ps), abs⟩ :
              AbstractView.Transition Private Nonce)
          · simp only [hE, Option.isNone_none, and_self, ite_true, hB]
            intro _
            refine ⟨trivial, .inl ?_⟩
            rcases vp.get!.2.2 with _ | x <;> simp
          · simp only [hE, false_and, and_false, ↓reduceIte]; simp
      · simp only [hB, Bool.false_eq_true, ↓reduceIte, AbstractView.TimeoutOk]
        simp [hp, hv]

theorem mvf3_new_send_view {P M Nonce : Type} (a : NextArgs' P M Nonce)
    (hp : a.node.pcert = none) (hv : a.node.vcsent = false)
    (hn : (nextNodeView' a).pcert.isSome = true ∨
        (nextNodeView' a).vcsent = true) :
    (nextNodeView' a).vproof.isSome = true ∧
    ((if (nextNodeView' a).pcert.isSome =
        true then some (nextNodeView' a).pcert.get!.1 else none) =
        (nextNodeView' a).vproof.get!.2.2 ∨
     ((∃ d c cr src msg ps, baseV' a.ca.crypto a.ca.codec a.ca.tr.base
        a.ca.qy a.view = .local_ d c (.message cr src msg ps)) ∧
          (nextNodeView' a).pcert.isSome = true ∧
       (nextNodeView' a).pcert.get!.1.view = a.stk.extra.params.view)) := by
  revert hn
  unfold nextNodeView'
  dsimp only
  rcases mv_baseV_shape a with ⟨g, hb⟩ | ⟨d, c, l, hb⟩
  · simp only [hb, AbstractView.proxy_old, hp, hv]; simp
  · simp only [hb]
    intro hn
    obtain ⟨h1, h2⟩ := mvf3_new_send _ _ _ _ _ d c l rfl
      (by simpa [AbstractView.proxy_old] using hp)
      (by simpa [AbstractView.proxy_old] using hv) hn
    refine ⟨h1, ?_⟩
    rcases h2 with h2 | ⟨⟨cr, src, msg, ps, rfl⟩, h3, h4⟩
    · exact .inl h2
    · exact .inr ⟨⟨d, c, cr, src, msg, ps, rfl⟩,
          h3, by simpa [AbstractView.proxy_old] using h4⟩

theorem mvf3_baseV_other {M Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (q : Query)
    (d : Nat) (trctx : MultiviewAPI.Context) (cr : Time) (src : NodeID)
    (msg : Runtime.Message) (ps : List (Runtime.Message × Nonce))
    (k k' : View) (m : M) (hd : codec.dec msg = some (k, m))
    (h1 : k' ≠ k) (h2 : k' ≠ k + 1) :
    baseV' crypto codec (.local_ d trctx (.message cr src msg ps)) q k' =
      .global .noop := by
  unfold baseV'
  simp only [JoinNetwork.baseTransitionAt, hd, Ne.symm h1, ↓reduceIte]
  have hc : (MultiviewImplementation.context codec
      (EnumeratedNetwork.transitionEvent crypto
          (.local_ d trctx (.message cr src msg ps))) q trctx).iter =
      [k, k+1] := by
    simp only [MultiviewImplementation.context, EnumeratedNetwork.transitionEvent, hd]
  rw [hc]
  split_ifs with ha hb <;> simp_all

theorem mvf3_fresh_of_sent (nodes : List (Option AbstractView.Node))
    (c : ValueCertificate)
    (hv : ∀ i, i < nodes.length → nodes[i]!.isSome = true →
      nodes[i]!.get!.pcert.isSome = true →
      nodes[i]!.get!.pcert.get!.1.view ≤ c.view)
    (h : AbstractView.MajoritySent nodes) : AbstractView.NodesSendsFresh
      nodes (some c) := by
  unfold AbstractView.MajoritySent at h
  unfold AbstractView.NodesSendsFresh
  refine Quorum.majority_monotonic _ _ _ (Partition.less_eq _ _ ?_) h
  rw [Partition.sub_iff]
  refine ⟨by simp [AbstractView.sendFreshPartition, AbstractView.nodesSent],
              fun i hi hi' hf => ?_⟩
  have hil : i < nodes.length := by simpa [AbstractView.nodesSent] using hi
  simp only [AbstractView.sendFreshPartition, AbstractView.nodesSent,
    Dafny.Seq.getElem_gen,
    Fin.getElem_fin, Bool.and_eq_true, decide_eq_true_eq] at hf ⊢
  refine ⟨hf, ?_⟩
  have := hv i hil (by rw [getElem!_pos nodes i hil]; exact hf.1)
  rw [getElem!_pos nodes i hil] at this
  unfold AbstractView.SendFresh
  split_ifs with h1
  · trivial
  · revert this
    rcases nodes[i].get!.pcert with _ | p
    · simp
    · simp

theorem simple_invar_next2_node_some_viewProof_held {P M Nonce : Type}
    (args args1 : NextArgs' P M Nonce) (epcertx epcertx' : ValueCertificate →
        Option ViewValue) (id : NodeID) (h1 : args.ca = args1.ca)
    (h2 : args.view+1 = args1.view)
    (h3 : args.stk.nodes.length = args1.stk.nodes.length)
    (h4 : ViewStateInvar1 epcertx args.ca.pcall0 args.stk
        args.ca.codec args.view)
    (h5 : ViewStateInvar2 epcertx args.ca.pcall0 args.stk args1.stk
        args.ca.codec args.view) (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.ca.tr.base = .local_ dest ctx l)
    (h7 : dest < args.stk.nodes.length)
    (h8 : args.stk.nodes[dest]!.isSome = true)
    (h9 : args.node = args.stk.nodes[dest]!.get!)
    (dest1 : Nat) (ctx1 : MultiviewAPI.Context)
    (l1 : EnumeratedNetwork.LocalTransition Nonce)
    (hloc1 : args1.ca.tr.base = .local_ dest1 ctx1 l1)
    (h11 : dest1 < args1.stk.nodes.length)
    (h12 : args1.stk.nodes[dest1]!.isSome = true)
    (h13 : args1.node = args1.stk.nodes[dest1]!.get!)
    (h14 : args1.stk.extra.params.view = args1.view) (h15 : epcertx = epcertx' ∨
      AbstractView.CheckEarlierPrepareCertificateMonotonic epcertx epcertx')
    (h16 :
      let eccheck := MultiviewImplementation.checkEarlierPrepareCertificateImpl
        args.ca.qy args.view
      AbstractView.CheckPrepareCertificateLocalizes eccheck epcertx)
    (h17 :
      let evt := EnumeratedNetwork.transitionEvent args.ca.crypto args.ca.tr.base
      let evtv := JoinProgram.eventFor args.view args.ca.codec.dec evt
      let vcodec := JoinProgram.codecAt args.ca.codec args.view
      AbstractView.QueryValidHelper (args.ca.pcall0 vcodec) args.ca.crypto
        vcodec args.stk dest evtv (args.ca.qy.fn args.view))
    (h18 :
      let evt := EnumeratedNetwork.transitionEvent args1.ca.crypto args1.ca.tr.base
      let evtv := JoinProgram.eventFor args1.view args1.ca.codec.dec evt
      let vcodec := JoinProgram.codecAt args1.ca.codec args1.view
      AbstractView.QueryValidHelper (args1.ca.pcall0 vcodec) args1.ca.crypto
        vcodec args1.stk dest1 evtv (args1.ca.qy.fn args1.view))
    (h19 : id < args1.stk.nodes.length)
    (h20 : args1.stk.nodes[id]!.isSome = true)
    (h21 : args1.stk.nodes[id]!.get!.vproof.isSome = true) :
    let nodes' := args.stk.nodes.set dest (some (nextNodeView' args))
    let nodes1' := args1.stk.nodes.set dest1 (some (nextNodeView' args1))
    let stk' := { args.stk with extra := nextExtraView' args, nodes := nodes' }

    id < stk'.nodes.length ∧
    id < nodes1'.length ∧
    stk'.nodes[id]!.isSome = true ∧
    nodes1'[id]!.isSome = true ∧
    nodes1'[id]!.get!.vproof.isSome = true
    →
    let vproof := nodes1'[id]!.get!.vproof.get!
    let vcodec := JoinProgram.codecAt args.ca.codec args.view
    let apcert' := AbstractView.privateCertificateValue
      (args.ca.pcall0 vcodec).pcertx epcertx' stk'.extra.priv args.view
    let pcert := (args.ca.pcall0 vcodec).vcertx stk'.extra.priv apcert' vproof.1
    pcert.isSome = true ∧
    SendSealedIn epcertx' args.ca.pcall0 stk' nodes1'[id]!.get!.vproof.get!.2.1
      args.ca.codec args.view nodes1'[id]!.get!.vproof.get!.1 ∧
    AbstractView.MajoritySent stk'.nodes ∧
    AbstractView.NodesSendsFresh stk'.nodes
        nodes1'[id]!.get!.vproof.get!.2.2 := by
  intro nodes' nodes1' stk' ⟨hid, hid1, hs, hs1, hv1⟩
  have hvp := mvf3_nodes1_vproof args1 dest1 id h11 h13 h19 h21
  simp only [nodes1'] at hv1 ⊢
  rw [hvp]
  have hlen : id < args.stk.nodes.length := by simpa [stk', nodes'] using hid
  have hsid : args.stk.nodes[id]!.isSome = true := by
    by_cases he : id = dest
    · rw [he]; exact h8
    · have := hs
      simp only [stk', nodes'] at this
      rwa [getElem!_pos _ id (by simpa using hlen),
        List.getElem_set_ne (Ne.symm he), ← getElem!_pos _ id hlen] at this
  obtain ⟨-, -, hold, -⟩ := h5.2.2.2.2.2 id ⟨hlen, h19, hsid, h20⟩
  obtain ⟨-, hsealed, hmaj, hfresh⟩ := hold h21
  have hmono : AbstractView.CheckEarlierPrepareCertificateMonotonic
      epcertx epcertx' := by
    rcases h15 with rfl | h
    · intro _ _; rfl
    · exact h
  have hpv := h17.2.2.2.2.1
  have hsealed' := mvf2_sealed_transport args.ca.pcall0 args.ca.codec args.stk
    stk' _ args.view _ epcertx epcertx' hpv hmono (mvf2_extra_priv args) hsealed
  refine ⟨hsealed'.1, hsealed', mvf3_majoritySent_next args dest h7 h8 h9 hmaj,
    mvf3_fresh_next args _ dest ctx l hloc h7 h8 h9 hfresh⟩

theorem simple_invar_next2_node_some_viewProof_fresh {P M Nonce : Type}
    (args args1 : NextArgs' P M Nonce) (epcertx epcertx' : ValueCertificate →
        Option ViewValue) (id : NodeID) (h1 : args.ca = args1.ca)
    (h2 : args.view+1 = args1.view)
    (h3 : args.stk.nodes.length = args1.stk.nodes.length)
    (h4 : ViewStateInvar1 epcertx args.ca.pcall0 args.stk
        args.ca.codec args.view)
    (h5 : ViewStateInvar2 epcertx args.ca.pcall0 args.stk args1.stk
        args.ca.codec args.view) (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.ca.tr.base = .local_ dest ctx l)
    (h7 : dest < args.stk.nodes.length)
    (h8 : args.stk.nodes[dest]!.isSome = true)
    (h9 : args.node = args.stk.nodes[dest]!.get!)
    (dest1 : Nat) (ctx1 : MultiviewAPI.Context)
    (l1 : EnumeratedNetwork.LocalTransition Nonce)
    (hloc1 : args1.ca.tr.base = .local_ dest1 ctx1 l1)
    (h11 : dest1 < args1.stk.nodes.length)
    (h12 : args1.stk.nodes[dest1]!.isSome = true)
    (h13 : args1.node = args1.stk.nodes[dest1]!.get!)
    (h14 : args1.stk.extra.params.view = args1.view) (h15 : epcertx = epcertx' ∨
      AbstractView.CheckEarlierPrepareCertificateMonotonic epcertx epcertx')
    (h16 :
      let eccheck := MultiviewImplementation.checkEarlierPrepareCertificateImpl
        args.ca.qy args.view
      AbstractView.CheckPrepareCertificateLocalizes eccheck epcertx)
    (h17 :
      let evt := EnumeratedNetwork.transitionEvent args.ca.crypto args.ca.tr.base
      let evtv := JoinProgram.eventFor args.view args.ca.codec.dec evt
      let vcodec := JoinProgram.codecAt args.ca.codec args.view
      AbstractView.QueryValidHelper (args.ca.pcall0 vcodec) args.ca.crypto
        vcodec args.stk dest evtv (args.ca.qy.fn args.view))
    (h18 :
      let evt := EnumeratedNetwork.transitionEvent args1.ca.crypto args1.ca.tr.base
      let evtv := JoinProgram.eventFor args1.view args1.ca.codec.dec evt
      let vcodec := JoinProgram.codecAt args1.ca.codec args1.view
      AbstractView.QueryValidHelper (args1.ca.pcall0 vcodec) args1.ca.crypto
        vcodec args1.stk dest1 evtv (args1.ca.qy.fn args1.view))
    (h19 : id < args1.stk.nodes.length)
    (h20 : args1.stk.nodes[id]!.isSome = true)
    (h21 : args1.stk.nodes[id]!.get!.vproof.isNone = true) :
    let nodes' := args.stk.nodes.set dest (some (nextNodeView' args))
    let nodes1' := args1.stk.nodes.set dest1 (some (nextNodeView' args1))
    let stk' := { args.stk with extra := nextExtraView' args, nodes := nodes' }

    id < stk'.nodes.length ∧
    id < nodes1'.length ∧
    stk'.nodes[id]!.isSome = true ∧
    nodes1'[id]!.isSome = true ∧
    nodes1'[id]!.get!.vproof.isSome = true
    →
    let vproof := nodes1'[id]!.get!.vproof.get!
    let vcodec := JoinProgram.codecAt args.ca.codec args.view
    let apcert' := AbstractView.privateCertificateValue
      (args.ca.pcall0 vcodec).pcertx epcertx' stk'.extra.priv args.view
    let pcert := (args.ca.pcall0 vcodec).vcertx stk'.extra.priv apcert' vproof.1
    pcert.isSome = true ∧
    SendSealedIn epcertx' args.ca.pcall0 stk' nodes1'[id]!.get!.vproof.get!.2.1
      args.ca.codec args.view nodes1'[id]!.get!.vproof.get!.1 ∧
    AbstractView.MajoritySent stk'.nodes ∧
    AbstractView.NodesSendsFresh stk'.nodes
        nodes1'[id]!.get!.vproof.get!.2.2 := by
  intro nodes' nodes1' stk' ⟨hid, hid1, hs, hs1, hv1⟩
  have hd1 : id = dest1 := by
    by_contra he
    simp only [nodes1'] at hv1
    rw
      [getElem!_pos _ id (by simpa using h19), List.getElem_set_ne (Ne.symm he),
      ← getElem!_pos _ id h19] at hv1
    rw [Option.isNone_iff_eq_none] at h21; rw [h21] at hv1; simp at hv1
  subst hd1
  have hn1 : nodes1'[id]! = some (nextNodeView' args1) := by
    simp only [nodes1']
    rw [getElem!_pos _ id (by simpa using h19), List.getElem_set_self]
  simp only [hn1, Option.get!_some] at hv1 ⊢
  have hnone : args1.node.vproof = none := by
    rw [h13]; simpa [Option.isNone_iff_eq_none] using h21
  have hloc1' :
      args1.ca.tr.base = .local_ dest ctx l := by rw [← h1]; exact hloc
  have hmono : AbstractView.CheckEarlierPrepareCertificateMonotonic
      epcertx epcertx' := by
    rcases h15 with rfl | h
    · intro _ _; rfl
    · exact h
  have hpv := h17.2.2.2.2.1
  have hcons := h4.2.2.2.2.1
  have hcases : (∃ val pay oc,
        (MultiviewImplementation.preprepareContext args.ca.qy (args.view+1)
          ctx).interrupt () = .send val pay oc ∧ (nextNodeView' args1).vproof =
            some (pay, val, oc)) ∨
      (∃ vp, (MultiviewImplementation.unsealImpl args.ca.qy (args.view+1)
          ctx.unseal_ vp ()).isSome = true ∧ (nextNodeView' args1).vproof = some
          (vp,
          (MultiviewImplementation.unsealImpl args.ca.qy (args.view+1)
          ctx.unseal_ vp ()).get!.1,
          (MultiviewImplementation.unsealImpl args.ca.qy (args.view+1)
              ctx.unseal_ vp ()).get!.2)) := by
    revert hv1
    unfold nextNodeView'
    dsimp only
    rcases mv_baseV_shape args1 with ⟨g, hb⟩ | ⟨d, c, l', hb⟩
    · simp only [hb, AbstractView.proxy_old, hnone]; intro h; simp at h
    · simp only [hb]
      have hb' := hb
      rw [hloc1'] at hb'
      obtain ⟨-, hc⟩ := mvf1_baseV_local _ _ _ _ _ _ _ _ _ _ hb'
      subst hc
      have hq1 : args1.ca.qy = args.ca.qy := by rw [h1]
      rcases l' with _ | t | ⟨cr, src, msg, ps⟩
      all_goals first
        | (rw [mvf3_node_local_timeout_vproof _ _ _ _ _ d _ t rfl]
           simp [AbstractView.proxy_old, hnone])
        | (rw [mvf3_node_local_vproof_eq _ _ _ _ _ d _ _ rfl (fun t => by simp)]
           intro hv
           rcases mvf3_viewProof_cases _ _ _ _ _ d _ _ rfl
             (by simpa [AbstractView.proxy_old] using hnone)
             hv with ⟨val, pay, oc, hi, he⟩ | ⟨vp, hu, he⟩
           · left
             refine ⟨val, pay, oc, ?_, he⟩
             rw [← h2, hq1] at hi; exact hi
           · right
             refine ⟨vp, ?_, ?_⟩
             · simp only [MultiviewImplementation.preprepareContext, ← h2, hq1]
                   at hu; exact hu
             · rw [he]; simp
                                                                                    only [MultiviewImplementation.preprepareContext, ← h2, hq1])
  have hpriv := mvf2_extra_priv args
  rcases hcases with ⟨val, pay, oc, hi, he⟩ | ⟨vp, hu, he⟩
  · rw [he]
    simp only [Option.get!_some]
    have hns := mvf2_interrupt_send args.ca.qy args.view ctx val pay oc hi
    have hsealed := (mvf2_sealed_from_sendable args.ca.pcall0 args.ca.crypto
      args.ca.codec args.stk
      dest _ _ epcertx args.view _ _ val oc pay h17 h7 h8 h16 hcons h4.1 hns).1
    have hsealed' := mvf2_sealed_transport args.ca.pcall0 args.ca.codec args.stk
      stk' _ args.view _ epcertx epcertx' hpv hmono hpriv hsealed
    have hfresh := mvf3_fresh_next args _ dest ctx l hloc h7 h8 h9
      (mvf3_freshFrom_sendable args.ca.pcall0 args.ca.crypto args.ca.codec
        args.stk dest _ _ epcertx args.view _ _ val oc pay h17 h7 h8 hns)
    exact ⟨hsealed'.1, hsealed', mvf3_majority_of_fresh _ _ hfresh, hfresh⟩
  · rw [he]
    simp only [Option.get!_some]
    have hsealed := mvf2_sealed_from_unseal args.ca.pcall0 args.ca.crypto
      args.ca.codec args.stk
      dest _ args.ca.qy epcertx args.view ctx.unseal_ vp h17 h16 h4.1 hu
    have hsealed' := mvf2_sealed_transport args.ca.pcall0 args.ca.codec args.stk
      stk' _ args.view _ epcertx epcertx' hpv hmono hpriv hsealed
    have hfresh := mvf3_fresh_next args _ dest ctx l hloc h7 h8 h9
      (mvf3_freshFrom_unseal args.ca.pcall0 args.ca.crypto args.ca.codec
        args.stk dest _ args.ca.qy
        epcertx args.view ctx.unseal_ vp h17 h16 h4.1 hu)
    exact ⟨hsealed'.1, hsealed', mvf3_majority_of_fresh _ _ hfresh, hfresh⟩

theorem simple_invar_next2_node_some_viewProof {P M Nonce : Type}
    (args args1 : NextArgs' P M Nonce) (epcertx epcertx' : ValueCertificate →
        Option ViewValue) (id : NodeID) (h1 : args.ca = args1.ca)
    (h2 : args.view+1 = args1.view)
    (h3 : args.stk.nodes.length = args1.stk.nodes.length)
    (h4 : ViewStateInvar1 epcertx args.ca.pcall0 args.stk
        args.ca.codec args.view)
    (h5 : ViewStateInvar2 epcertx args.ca.pcall0 args.stk args1.stk
        args.ca.codec args.view) (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.ca.tr.base = .local_ dest ctx l)
    (h7 : dest < args.stk.nodes.length)
    (h8 : args.stk.nodes[dest]!.isSome = true)
    (h9 : args.node = args.stk.nodes[dest]!.get!)
    (dest1 : Nat) (ctx1 : MultiviewAPI.Context)
    (l1 : EnumeratedNetwork.LocalTransition Nonce)
    (hloc1 : args1.ca.tr.base = .local_ dest1 ctx1 l1)
    (h11 : dest1 < args1.stk.nodes.length)
    (h12 : args1.stk.nodes[dest1]!.isSome = true)
    (h13 : args1.node = args1.stk.nodes[dest1]!.get!)
    (h14 : args1.stk.extra.params.view = args1.view) (h15 : epcertx = epcertx' ∨
      AbstractView.CheckEarlierPrepareCertificateMonotonic epcertx epcertx')
    (h16 :
      let eccheck := MultiviewImplementation.checkEarlierPrepareCertificateImpl
        args.ca.qy args.view
      AbstractView.CheckPrepareCertificateLocalizes eccheck epcertx)
    (h17 :
      let evt := EnumeratedNetwork.transitionEvent args.ca.crypto args.ca.tr.base
      let evtv := JoinProgram.eventFor args.view args.ca.codec.dec evt
      let vcodec := JoinProgram.codecAt args.ca.codec args.view
      AbstractView.QueryValidHelper (args.ca.pcall0 vcodec) args.ca.crypto
        vcodec args.stk dest evtv (args.ca.qy.fn args.view))
    (h18 :
      let evt := EnumeratedNetwork.transitionEvent args1.ca.crypto args1.ca.tr.base
      let evtv := JoinProgram.eventFor args1.view args1.ca.codec.dec evt
      let vcodec := JoinProgram.codecAt args1.ca.codec args1.view
      AbstractView.QueryValidHelper (args1.ca.pcall0 vcodec) args1.ca.crypto
        vcodec args1.stk dest1 evtv (args1.ca.qy.fn args1.view)) :
    let nodes' := args.stk.nodes.set dest (some (nextNodeView' args))
    let nodes1' := args1.stk.nodes.set dest1 (some (nextNodeView' args1))
    let stk' := { args.stk with extra := nextExtraView' args, nodes := nodes' }

    id < stk'.nodes.length ∧
    id < nodes1'.length ∧
    stk'.nodes[id]!.isSome = true ∧
    nodes1'[id]!.isSome = true ∧
    nodes1'[id]!.get!.vproof.isSome = true
    →
    let vproof := nodes1'[id]!.get!.vproof.get!
    let vcodec := JoinProgram.codecAt args.ca.codec args.view
    let apcert' := AbstractView.privateCertificateValue
      (args.ca.pcall0 vcodec).pcertx epcertx' stk'.extra.priv args.view
    let pcert := (args.ca.pcall0 vcodec).vcertx stk'.extra.priv apcert' vproof.1
    pcert.isSome = true ∧
    SendSealedIn epcertx' args.ca.pcall0 stk' nodes1'[id]!.get!.vproof.get!.2.1
      args.ca.codec args.view nodes1'[id]!.get!.vproof.get!.1 ∧
    AbstractView.MajoritySent stk'.nodes ∧
    AbstractView.NodesSendsFresh stk'.nodes
        nodes1'[id]!.get!.vproof.get!.2.2 := by
  intro nodes' nodes1' stk' hpre
  obtain ⟨hid, hid1, hs, hs1, hv1⟩ := hpre
  have hl1 : id < args1.stk.nodes.length := by simpa [nodes1'] using hid1
  have hs1' : args1.stk.nodes[id]!.isSome = true := by
    by_cases he : id = dest1
    · rw [he]; exact h12
    · have := hs1
      simp only [nodes1'] at this
      rwa [getElem!_pos _ id (by simpa using hl1),
        List.getElem_set_ne (Ne.symm he), ← getElem!_pos _ id hl1] at this
  by_cases hvs : args1.stk.nodes[id]!.get!.vproof.isSome = true
  · exact simple_invar_next2_node_some_viewProof_held args args1 epcertx
      epcertx' id h1 h2 h3 h4 h5
      dest ctx l hloc h7 h8 h9 dest1 ctx1 l1 hloc1 h11 h12 h13 h14 h15 h16 h17
        h18 hl1 hs1' hvs
      ⟨hid, hid1, hs, hs1, hv1⟩
  · exact simple_invar_next2_node_some_viewProof_fresh args args1 epcertx
      epcertx' id h1 h2 h3 h4 h5
      dest ctx l hloc h7 h8 h9 dest1 ctx1 l1 hloc1 h11 h12 h13 h14 h15 h16
        h17 h18 hl1 hs1'
      (by simpa using hvs) ⟨hid, hid1, hs, hs1, hv1⟩

theorem simple_invar_next2_node_sendFresh {P M Nonce : Type}
    (args args1 : NextArgs' P M Nonce) (epcertx epcertx' : ValueCertificate →
        Option ViewValue) (id : NodeID) (h1 : args.ca = args1.ca)
    (h2 : args.view+1 = args1.view)
    (h3 : args.stk.nodes.length = args1.stk.nodes.length)
    (h4 : ViewStateInvar1 epcertx args.ca.pcall0 args.stk
        args.ca.codec args.view)
    (h5 : ViewStateInvar2 epcertx args.ca.pcall0 args.stk args1.stk
        args.ca.codec args.view) (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.ca.tr.base = .local_ dest ctx l)
    (h7 : dest < args.stk.nodes.length)
    (h8 : args.stk.nodes[dest]!.isSome = true)
    (h9 : args.node = args.stk.nodes[dest]!.get!)
    (dest1 : Nat) (ctx1 : MultiviewAPI.Context)
    (l1 : EnumeratedNetwork.LocalTransition Nonce)
    (hloc1 : args1.ca.tr.base = .local_ dest1 ctx1 l1)
    (h11 : dest1 < args1.stk.nodes.length)
    (h12 : args1.stk.nodes[dest1]!.isSome = true)
    (h13 : args1.node = args1.stk.nodes[dest1]!.get!)
    (h14 : args1.stk.extra.params.view = args1.view) (h15 : epcertx = epcertx' ∨
      AbstractView.CheckEarlierPrepareCertificateMonotonic epcertx epcertx')
    (h16 :
      let eccheck := MultiviewImplementation.checkEarlierPrepareCertificateImpl
        args.ca.qy args.view
      AbstractView.CheckPrepareCertificateLocalizes eccheck epcertx)
    (h17 :
      let evt := EnumeratedNetwork.transitionEvent args.ca.crypto args.ca.tr.base
      let evtv := JoinProgram.eventFor args.view args.ca.codec.dec evt
      let vcodec := JoinProgram.codecAt args.ca.codec args.view
      AbstractView.QueryValidHelper (args.ca.pcall0 vcodec) args.ca.crypto
        vcodec args.stk dest evtv (args.ca.qy.fn args.view))
    (h18 :
      let evt := EnumeratedNetwork.transitionEvent args1.ca.crypto args1.ca.tr.base
      let evtv := JoinProgram.eventFor args1.view args1.ca.codec.dec evt
      let vcodec := JoinProgram.codecAt args1.ca.codec args1.view
      AbstractView.QueryValidHelper (args1.ca.pcall0 vcodec) args1.ca.crypto
        vcodec args1.stk dest1 evtv (args1.ca.qy.fn args1.view)) :
    let nodes' := args.stk.nodes.set dest (some (nextNodeView' args))
    let nodes1' := args1.stk.nodes.set dest1 (some (nextNodeView' args1))
    let stk' := { args.stk with extra := nextExtraView' args, nodes := nodes' }

    id < stk'.nodes.length ∧
    id < nodes1'.length ∧
    stk'.nodes[id]!.isSome = true ∧
    nodes1'[id]!.isSome = true
    →
    let pcert' := if nodes1'[id]!.get!.pcert.isSome = true then
        some nodes1'[id]!.get!.pcert.get!.1 else none
    (nodes1'[id]!.get!.pcert.isSome = true → AbstractView.NodesSendsFresh
        nodes' pcert') ∧
    (nodes1'[id]!.get!.vcsent = true → AbstractView.NodesSendsFresh
        nodes' pcert') := by
  intro nodes' nodes1' stk' hpre
  obtain ⟨hid, hid1, hs, hs1⟩ := hpre
  have hlen : id < args.stk.nodes.length := by simpa [stk', nodes'] using hid
  have hl1 : id < args1.stk.nodes.length := by simpa [nodes1'] using hid1
  have hsid : args.stk.nodes[id]!.isSome = true := by
    by_cases he : id = dest
    · rw [he]; exact h8
    · have := hs
      simp only [stk', nodes'] at this
      rwa [getElem!_pos _ id (by simpa using hlen),
        List.getElem_set_ne (Ne.symm he), ← getElem!_pos _ id hlen] at this
  have hs1' : args1.stk.nodes[id]!.isSome = true := by
    by_cases he : id = dest1
    · rw [he]; exact h12
    · have := hs1
      simp only [nodes1'] at this
      rwa [getElem!_pos _ id (by simpa using hl1),
        List.getElem_set_ne (Ne.symm he), ← getElem!_pos _ id hl1] at this
  obtain ⟨-, -, -, hvc, hpc⟩ := h5.2.2.2.2.2 id ⟨hlen, hl1, hsid, hs1'⟩
  have tr := fun p (hf : AbstractView.NodesSendsFresh args.stk.nodes p) =>
    mvf3_fresh_next args p dest ctx l hloc h7 h8 h9 hf
  by_cases he : id = dest1
  · subst he
    have hn1 : nodes1'[id]! = some (nextNodeView' args1) := by
      simp only [nodes1']
      rw [getElem!_pos _ id (by simpa using hl1), List.getElem_set_self]
    simp only [hn1, Option.get!_some]
    rw [← h13] at hvc hpc
    by_cases hp : args1.node.pcert.isSome = true
    · rw [mv_nextNodeView_pcert' args1 hp]
      exact ⟨fun _ => tr _ (hpc hp), fun _ => tr _ (hpc hp)⟩
    by_cases hv : args1.node.vcsent = true
    · rw [(mvf1_nextNodeView_vcsent args1 hv).2]
      exact ⟨fun _ => tr _ (hvc hv), fun _ => tr _ (hvc hv)⟩
    have key : (nextNodeView' args1).pcert.isSome = true ∨
        (nextNodeView' args1).vcsent = true →
        AbstractView.NodesSendsFresh nodes'
          (if (nextNodeView' args1).pcert.isSome = true then
            some (nextNodeView' args1).pcert.get!.1 else none) := by
      intro hn
      obtain ⟨hvp, hcase⟩ :=
          mvf3_new_send_view args1 (by simpa using hp) (by simpa using hv) hn
      have hsv := simple_invar_next2_node_some_viewProof args args1 epcertx
        epcertx' id h1 h2 h3 h4
        h5 dest ctx l hloc h7 h8 h9 id ctx1 l1 hloc1 h11 h12 h13 h14
          h15 h16 h17 h18
        ⟨hid, hid1, hs, hs1, by rw [hn1]; exact hvp⟩
      have hn1' : (args1.stk.nodes.set id (some (nextNodeView' args1)))[id]! =
          some (nextNodeView' args1) := hn1
      rw [hn1', Option.get!_some] at hsv
      rcases hcase with hc | ⟨⟨d, c, cr, src, msg, ps, hb⟩, hps, hview⟩
      · rw [hc]; exact hsv.2.2.2
      ·
        have hloc1' :
            args1.ca.tr.base = .local_ dest ctx l := by rw [← h1]; exact hloc
        rw [hloc1'] at hb
        rcases l with _ | t | ⟨cr0, src0, msg0, ps0⟩
        · simp only [baseV', JoinNetwork.baseTransitionAt] at hb
          split_ifs at hb <;> cases hb
        · simp only [baseV', JoinNetwork.baseTransitionAt] at hb; cases hb
        obtain ⟨⟨m, hdec⟩, -⟩ := mv_baseV_message (h := hb)
        have hg : baseV' args.ca.crypto args.ca.codec args.ca.tr.base
            args.ca.qy args.view = .global .noop := by
          rw [hloc, h1]
          exact mvf3_baseV_other _ _ _ _ _ _ _ _ _ _ args.view m hdec
            (by rw [← h2]; unfold View; omega)
            (by rw [← h2]; unfold View; omega)
        have hnv : nextNodeView' args = args.node := by
          unfold nextNodeView'
          simp only [hg, AbstractView.proxy_old]
        have hns : nodes' = args.stk.nodes := by
          simp only [nodes', hnv, h9]
          rw [getElem!_pos _ dest h7] at h8 ⊢
          rw [Option.some_get! _ h8]
          exact List.set_getElem_self _
        have hmaj : AbstractView.MajoritySent nodes' := hsv.2.2.1
        rw [hns] at hmaj ⊢
        simp only [hps, ite_true]
        apply mvf3_fresh_of_sent _ _ _ hmaj
        intro i hi hsi hpi
        have := ((h4.2.2.2.2.2.2 i ⟨hi, hsi⟩).2.2.2.1 hpi).1
        rw [hview, h14, ← h2]
        unfold View at *; omega
    exact ⟨fun h => key (.inl h), fun h => key (.inr h)⟩
  · have hn1 : nodes1'[id]! = args1.stk.nodes[id]! := by
      simp only [nodes1']
      rw [getElem!_pos _ id (by simpa using hl1),
        List.getElem_set_ne (Ne.symm he), getElem!_pos _ id hl1]
    simp only [hn1]
    exact ⟨fun h => tr _ (hpc h), fun h => tr _ (hvc h)⟩

theorem simple_invar_next2_node {P M Nonce : Type}
    (args args1 : NextArgs' P M Nonce) (epcertx epcertx' : ValueCertificate →
        Option ViewValue) (id : NodeID) (h1 : args.ca = args1.ca)
    (h2 : args.view+1 = args1.view) (h3 : args.stk.time = args1.stk.time)
    (h4 : args.stk.nodes.length = args1.stk.nodes.length)
    (h5 : ViewStateInvar1 epcertx args.ca.pcall0 args.stk
        args.ca.codec args.view)
    (h6 : ViewStateInvar2 epcertx args.ca.pcall0 args.stk args1.stk
        args.ca.codec args.view) (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.ca.tr.base = .local_ dest ctx l)
    (h8 : dest < args.stk.nodes.length)
    (h9 : args.stk.nodes[dest]!.isSome = true)
    (h10 : args.node = args.stk.nodes[dest]!.get!)
    (dest1 : Nat) (ctx1 : MultiviewAPI.Context)
    (l1 : EnumeratedNetwork.LocalTransition Nonce)
    (hloc1 : args1.ca.tr.base = .local_ dest1 ctx1 l1)
    (h12 : dest1 < args1.stk.nodes.length)
    (h13 : args1.stk.nodes[dest1]!.isSome = true)
    (h14 : args1.node = args1.stk.nodes[dest1]!.get!)
    (h15 : args1.stk.extra.params.view = args1.view) (h16 : epcertx = epcertx' ∨
      AbstractView.CheckEarlierPrepareCertificateMonotonic epcertx epcertx')
    (h17 :
      let eccheck := MultiviewImplementation.checkEarlierPrepareCertificateImpl
        args.ca.qy args.view
      AbstractView.CheckPrepareCertificateLocalizes eccheck epcertx)
    (h18 :
      let evt := EnumeratedNetwork.transitionEvent args.ca.crypto args.ca.tr.base
      let evtv := JoinProgram.eventFor args.view args.ca.codec.dec evt
      let vcodec := JoinProgram.codecAt args.ca.codec args.view
      AbstractView.QueryValidHelper (args.ca.pcall0 vcodec) args.ca.crypto
        vcodec args.stk dest evtv (args.ca.qy.fn args.view))
    (h19 :
      let evt := EnumeratedNetwork.transitionEvent args1.ca.crypto args1.ca.tr.base
      let evtv := JoinProgram.eventFor args1.view args1.ca.codec.dec evt
      let vcodec := JoinProgram.codecAt args1.ca.codec args1.view
      AbstractView.QueryValidHelper (args1.ca.pcall0 vcodec) args1.ca.crypto
        vcodec args1.stk dest1 evtv (args1.ca.qy.fn args1.view)) :
    let nodes' := args.stk.nodes.set dest (some (nextNodeView' args))
    let nodes1' := args1.stk.nodes.set dest1 (some (nextNodeView' args1))
    let stk' := { args.stk with extra := nextExtraView' args, nodes := nodes' }
    let stk1' :=
      { args1.stk with extra := nextExtraView' args1, nodes := nodes1' }

    NodeInvarAt2 epcertx' args.ca.pcall0 args.ca.codec stk' stk1'
        args.view id := by
  intro nodes' nodes1' stk' stk1'
  rintro ⟨hid, hid1, hs, hs1⟩
  have hloc1' :
      args1.ca.tr.base = .local_ dest ctx l := by rw [← h1]; exact hloc
  have hd1 : dest1 =
      dest := by rw [hloc1'] at hloc1; injection hloc1 with e; exact e.symm
  subst hd1
  have hidl : id < args.stk.nodes.length := by simpa [stk', nodes'] using hid
  have hidl1 :
      id < args1.stk.nodes.length := by simpa [stk1', nodes1'] using hid1
  have hso : args.stk.nodes[id]!.isSome = true := by
    by_cases he : id = dest1
    · rw [he]; exact h9
    · simp only [stk', nodes'] at hs
      rwa [getElem!_pos _ id (by simpa using hidl),
        List.getElem_set_ne (Ne.symm he), ← getElem!_pos _ id hidl] at hs
  have hso1 : args1.stk.nodes[id]!.isSome = true := by
    by_cases he : id = dest1
    · rw [he]; exact h13
    · simp only [stk1', nodes1'] at hs1
      rwa [getElem!_pos _ id (by simpa using hidl1),
        List.getElem_set_ne (Ne.symm he), ← getElem!_pos _ id hidl1] at hs1
  have hold := h6.2.2.2.2.2 id ⟨hidl, hidl1, hso, hso1⟩
  have hvp := simple_invar_next2_node_some_viewProof args args1 epcertx epcertx'
    id h1 h2 h4 h5 h6
    dest1 ctx l hloc h8 h9 h10 dest1 ctx1 l1 hloc1 h12 h13 h14 h15
      h16 h17 h18 h19
  have hfr := simple_invar_next2_node_sendFresh args args1 epcertx epcertx'
    id h1 h2 h4 h5 h6
    dest1 ctx l hloc h8 h9 h10 dest1 ctx1 l1 hloc1 h12 h13 h14 h15
      h16 h17 h18 h19
    ⟨hid, hid1, hs, hs1⟩
  refine ⟨?_, ?_, fun hv => hvp ⟨hid, hid1, hs, hs1, hv⟩, ⟨hfr.2, hfr.1⟩⟩
  ·
    by_cases he : id = dest1
    · subst he
      have e1 : stk'.nodes[id]! = some (nextNodeView' args) := by
        simp only [stk', nodes']
        rw [getElem!_pos _ id (by simpa using h8), List.getElem_set_self]
      have e2 : stk1'.nodes[id]! = some (nextNodeView' args1) := by
        simp only [stk1', nodes1']
        rw [getElem!_pos _ id (by simpa using h12), List.getElem_set_self]
      rw [e1, e2, Option.get!_some, Option.get!_some,
        mv_nextNodeView'_time args id ctx l hloc, mv_nextNodeView'_time args1
          id ctx l hloc1']
      have ht :
          args.node.time = args1.node.time := by rw [h10, h14]; exact hold.1
      rw [ht, h3]
      revert hloc hloc1'
      cases l <;> intro _ _ <;> rfl
    · have e1 : stk'.nodes[id]! = args.stk.nodes[id]! := by
        simp only [stk', nodes']
        rw [getElem!_pos _ id (by simpa using hidl), getElem!_pos _ id hidl,
          List.getElem_set_ne (Ne.symm he)]
      have e2 : stk1'.nodes[id]! = args1.stk.nodes[id]! := by
        simp only [stk1', nodes1']
        rw [getElem!_pos _ id (by simpa using hidl1), getElem!_pos _ id hidl1,
          List.getElem_set_ne (Ne.symm he)]
      rw [e1, e2]; exact hold.1
  ·
    by_cases he : id = dest1
    · subst he
      have e1 : stk'.nodes[id]! = some (nextNodeView' args) := by
        simp only [stk', nodes']
        rw [getElem!_pos _ id (by simpa using h8), List.getElem_set_self]
      have e2 : stk1'.nodes[id]! = some (nextNodeView' args1) := by
        simp only [stk1', nodes1']
        rw [getElem!_pos _ id (by simpa using h12), List.getElem_set_self]
      rw [e1, e2, Option.get!_some, Option.get!_some]
      intro hnv
      by_cases hon : args.node.nvrecv = true
      · apply mv_nextNodeView'_vproof_some
        rw [h14]; exact hold.2.1 (by rw [← h10]; exact hon)
      · obtain ⟨c, val, pay, oc, hb1, hint⟩ :=
          mv_nvrecv_interrupt args args1 h1 h2 id ctx l hloc
          h8 h9 h10 epcertx h18 hnv hon
        exact mv_nextNodeView'_vproof_interrupt args1 id c hb1 h12
            val pay oc hint
    · have e1 : stk'.nodes[id]! = args.stk.nodes[id]! := by
        simp only [stk', nodes']
        rw [getElem!_pos _ id (by simpa using hidl), getElem!_pos _ id hidl,
          List.getElem_set_ne (Ne.symm he)]
      have e2 : stk1'.nodes[id]! = args1.stk.nodes[id]! := by
        simp only [stk1', nodes1']
        rw [getElem!_pos _ id (by simpa using hidl1), getElem!_pos _ id hidl1,
          List.getElem_set_ne (Ne.symm he)]
      rw [e1, e2]; exact hold.2.1

theorem simple_invar_next2 {P M Nonce : Type} (args args1 : NextArgs' P M Nonce)
    (epcertx epcertx1 epcertx' : ValueCertificate → Option ViewValue)
    (h1 : args.ca = args1.ca) (h2 : args.view+1 = args1.view)
    (h3 : args.stk.time = args1.stk.time)
    (h4 : args.stk.nodes.length = args1.stk.nodes.length)
    (h5 : ViewStateInvar1 epcertx args.ca.pcall0 args.stk
        args.ca.codec args.view)
    (h6 : ViewStateInvar1 epcertx1 args.ca.pcall0 args1.stk
        args.ca.codec (args.view+1))
    (h7 : ViewStateInvar2 epcertx args.ca.pcall0 args.stk args1.stk
        args.ca.codec args.view) (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.ca.tr.base = .local_ dest ctx l)
    (h9 : dest < args.stk.nodes.length)
    (h10 : args.stk.nodes[dest]!.isSome = true)
    (h11 : args.node = args.stk.nodes[dest]!.get!)
    (dest1 : Nat) (ctx1 : MultiviewAPI.Context)
    (l1 : EnumeratedNetwork.LocalTransition Nonce)
    (hloc1 : args1.ca.tr.base = .local_ dest1 ctx1 l1)
    (h13 : dest1 < args1.stk.nodes.length)
    (h14 : args1.stk.nodes[dest1]!.isSome = true)
    (h15 : args1.node = args1.stk.nodes[dest1]!.get!)
    (h16 : AbstractView.CheckEarlierPrepareCertificateMonotonic
        epcertx epcertx') (h17 :
      let eccheck := MultiviewImplementation.checkEarlierPrepareCertificateImpl
        args.ca.qy args.view
      AbstractView.CheckPrepareCertificateLocalizes eccheck epcertx)
    (h18 :
      let evt := EnumeratedNetwork.transitionEvent args.ca.crypto args.ca.tr.base
      let evtv := JoinProgram.eventFor args.view args.ca.codec.dec evt
      let vcodec := JoinProgram.codecAt args.ca.codec args.view
      AbstractView.QueryValidHelper (args.ca.pcall0 vcodec) args.ca.crypto
        vcodec args.stk dest evtv (args.ca.qy.fn args.view))
    (h19 :
      let evt := EnumeratedNetwork.transitionEvent args1.ca.crypto args1.ca.tr.base
      let evtv := JoinProgram.eventFor args1.view args1.ca.codec.dec evt
      let vcodec := JoinProgram.codecAt args1.ca.codec args1.view
      AbstractView.QueryValidHelper (args1.ca.pcall0 vcodec) args1.ca.crypto
        vcodec args1.stk dest1 evtv (args1.ca.qy.fn args1.view)) :
    let nodes' := args.stk.nodes.set dest (some (nextNodeView' args))
    let nodes1' := args1.stk.nodes.set dest1 (some (nextNodeView' args1))
    let stk' := { args.stk with extra := nextExtraView' args, nodes := nodes' }
    let stk1' :=
      { args1.stk with extra := nextExtraView' args1, nodes := nodes1' }
    ViewStateInvar2 epcertx' args.ca.pcall0 stk' stk1' args.ca.codec
      args.view := by
  intro nodes' nodes1' stk' stk1'
  have hp1 : args1.stk.extra.params.view =
      args1.view := by rw [← h2]; exact h6.1
  refine ⟨?_, ?_, fun hs => ?_, fun hs => ?_, ?_, fun id => ?_⟩
  · simp only [stk', stk1', mv_nextExtraView'_params]; exact h7.1
  · simp only [stk', stk1', mv_nextExtraView'_params]; exact h7.2.1
  · exact simple_invar_nextSend_sealed args args1 epcertx epcertx1
      epcertx' h1 h2 h5 h6 h7
      dest ctx l hloc h9 h10 h11 dest1 ctx1 l1 hloc1 h13 h14 h15
        h18 h19 h16 h17 hs
  · exact sendValidationInvar_next args args1 epcertx epcertx1 epcertx'
      h1 h2 h4 h5 h6 h7
      dest ctx l hloc h9 h10 h11 dest1 ctx1 l1 hloc1 h13 h14 h15
        (.inr h16) h17 h18 h19 hs
  ·
    rintro ⟨hl, hsl, hsn⟩
    have hsn1 : args1.stk.extra.send = none := by
      by_contra hc
      have :=
          mv_nextExtraView'_send_some args1 (Option.isSome_iff_ne_none.mpr hc)
      simp only [stk1'] at hsn
      rw [Option.isNone_iff_eq_none] at hsn
      rw [hsn] at this; cases this
    have hpar1 : (nextExtraView' args1).params = args1.stk.extra.params :=
      mv_nextExtraView'_params args1
    simp only [stk1', nodes1', hpar1, List.length_set] at hl hsl ⊢
    have hlen : nodes'.length = args.stk.nodes.length := by simp [nodes']
    have hold := h7.2.2.2.2.1
    set L := ProtocolDefinitions.leader args1.stk.extra.params.leader0
      args1.stk.nodes.length (args.view + 1) with hLdef
    have hLl : L < args.stk.nodes.length := by simpa [stk', hlen] using hl
    by_cases hL : L = dest
    · have hn' : stk'.nodes[L]! = some (nextNodeView' args) := by
        simp only [stk', nodes', hL]
        rw [getElem!_pos _ dest (by simpa using h9), List.getElem_set_self]
      rw [hn', Option.get!_some]
      intro hnv
      have hold' : ¬ args.node.nvrecv = true := by
        rw [h11, ← hL]
        exact hold ⟨hLl, by rw [hL]; exact h10, by rw [hsn1]; rfl⟩
      unfold nextNodeView' at hnv
      rcases mv_baseV_shape args with ⟨g, hb⟩ | ⟨d, c, l', hb⟩
      · simp only [hb] at hnv; exact hold' hnv
      · simp only [hb] at hnv
        obtain ⟨d2, c2, cr, src, msg, ps, hb2, hnew⟩ :=
          mv_nextNodeLocal_nvrecv _ _ _ _ _ hnv hold'
        simp only at hb2
        injection hb2 with e1 e2 e3
        subst e1 e2 e3
        have hb' := hb
        rw [hloc] at hb'
        rcases l with _ | t | ⟨cr0, src0, msg0, ps0⟩
        · simp only [baseV', JoinNetwork.baseTransitionAt] at hb'
          split_ifs at hb' <;> cases hb'
        · simp only [baseV', JoinNetwork.baseTransitionAt] at hb'
          cases hb'
        · obtain ⟨⟨m, hdec⟩, ed, ecr, esrc, emsg, eps, ec⟩ :=
              mv_baseV_message (h := hb')
          subst ed ecr esrc emsg eps
          rw [mv_impl_context_at] at ec
          subst ec
          have hq := (h18.1 _ (honestNode_iff_get!.2 ⟨h9, h10, rfl⟩)).2.2.2
            (MultiviewImplementation.checkEarlierPrepareCertificateImpl
                args.ca.qy args.view)
            (MultiviewImplementation.unsealImpl args.ca.qy
                args.view ctx.unseal_)
            epcertx
          have hevt : JoinProgram.eventFor args.view args.ca.codec.dec
              (EnumeratedNetwork.transitionEvent args.ca.crypto args.ca.tr.base) =
              EnumeratedNetwork.transitionEvent args.ca.crypto
                (EnumeratedNetwork.Transition.local_ d
                  ({ pp := MultiviewImplementation.preprepareContext
                      args.ca.qy args.view ctx,
                     checkEarlierPrepareCertificate :=
                       MultiviewImplementation.checkEarlierPrepareCertificateImpl args.ca.qy
                         args.view } : ViewAPI.Context)
                  (.message cr src msg ps)) := by
            rw [hloc]
            simp only [EnumeratedNetwork.transitionEvent, JoinProgram.eventFor,
                hdec, ite_true]
          rw [hevt] at hq
          have hns := hq.1.2 (by rw [← h11]; exact hnew)
          have hloc1' :
              args1.ca.tr.base = .local_ d ctx (.message cr src msg ps) := by
            rw [← h1]; exact hloc
          have hd1 : dest1 = d := by
            rw [hloc1'] at hloc1; injection hloc1 with e; exact e.symm
          subst hd1
          have hb1 := mv_baseV_next args.ca.crypto args.ca.codec args.ca.qy
            dest1 ctx cr src msg ps args.view m hdec
          rw [← hloc1', ← h1] at hb1
          rw [show args.view + 1 = args1.view from h2] at hb1
          rw [show args.ca = args1.ca from h1] at hb1
          rw [mv_impl_context_at] at hb1
          generalize hns' :
            (args.ca.qy.fn args.view).checkSendableNewViewMessage
            (MultiviewImplementation.checkEarlierPrepareCertificateImpl
                args.ca.qy args.view)
            (ViewAPI.checkViewProof
              (MultiviewImplementation.unsealImpl args.ca.qy args.view
                  ctx.unseal_)) () = ns at hns
          obtain ⟨⟨val, oc, pay⟩, rfl⟩ := Option.isSome_iff_exists.mp hns
          have hint : (MultiviewImplementation.preprepareContext args1.ca.qy
              args1.view ctx).interrupt () = .send val pay oc := by
            simp only [MultiviewImplementation.preprepareContext,
              MultiviewImplementation.interruptImpl, ← h2, ← h1]
            have hv1 : ¬ (args.view + 1 = 0) := by unfold View; omega
            simp only [hv1, ↓reduceIte, Nat.add_sub_cancel,
                       MultiviewImplementation.checkViewProofImpl,
              hns', Option.isSome_some, Option.get!_some]
          have hlead : dest1 = AbstractView.leader args1.stk.extra.params
              args1.stk.nodes.length := by
            rw [← hL, AbstractView.leader, hp1, ← h2]
          have :=
            mv_nextExtraView'_send_interrupt args1 dest1 ctx _ hloc1' _ hb1
            h13 h14 hsn1 hlead val pay oc hint
          simp only [stk1'] at hsn
          rw [Option.isNone_iff_eq_none] at hsn
          rw [hsn] at this; cases this
    · have hn' : stk'.nodes[L]! = args.stk.nodes[L]! := by
        simp only [stk', nodes']
        rw [getElem!_pos _ L (by simpa using hLl), getElem!_pos _ L hLl,
          List.getElem_set_ne (Ne.symm hL)]
      rw [hn'] at hsl ⊢
      exact hold ⟨hLl, hsl, by rw [hsn1]; rfl⟩
  · exact simple_invar_next2_node args args1 epcertx epcertx' id
      h1 h2 h3 h4 h5 h7
      dest ctx l hloc h9 h10 h11 dest1 ctx1 l1 hloc1 h13 h14 h15 hp1
        (.inr h16) h17 h18 h19

theorem establish_earlier_checks_well_formed {P M Nonce : Type}
    (args : NextArgs M P Nonce) (view : View)
    (h1 : Invar' args.pcall0 args.codec args.st) (h2 : QueryValidity args)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hloc : args.tr.base = .local_ dest ctx l)
    (h4 : dest < args.st.nodes.length) (h5 : args.st.nodes[dest]!.isSome = true)
    (qy : Query) (hqy : args.qy = some qy) (h7 : view > 0) :
    let epcertx := checkEarlierPrepareCertificateProxy args.pcall0 args.codec
      args.st.extra view
    EarlierUnsealWellFormedAt epcertx qy ctx view ∧
    EarlierInterruptWellFormedAt epcertx qy ctx view := by
  intro epcertx
  obtain ⟨v, rfl⟩ : ∃ v, view = v + 1 := ⟨view - 1, by unfold View at *; omega⟩
  have hvs := h1.1
  obtain ⟨hx, hn, hpv⟩ := hvs v
  have hqv := h2.2.1
  unfold QueryValidityHelper at hqv
  rw [hqy, hloc] at hqv
  have hlocal :=
    fun w => check_earlier_prepare_certificate_localization_state_aux
    args.pcall0 args.crypto args.cparams args.codec args.st dest _ qy w hvs hqv
  obtain ⟨hx', hq⟩ := hqv v
  simp only [AbstractView.spec, AbstractView.QueryValid,
      AbstractView.QueryValidHelper] at hq
  have hpv' : (Dafny.IMap.get args.st.extra v hx').params.view = v := hpv
  have hcomp : ∀ cert, AbstractView.privateCertificateValue
      (args.pcall0 (JoinProgram.codecAt args.codec v)).pcertx
      (checkEarlierPrepareCertificateProxy args.pcall0 args.codec
          args.st.extra v)
      (Dafny.IMap.get args.st.extra v hx').priv v cert = epcertx cert :=
    fun cert =>
      (mv_proxy_succ args.pcall0 args.codec args.st.extra v hx' cert).symm
  have hview : ∀ cert val, epcertx cert = some val → cert.view < v + 1 := by
    intro cert val he
    simp only [epcertx, checkEarlierPrepareCertificateProxy,
      checkEarlierPrepareCertificateProxyPriv] at he
    split_ifs at he with ha hb
    · unfold View at *; omega
  refine ⟨fun vproof => ?_, ?_⟩
  ·
    intro hres
    have hloc' :=
      hq.2.1.1 (checkEarlierPrepareCertificateProxy args.pcall0 args.codec
      args.st.extra v)
        (MultiviewImplementation.checkEarlierPrepareCertificateImpl qy (v+1))
        vproof
    simp only [hpv'] at hloc'
    have hl := hloc' (fun cert => (hlocal (v+1) cert).trans (hcomp cert).symm)
    have hv1 : ¬ (v + 1 = 0) := by unfold View; omega
    simp only [MultiviewImplementation.unsealImpl, hv1, ↓reduceIte,
      MultiviewImplementation.unsealImplNonzero,
        MultiviewImplementation.unsealImplHelper,
      MultiviewImplementation.unsealHelper2, Nat.add_sub_cancel] at hres ⊢
    generalize (qy.fn v).checkReceivedNewViewMessage
      (MultiviewImplementation.checkEarlierPrepareCertificateImpl qy (v + 1))
        vproof () = r
      at hres hl ⊢
    rcases r with _ | ⟨_ | ⟨val, c⟩⟩
    · simp at hres
    · simp at hres
    · simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        Option.isSome_some, Option.get!_some] at hres hl ⊢
      obtain ⟨hps, hpc⟩ := hl
      have hp := hpc (hps.2 trivial)
      generalize (args.pcall0 (JoinProgram.codecAt args.codec v)).vcertx _ _
          vproof = pc at hp hps
      rcases pc with _ | ⟨_ | c'⟩
      · simp at hps
      · simp at hp
      · simp only [Option.get!_some, Option.isSome_some,
          Option.isNone_some, true_implies,
          Bool.false_eq_true, false_implies, true_and] at hp
        obtain ⟨hc, hval⟩ := hp
        subst hc
        rw [hcomp] at hval
        exact ⟨hval.symm, hview _ _ hval.symm⟩
  ·
    have hv1 : ¬ (v + 1 = 0) := by unfold View; omega
    have hlen : dest < (ProofBuilder.nodesOverNat args.st.nodes v).length := by
      rw [mv_nodesOverNat_length]; exact h4
    have hsome :
        (ProofBuilder.nodesOverNat args.st.nodes v)[dest]!.isSome = true := by
      rw [mv_nodesOverNat_bang args.st.nodes v hn, Option.isSome_map]; exact h5
    have hok := (hq.1 _ (honestNode_iff_get!.2 ⟨hlen, hsome, rfl⟩)).2.2.2
      (MultiviewImplementation.checkEarlierPrepareCertificateImpl qy v)
      (MultiviewImplementation.unsealImpl qy v ctx.unseal_)
      (checkEarlierPrepareCertificateProxy args.pcall0 args.codec
          args.st.extra v)
    obtain ⟨hx1, -, -⟩ := hvs (v+1)
    have hcons := (h1.2.2.2 v hx' hx1).1.2.2.2.2.1
    simp
      only [EarlierInterruptWellFormedAt, MultiviewImplementation.interruptImpl,
      hv1, ite_false, Nat.add_sub_cancel]
    simp only [MultiviewImplementation.checkViewProofImpl] at ⊢
    have hshape : ∀ x : Option (ViewValue × Option ValueCertificate ×
          ViewProof),
        x = none ∨ ∃ a b c, x = some (a, b, c) := by
      intro x; rcases x with _ | ⟨a, b, c⟩
      · exact .inl rfl
      · exact .inr ⟨a, b, c, rfl⟩
    rcases hshape ((qy.fn v).checkSendableNewViewMessage
      (MultiviewImplementation.checkEarlierPrepareCertificateImpl qy v)
      (ViewAPI.checkViewProof
          (MultiviewImplementation.unsealImpl qy v ctx.unseal_)) ()) with
      hns | ⟨val, oc, pay, hns⟩
    · simp [hns]
    · simp only [hns] at hok ⊢
      simp only [Option.isSome_some, ite_true, Option.get!_some]
      intro hoc
      have hm := hok.2 rfl
      split at hm
      · obtain ⟨-, -, -, hm4⟩ := hm
        obtain ⟨_, hiff, heq, -, hsend⟩ := hm4 ⟨hlocal v, hcons⟩
        simp only [Option.get!_some] at hiff heq hsend
        have hpc := hiff.1 hoc
        have hc := heq hoc
        obtain ⟨-, hval⟩ := hsend hpc
        rw [hc, hpv', hcomp] at hval
        exact ⟨hval.symm, hview _ _ hval.symm⟩
      · exact hm.elim

theorem mv_imap_some {K V : Type} (m : K → Option V) (k : K) (v : V)
    (e : m k = some v) :
    ∃ h : Dafny.IMap.Mem m k, Dafny.IMap.get m k h = v := by
  refine ⟨by unfold Dafny.IMap.Mem; rw [e]; rfl, ?_⟩
  unfold Dafny.IMap.get; simp only [e, Option.get_some]

theorem mv_nextExtra'_params {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h1 : ViewsInState args.st) (view : View) :
    ∃ h : Dafny.IMap.Mem (nextExtra' args) view,
      (Dafny.IMap.get (nextExtra' args) view h).params.view = view := by
  obtain ⟨hx, hn, hv⟩ := h1 view
  unfold nextExtra'
  split
  next dest ctx l qy hb hq =>
    split_ifs with hd
    · have hm : Dafny.IMap.Mem args.st.nodes[dest]!.get! view := hn dest hd
      obtain ⟨h, e⟩ := mv_imap_some (nextExtraHelper' args ctx qy args.st.nodes
        args.st.nodes[dest]!.get!) view
        (nextExtraView' (mvArgsAt args qy args.st.nodes[dest]!.get! view hx))
          (by
          simp only [nextExtraHelper', hb, hq, hd, and_self, ite_true,
              hx, hm, dite_true]
          rfl)
      refine ⟨h, ?_⟩
      rw [e, mv_nextExtraView'_params]
      exact hv
    · exact ⟨hx, hv⟩
  · obtain ⟨h, e⟩ := mv_imap_some (nextExtraGlobal args) view
      (Dafny.IMap.get args.st.extra view hx) (by
        simp only [nextExtraGlobal, hx, dite_true])
    exact ⟨h, by rw [e]; exact hv⟩
  · exact ⟨hx, hv⟩

theorem mv_nextNodes'_views {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h1 : ViewsInState args.st) (view : View) :
    ViewsInNodes (nextNodes' args) view := by
  obtain ⟨hx, hn, hv⟩ := h1 view
  unfold nextNodes'
  split
  next dest ctx l qy hb hq =>
    split_ifs with hd
    · intro id ⟨hid, hs⟩
      have hid' : id < args.st.nodes.length := by simpa using hid
      by_cases he : id = dest
      · subst he
        rw [getElem!_pos _ id hid, List.getElem_set_self, Option.get!_some]
        have hm : Dafny.IMap.Mem args.st.nodes[id]!.get! view := hn id hd
        unfold Dafny.IMap.Mem
        simp only [nextNodesHelper', hb, hq, hd, and_self, ite_true,
          hx, hm, dite_true, Option.isSome_some]
      · rw [getElem!_pos _ id hid, List.getElem_set_ne (Ne.symm he)] at hs ⊢
        rw [← getElem!_pos args.st.nodes id hid'] at hs ⊢
        exact hn id ⟨hid', hs⟩
    · exact hn
  · exact hn

theorem mv_viewsInState_next' {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h1 : ViewsInState args.st) : ViewsInState (next' args) := by
  have hE := mv_nextExtra'_params args h1
  have hN := mv_nextNodes'_views args h1
  unfold next'
  split_ifs
  · exact h1
  · split
    next g hb =>
      cases g
      · exact fun v => ⟨(hE v).1, (h1 v).2.1, (hE v).2⟩
      · exact fun v => ⟨(hE v).1, (h1 v).2.1, (hE v).2⟩
      · exact h1
    · exact fun v => ⟨(hE v).1, hN v, (hE v).2⟩

theorem mv_vsi1_frame {P M : Type} (epcertx : ValueCertificate →
        Option ViewValue) (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M))
    (stk stk' : AbstractView.State P) (view : View)
    (hn : stk'.nodes = stk.nodes) (hd : stk'.delay = stk.delay)
    (hx : stk'.extra = stk.extra) (ht : stk.time ≤ stk'.time)
    (htd : stk.extra.vdeadline.isSome = true → stk'.time ≤
        stk.extra.vdeadline.get! + 1)
    (h : ViewStateInvar1 epcertx pcall0 stk codec view) :
    ViewStateInvar1 epcertx pcall0 stk' codec view := by
  obtain ⟨n, d, t, x, nodes⟩ := stk'
  obtain ⟨n0, d0, t0, x0, nodes0⟩ := stk
  simp only at hn hd hx ht htd ⊢
  subst hn hd hx
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h
  refine ⟨a1, a2, a3, a4, a5, fun hv => ?_, fun id hid => ?_⟩
  · obtain ⟨b1, b2, b3⟩ := a6 hv
    exact ⟨b1, by simp only at b2 ⊢; unfold Time at *; omega, htd hv⟩
  · obtain ⟨c1, c2, c3, c4, c5⟩ := a7 id hid
    exact ⟨c1, c2, le_trans c3 ht, c4, c5⟩

theorem mv_vsi2_frame {P M : Type} (epcertx : ValueCertificate →
        Option ViewValue) (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M))
    (stk stk' stk1 stk1' : AbstractView.State P) (view : View)
    (hn : stk'.nodes = stk.nodes) (hx : stk'.extra = stk.extra)
    (hn1 : stk1'.nodes = stk1.nodes) (hx1 : stk1'.extra = stk1.extra)
    (h : ViewStateInvar2 epcertx pcall0 stk stk1 codec view) :
    ViewStateInvar2 epcertx pcall0 stk' stk1' codec view := by
  obtain ⟨n, d, t, x, nodes⟩ := stk'
  obtain ⟨n0, d0, t0, x0, nodes0⟩ := stk
  obtain ⟨n1, d1, t1, x1, nodes1⟩ := stk1'
  obtain ⟨n10, d10, t10, x10, nodes10⟩ := stk1
  simp only at hn hx hn1 hx1 ⊢
  subst hn hx hn1 hx1
  exact h

theorem mv_nextExtraView'_priv {P M Nonce : Type} (a : NextArgs' P M Nonce) :
    (nextExtraView' a).priv = a.stk.extra.priv ∨
    AbstractView.CheckCertificateMonotonic
      (a.ca.pcall0 (JoinProgram.codecAt a.ca.codec a.view))
      a.stk.extra.priv (nextExtraView' a).priv := by
  unfold nextExtraView'
  split
  · dsimp only
    split_ifs
    · have hshape : (∃ g, baseV' a.ca.crypto a.ca.codec a.ca.tr.base a.ca.qy
          a.view = .global g) ∨
          ∃ d c l, baseV' a.ca.crypto a.ca.codec a.ca.tr.base a.ca.qy a.view =
            .local_ d c l := by
        rcases baseV' a.ca.crypto a.ca.codec a.ca.tr.base a.ca.qy
            a.view with g | ⟨d, c, l⟩
        · exact .inl ⟨g, rfl⟩
        · exact .inr ⟨d, c, l, rfl⟩
      rcases hshape with ⟨g, hb⟩ | ⟨d, c, l, hb⟩
      · left; simp only [hb, AbstractView.nextExtra]; rfl
      · simp only [hb, AbstractView.nextExtra]
        split_ifs with hc
        · exact .inr hc
        · exact .inl rfl
    · exact .inl rfl
  · exact .inl rfl

theorem mv_proxy_privs {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (ex ex' : ExtraState P)
    (view : View) (h : extraPrivs ex' = extraPrivs ex) :
    checkEarlierPrepareCertificateProxy pcall0 codec ex' view =
      checkEarlierPrepareCertificateProxy pcall0 codec ex view := by
  unfold checkEarlierPrepareCertificateProxy
  simp only [h]

theorem mv_proxy_monotonic {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (ex ex' : ExtraState P) (view : View)
    (h : ∀ v (hv : Dafny.IMap.Mem ex v), ∃ hv' : Dafny.IMap.Mem ex' v,
      (Dafny.IMap.get ex' v hv').priv = (Dafny.IMap.get ex v hv).priv ∨
      AbstractView.CheckPrepareCertificateMonotonic
        (pcall0 (JoinProgram.codecAt codec v)).pcertx
        (Dafny.IMap.get ex v hv).priv (Dafny.IMap.get ex' v hv').priv) :
    AbstractView.CheckEarlierPrepareCertificateMonotonic
      (checkEarlierPrepareCertificateProxy pcall0 codec ex view)
      (checkEarlierPrepareCertificateProxy pcall0 codec ex' view) := by
  intro pcert hs
  have hpriv : ∀ (e : ExtraState P) (hv : Dafny.IMap.Mem e pcert.view),
      ∃ hp : Dafny.IMap.Mem (extraPrivs e) pcert.view,
        Dafny.IMap.get (extraPrivs e) pcert.view hp =
          (Dafny.IMap.get e pcert.view hv).priv := by
    intro e hv
    have he : extraPrivs e pcert.view =
        some (Dafny.IMap.get e pcert.view hv).priv := by
      unfold extraPrivs; exact dite_eq_left_of_eq_true (eq_true hv)
    exact ⟨by unfold Dafny.IMap.Mem; rw [he]; rfl,
      by unfold Dafny.IMap.get; simp only [he, Option.get_some]; rfl⟩
  by_cases hm : Dafny.IMap.Mem ex pcert.view
  · obtain ⟨hm', hor⟩ := h pcert.view hm
    obtain ⟨hp, hg⟩ := hpriv ex hm
    obtain ⟨hp', hg'⟩ := hpriv ex' hm'
    simp only [checkEarlierPrepareCertificateProxy, hp, hp', not_true_eq_false,
      dite_false, hg, hg', checkEarlierPrepareCertificateProxyPriv] at hs ⊢
    split_ifs at hs ⊢
    · rfl
    · rcases hor with e | hmono
      · rw [e]
      · exact (hmono pcert hs).symm
  · have : ¬ Dafny.IMap.Mem (extraPrivs ex) pcert.view := by
      intro hp
      apply hm
      unfold Dafny.IMap.Mem extraPrivs at hp
      split at hp
      · assumption
      · simp at hp
    simp only [checkEarlierPrepareCertificateProxy, this, not_false_eq_true,
        dite_true] at hs
    simp at hs

theorem mv_next'_frame {M P Nonce : Type} (args : NextArgs M P Nonce)
    (hns : ¬ ∃ dest ctx l q, args.tr.base = .local_ dest ctx l ∧
      args.qy = some q ∧
      dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true) :
    (next' args).nodes = args.st.nodes ∧ (next' args).delay = args.st.delay ∧
    args.st.time ≤ (next' args).time ∧ (next' args).time ≤ args.st.time + 1 ∧
    ((next' args).time ≠ args.st.time → TickOk args.st) ∧
    (∀ v (hv : Dafny.IMap.Mem args.st.extra v), ∃ hv' : Dafny.IMap.Mem
      (next' args).extra v, Dafny.IMap.get (next' args).extra v hv' =
        Dafny.IMap.get args.st.extra v hv) := by
  have hsame : ∀ v (hv : Dafny.IMap.Mem args.st.extra v), ∃ hv' :
      Dafny.IMap.Mem args.st.extra v,
      Dafny.IMap.get args.st.extra v hv' = Dafny.IMap.get args.st.extra v hv :=
    fun v hv => ⟨hv, rfl⟩
  have hglob : ∀ v (hv : Dafny.IMap.Mem args.st.extra v),
      ∃ hv' : Dafny.IMap.Mem (nextExtraGlobal args) v,
        Dafny.IMap.get (nextExtraGlobal args) v hv' =
          Dafny.IMap.get args.st.extra v hv := by
    intro v hv
    obtain ⟨h, e⟩ := mv_imap_some (nextExtraGlobal args) v
      (Dafny.IMap.get args.st.extra v hv) (by
        simp only [nextExtraGlobal, hv, dite_true])
    exact ⟨h, e⟩
  unfold next'
  split_ifs with htk
  · exact ⟨rfl, rfl, le_refl _, Nat.le_succ _, fun h => absurd rfl h, hsame⟩
  · split
    next g hb =>
      have hE : nextExtra' args =
          nextExtraGlobal args := by simp only [nextExtra', hb]
      cases g
      · refine ⟨rfl, rfl, le_refl _, Nat.le_succ _, fun h => absurd rfl h, ?_⟩
        simp only [hE]; exact hglob
      · refine ⟨rfl, rfl, Nat.le_succ _, le_refl _, fun _ => ?_, ?_⟩
        · by_contra hc; exact htk ⟨by rw [hb]; trivial, hc⟩
        · simp only [hE]; exact hglob
      · exact ⟨rfl, rfl, le_refl _, Nat.le_succ _, fun h => absurd rfl h, hsame⟩
    next dest ctx l hb =>
      have hE : nextExtra' args = args.st.extra ∧
          nextNodes' args = args.st.nodes := by
        rcases hq : args.qy with _ | q
        · refine ⟨?_, ?_⟩ <;> simp only [nextExtra', nextNodes', hb, hq]
        · have hv : ¬ (dest < args.st.nodes.length ∧
              args.st.nodes[dest]!.isSome = true) :=
            fun hv => hns ⟨dest, ctx, l, q, hb, hq, hv⟩
          refine ⟨?_, ?_⟩ <;> simp only [nextExtra', nextNodes', hb, hq, hv,
                  ↓reduceIte]
      refine ⟨hE.2, rfl, le_refl _, Nat.le_succ _, fun h => absurd rfl h, ?_⟩
      simp only [hE.1]; exact fun v hv => ⟨hv, trivial⟩

theorem mv_next'_step {M P Nonce : Type} (args : NextArgs M P Nonce)
    (h1 : ViewsInState args.st) (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (q : Query)
    (hb : args.tr.base = .local_ dest ctx l) (hq : args.qy = some q)
    (hd : dest < args.st.nodes.length)
    (hds : args.st.nodes[dest]!.isSome = true) :
    (next' args).stable = args.st.stable ∧ (next' args).delay = args.st.delay ∧
    (next' args).time = args.st.time ∧
    (∀ v (hv : Dafny.IMap.Mem args.st.extra v), ∃ hv' : Dafny.IMap.Mem
      (next' args).extra v, Dafny.IMap.get (next' args).extra v hv' =
        nextExtraView' (mvArgsAt args q args.st.nodes[dest]!.get! v hv)) ∧
    (∀ v (hv : Dafny.IMap.Mem args.st.extra v),
      ProofBuilder.nodesOverNat (next' args).nodes v =
        (ProofBuilder.nodesOverNat args.st.nodes v).set dest (some
              (nextNodeView' (mvArgsAt args q args.st.nodes[dest]!.get! v hv))))
            := by
  have hN : next' args =
      { args.st with extra := nextExtra' args, nodes := nextNodes' args } := by
    unfold next'
    simp only [hb, false_and, ↓reduceIte]
  have hE : nextExtra' args = nextExtraHelper' args ctx q args.st.nodes
      args.st.nodes[dest]!.get! := by
    simp only [nextExtra', hb, hq, hd, hds, and_self, ite_true]
  have hNs : nextNodes' args = args.st.nodes.set dest
      (some (nextNodesHelper' args ctx q args.st.nodes[dest]!.get!)) := by
    simp only [nextNodes', hb, hq, hd, hds, and_self, ite_true]
  rw [hN]
  refine ⟨rfl, rfl, rfl, fun v hv => ?_, fun v hv => ?_⟩
  · have hm : Dafny.IMap.Mem args.st.nodes[dest]!.get! v :=
        (h1 v).2.1 dest ⟨hd, hds⟩
    simp only [hE]
    exact mv_imap_some _ v _ (by
      simp only [nextExtraHelper', hb, hq, hd, hds, and_self, ite_true,
          hv, hm, dite_true]
      rfl)
  · have hm : Dafny.IMap.Mem args.st.nodes[dest]!.get! v :=
        (h1 v).2.1 dest ⟨hd, hds⟩
    simp only [hNs]
    apply List.ext_getElem
    · simp [ProofBuilder.nodesOverNat]
    · intro i hi1 hi2
      have hi : i < args.st.nodes.length := by
        simpa [ProofBuilder.nodesOverNat] using hi1
      simp only [ProofBuilder.nodesOverNat, Dafny.Seq.getElem_gen,
          Fin.getElem_fin]
      by_cases he : i = dest
      · subst he
        simp only [List.getElem_set_self]
        have hm' :
            Dafny.IMap.Mem (nextNodesHelper' args ctx q args.st.nodes[i]!.get!)
            v := by
          unfold Dafny.IMap.Mem
          simp only [nextNodesHelper', hb, hq, hd, hds, and_self, ite_true,
            hv, hm, dite_true, Option.isSome_some]
        simp only [hm', dite_true]
        congr 1
        unfold Dafny.IMap.get
        simp only [nextNodesHelper', hb, hq, hd, hds, and_self, ite_true,
          hv, hm, dite_true, Option.get_some]
        rfl
      · rw [List.getElem_set_ne (Ne.symm he), List.getElem_set_ne (Ne.symm he)]
        simp only [Dafny.Seq.getElem_gen]

theorem simple_invar_next_view {P M Nonce : Type}
    (args : NextArgs M P Nonce) (view : View)
    (h1 : Invar' args.pcall0 args.codec args.st) (h2 : QueryValidity args)
    (h3 : ViewsInState (next' args)) :
    InvarHelperAt' args.pcall0 args.codec (next' args) view := by
  intro h0' h1'
  obtain ⟨hx, hn, hpv⟩ := h1.1 view
  obtain ⟨hx1, hn1, hpv1⟩ := h1.1 (view+1)
  obtain ⟨hx2, -, -⟩ := h1.1 (view+1+1)
  have hI := h1.2.2.2 view hx hx1
  have hI1 := h1.2.2.2 (view+1) hx1 hx2
  by_cases hstep : ∃ dest ctx l q, args.tr.base = .local_ dest ctx l ∧
      args.qy = some q ∧
      dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true
  · obtain ⟨dest, ctx, l, q, hb, hq, hd, hds⟩ := hstep
    obtain ⟨hS, hD, hT, hE, hNo⟩ :=
        mv_next'_step args h1.1 dest ctx l q hb hq hd hds
    have hqv : ProofBuilder.TreeOverNatQueryValid (@AbstractView.spec P M Nonce)
        args.crypto args.codec args.pcall0 args.st
        dest (EnumeratedNetwork.transitionEvent args.crypto args.tr.base) q := by
      have := h2.2.1
      unfold QueryValidityHelper at this
      revert this
      rw [hq]
      generalize EnumeratedNetwork.transitionEvent args.crypto args.tr.base = evt
      rw [hb]
      exact id
    have hlocal :=
      fun w => check_earlier_prepare_certificate_localization_state_aux
      args.pcall0
      args.crypto args.cparams args.codec args.st dest _ q w h1.1 hqv
    have hmono : AbstractView.CheckEarlierPrepareCertificateMonotonic
        (checkEarlierPrepareCertificateProxy args.pcall0 args.codec
            args.st.extra view)
        (checkEarlierPrepareCertificateProxy args.pcall0 args.codec
            (next' args).extra view) := by
      apply mv_proxy_monotonic
      intro v hv
      obtain ⟨hv', e⟩ := hE v hv
      refine ⟨hv', ?_⟩
      rw [e]
      rcases mv_nextExtraView'_priv
          (mvArgsAt args q args.st.nodes[dest]!.get! v hv) with h | h
      · exact .inl h
      · exact .inr h.1
    have hnode : ∀ v (hv : Dafny.IMap.Mem args.st.extra v),
        dest < (ProofBuilder.nodesOverNat args.st.nodes v).length ∧
        (ProofBuilder.nodesOverNat args.st.nodes v)[dest]!.isSome = true ∧
        (mvArgsAt args q args.st.nodes[dest]!.get! v hv).node =
          (ProofBuilder.nodesOverNat args.st.nodes v)[dest]!.get! := by
      intro v hv
      have hb' := mv_nodesOverNat_bang args.st.nodes v (h1.1 v).2.1 dest
      refine ⟨by rw [mv_nodesOverNat_length]; exact hd, by rw [hb',
                                                            Option.isSome_map];
                                                            exact hds,
        ?_⟩
      rw [hb']
      rcases hnd : args.st.nodes[dest]! with _ | m
      · rw [hnd] at hds; cases hds
      · rfl
    have hqa : ∀ v (hv : Dafny.IMap.Mem args.st.extra v),
        let a := mvArgsAt args q args.st.nodes[dest]!.get! v hv
        let evt := EnumeratedNetwork.transitionEvent a.ca.crypto a.ca.tr.base
        let evtv := JoinProgram.eventFor a.view a.ca.codec.dec evt
        let vcodec := JoinProgram.codecAt a.ca.codec a.view
        AbstractView.QueryValidHelper (a.ca.pcall0 vcodec) a.ca.crypto
          vcodec a.stk dest evtv (a.ca.qy.fn a.view) := by
      intro v hv
      obtain ⟨_, hqq⟩ := hqv v
      exact hqq
    have hearly := fun (hpos : view > 0) =>
      establish_earlier_checks_well_formed args view h1 h2 dest ctx l hb
          hd hds q hq hpos
    obtain ⟨hv0', he0⟩ := hE view hx
    obtain ⟨hv1', he1⟩ := hE (view+1) hx1
    have r1 :=
      simple_invar_next1 (mvArgsAt args q args.st.nodes[dest]!.get! view hx)
      (checkEarlierPrepareCertificateProxy args.pcall0 args.codec
          args.st.extra view)
      (checkEarlierPrepareCertificateProxy args.pcall0 args.codec
          (next' args).extra view)
      hI.1 dest ctx l hb (hnode view hx).1 (hnode view hx).2.1
        (hnode view hx).2.2 (.inr hmono)
      (hlocal view) (fun hp => (hearly hp).1)
        (fun hp => (hearly hp).2) (hqa view hx)
    have r2 :=
      simple_invar_next2 (mvArgsAt args q args.st.nodes[dest]!.get! view hx)
      (mvArgsAt args q args.st.nodes[dest]!.get! (view+1) hx1)
      (checkEarlierPrepareCertificateProxy args.pcall0 args.codec
          args.st.extra view)
      (checkEarlierPrepareCertificateProxy args.pcall0 args.codec
          args.st.extra (view+1))
      (checkEarlierPrepareCertificateProxy args.pcall0 args.codec
          (next' args).extra view)
      rfl rfl rfl (by simp only [mvArgsAt, mv_nodesOverNat_length])
        hI.1 hI1.1 hI.2
      dest ctx l hb (hnode view hx).1 (hnode view hx).2.1 (hnode view hx).2.2
      dest ctx l hb (hnode (view+1) hx1).1 (hnode (view+1) hx1).2.1
        (hnode (view+1) hx1).2.2
      hmono (hlocal view) (hqa view hx) (hqa (view+1) hx1)
    have hk : ∀ (v : View) (hv : Dafny.IMap.Mem args.st.extra v)
        (hv' : Dafny.IMap.Mem (next' args).extra v),
        (⟨(next' args).stable, (next' args).delay, (next' args).time,
          Dafny.IMap.get (next' args).extra v hv',
          ProofBuilder.nodesOverNat (next' args).nodes v⟩ :
            AbstractView.State P) =
        { (mvArgsAt args q args.st.nodes[dest]!.get! v hv).stk with
          extra :=
              nextExtraView' (mvArgsAt args q args.st.nodes[dest]!.get! v hv),
          nodes :=
            (mvArgsAt args q args.st.nodes[dest]!.get! v hv).stk.nodes.set dest
            (some (nextNodeView'
                (mvArgsAt args q args.st.nodes[dest]!.get! v hv))) } := by
      intro v hv hv'
      obtain ⟨_, ev⟩ := hE v hv
      apply mv_state_eq
      · exact hS
      · exact hD
      · exact hT
      · exact ev
      · exact hNo v hv
    simp only
    rw [hk view hx h0', hk (view+1) hx1 h1']
    exact ⟨r1, r2⟩
  · obtain ⟨hN, hD, hT1, hT2, hTk, hX⟩ := mv_next'_frame args hstep
    have hpr : extraPrivs (next' args).extra = extraPrivs args.st.extra := by
      funext v
      obtain ⟨hv, -, -⟩ := h1.1 v
      obtain ⟨hv', e⟩ := hX v hv
      unfold extraPrivs
      rw [dite_eq_left_of_eq_true (eq_true hv), dite_eq_left_of_eq_true
          (eq_true hv'), e]
    have hep := mv_proxy_privs args.pcall0 args.codec args.st.extra
        (next' args).extra view hpr
    obtain ⟨hv0', e0⟩ := hX view hx
    obtain ⟨hv1', e1⟩ := hX (view+1) hx1
    simp only
    rw [hep]
    refine ⟨mv_vsi1_frame _ _ _ _ _ view (by simp only [hN]) hD e0 hT1 ?_ hI.1,
      mv_vsi2_frame _ _ _ _ _ _ _ view (by simp only [hN]) e0
        (by simp only [hN]) e1 hI.2⟩
    intro hvd
    by_cases ht : (next' args).time = args.st.time
    · rw [ht]; exact (hI.1.2.2.2.2.2.1 hvd).2.2
    · have htk := (hTk ht).1 view hx hvd
      simp only at hvd ⊢
      unfold Time at *; omega

theorem mv_baseV_far {M Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (q : Query)
    (dest : Nat) (ctx : MultiviewAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (k : View)
    (hk : k ≥ (MultiviewImplementation.context codec
      (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)) q
        ctx).iter.headD 0 + 3) :
    baseV' crypto codec (.local_ dest ctx l) q k = .global .noop ∨
      ∃ c t, l = .timeout t ∧ baseV' crypto codec (.local_ dest ctx l) q k =
        .local_ dest c (.timeout t) := by
  unfold baseV'
  cases l with
  | timeout t => exact .inr ⟨_, t, rfl, rfl⟩
  | interrupt =>
    left
    simp only [EnumeratedNetwork.transitionEvent, MultiviewImplementation.context] at hk ⊢
    simp only [JoinNetwork.baseTransitionAt]
    simp only [List.headD_cons] at hk
    split_ifs with h1 h2 <;> simp_all
  | message cr src msg ps =>
    left
    simp only [EnumeratedNetwork.transitionEvent, MultiviewImplementation.context] at hk ⊢
    simp only [JoinNetwork.baseTransitionAt]
    rcases hd : codec.dec msg with _ | ⟨v, m⟩
    · simp only [hd] at hk ⊢
      simp
    · simp only [hd, List.headD_cons] at hk ⊢
      have hv : ¬ v = k := by unfold View at *; omega
      simp only [hv, ↓reduceIte]
      have hnot : k ∉ (if [v, v+1].length = (JoinProgram.setOf_ [v, v+1]).card then [v, v+1]
          else []) := by
        split
        · simp; unfold View at *; omega
        · simp
      simp only [hnot, ↓reduceIte]

theorem mv_nextNodeLocal_timeout_vproof {Private Message Nonce : Type}
    (pcall : AbstractView.PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : AbstractView.StateProxy Private)
    (tr : AbstractView.Transition Private Nonce)
    (d : Nat) (c : ViewAPI.Context) (t : Time)
    (hb : tr.base = .local_ d c (.timeout t)) :
    (AbstractView.nextNodeLocal pcall crypto codec st tr).vproof =
      st.node.vproof := by
  rw [mv_perf_nextNodeLocal_vproof,
      mv_perf_nextNodeViewProof_timeout pcall crypto codec st tr d c t hb]

theorem simple_invar_next_existsDormantView {P M Nonce : Type}
    (args : NextArgs M P Nonce) (h1 : Invar' args.pcall0 args.codec args.st)
    (h2 : QueryValidity args) : ExistsDormantView (next' args).nodes := by
  obtain ⟨v0, hd0⟩ := h1.2.1
  have hvs := h1.1
  have hn : (next' args).nodes = args.st.nodes ∨
      (next' args).nodes = nextNodes' args := by
    unfold next'
    split_ifs
    · exact .inl rfl
    · split
      next g _ => cases g <;> exact .inl rfl
      · exact .inr rfl
  have hsame : nextNodes' args = args.st.nodes ∨
      ∃ dest ctx l q, args.tr.base = .local_ dest ctx l ∧ args.qy = some q ∧
        dest < args.st.nodes.length ∧ args.st.nodes[dest]!.isSome = true ∧
        nextNodes' args = args.st.nodes.set dest
          (some (nextNodesHelper' args ctx q args.st.nodes[dest]!.get!)) := by
    unfold nextNodes'
    split
    next dest ctx l q hb hq =>
      split_ifs with hd
      · exact .inr ⟨dest, ctx, l, q, hb, hq, hd.1, hd.2, rfl⟩
      · exact .inl rfl
    · exact .inl rfl
  rcases hn with hn | hn
  · exact ⟨v0, by rw [hn]; exact hd0⟩
  rcases hsame with hs | ⟨dest, ctx, l, q, hb, hq, hd, hds, hs⟩
  · exact ⟨v0, by rw [hn, hs]; exact hd0⟩
  set B := (MultiviewImplementation.context args.codec
      (EnumeratedNetwork.transitionEvent args.crypto (.local_ dest ctx l)) q
        ctx).iter.headD 0 + 3
  refine ⟨max v0 B, fun v' hv' id ⟨hid, hsid, hm⟩ => ?_⟩
  rw [hn, hs] at hid hsid hm ⊢
  have hid' : id < args.st.nodes.length := by simpa using hid
  have hv0 : v' ≥ v0 := le_trans (le_max_left _ _) hv'
  have hvB : v' ≥ B := le_trans (le_max_right _ _) hv'
  by_cases he : id = dest
  · subst he
    rw [getElem!_pos _ id hid, List.getElem_set_self, Option.get!_some] at hm ⊢
    obtain ⟨hx, hnv, _⟩ := hvs v'
    have hmv : Dafny.IMap.Mem args.st.nodes[id]!.get! v' := hnv id ⟨hd, hds⟩
    have hk : Dafny.IMap.Mem args.st.extra v' ∧
        Dafny.IMap.Mem args.st.nodes[id]!.get! v' := ⟨hx, hmv⟩
    have e : nextNodesHelper' args ctx q args.st.nodes[id]!.get! v' = some
          (nextNodeView' (mvArgsAt args q args.st.nodes[id]!.get! v' hx)) := by
      simp only [nextNodesHelper', hb, hq, hd, hds, and_self,
          ite_true, hk, dite_true]
      rfl
    rw [e, Option.get!_some]
    have hdorm := hd0 v' hv0 id ⟨hd, hds, hmv⟩
    have hB := mv_baseV_far args.crypto args.codec q id ctx l v' hvB
    rw [← hb] at hB
    unfold nextNodeView'
    simp only [mvArgsAt]
    rcases hB with hB | ⟨c, t, -, hB⟩
    · simp only [hB]; exact hdorm
    · simp only [hB]
      rw [mv_nextNodeLocal_timeout_vproof _ _ _ _ _ id c t (by rfl)]
      exact hdorm
  · rw [getElem!_pos _ id hid, List.getElem_set_ne (Ne.symm he)] at hsid hm ⊢
    rw [← getElem!_pos args.st.nodes id hid'] at hsid hm ⊢
    exact hd0 v' hv0 id ⟨hid', hsid, hm⟩

theorem mv_next'_honest {M P Nonce : Type} (args : NextArgs M P Nonce) :
    (next' args).nodes.length = args.st.nodes.length ∧
    AbstractMultiview.seqHonest (next' args).nodes =
      AbstractMultiview.seqHonest args.st.nodes := by
  have hN : nextNodes' args = args.st.nodes ∨
      ∃ dest n, dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true ∧
        nextNodes' args = args.st.nodes.set dest (some n) := by
    unfold nextNodes'
    split
    · split_ifs with hd
      · exact .inr ⟨_, _, hd.1, hd.2, rfl⟩
      · exact .inl rfl
    · exact .inl rfl
  have hn : (next' args).nodes = args.st.nodes ∨
      (next' args).nodes = nextNodes' args := by
    unfold next'
    split_ifs
    · exact .inl rfl
    · split
      next g _ => cases g <;> exact .inl rfl
      · exact .inr rfl
  have key : ∀ l : List (Option Node), (l = args.st.nodes ∨
      ∃ dest n, dest < args.st.nodes.length ∧
        args.st.nodes[dest]!.isSome = true ∧
        l = args.st.nodes.set dest (some n)) →
      l.length = args.st.nodes.length ∧
      AbstractMultiview.seqHonest l =
        AbstractMultiview.seqHonest args.st.nodes := by
    rintro l (rfl | ⟨dest, n, hd, hs, rfl⟩)
    · exact ⟨rfl, rfl⟩
    · refine ⟨by simp, ?_⟩
      apply List.ext_getElem
      · simp [AbstractMultiview.seqHonest, EnumeratedNetwork.honestNodes]
      · intro i h1 h2
        simp only [AbstractMultiview.seqHonest, EnumeratedNetwork.honestNodes,
            List.getElem_map]
        by_cases he : i = dest
        · subst he
          rw [getElem!_pos _ i hd] at hs
          simp [hs]
        · rw [List.getElem_set_ne (Ne.symm he)]
  rcases hn with hn | hn <;> rw [hn]
  · exact key _ (.inl rfl)
  · exact key _ hN

theorem simple_invar_next {P M Nonce : Type} (args : NextArgs M P Nonce)
    (h1 : Invar' args.pcall0 args.codec args.st) (h2 : QueryValidity args) :
    Invar' args.pcall0 args.codec (next' args) := by
  have hvs := mv_viewsInState_next' args h1.1
  obtain ⟨-, hh⟩ := mv_next'_honest args
  refine ⟨hvs, simple_invar_next_existsDormantView args h1 h2, ?_,
    fun v => simple_invar_next_view args v h1 h2 hvs⟩
  rw [hh]; exact h1.2.2.1

end MultiviewRestriction
