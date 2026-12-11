import Lib4.SlotMultiview.NodeNext

open Runtime (NodeID)
open ProtocolDefinitions (ViewValue ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace SlotMultiviewRestriction

theorem round_extra_mono_at {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (stk : AbstractEphemeralBroadcast.State P)
    (trk : AbstractEphemeralBroadcast.Transition P Nonce)
    (dest : NodeID) (kctx : EphemeralBroadcastAPI.Context)
    (l0 : EnumeratedNetwork.LocalTransition Nonce) (hb : trk.base = .local_ dest kctx l0)
    (hreq : dest < stk.nodes.length ∧ stk.nodes[dest]!.isSome = true) :
    let x' := AbstractEphemeralBroadcast.nextBase (pcall0 codec)
      crypto codec stk trk
    AbstractEphemeralBroadcast.CheckCertificateMonotonic
      (pcall0 codec).certx stk.extra.priv x'.priv ∧
    AbstractEphemeralBroadcast.CheckCertificateMonotonic
      (pcall0 codec).ccertx stk.extra.priv x'.priv := by
  obtain ⟨b, a⟩ := trk
  simp only at hb
  subst hb
  have hr :=
      round_extra_step pcall0 crypto codec stk ⟨.local_ dest kctx l0, a⟩ hreq
  simp only at hr
  exact ⟨hr.2.1, hr.2.2.1⟩

theorem privCertAt_mem {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (Message M)) (priv : Private P) (e kind : Nat)
    (cert : ValueCertificate) (h : Dafny.IMap.Mem priv.extra e) :
    privCertAt pcall0 codec priv e kind cert =
      if kind = 0 then (pCallAt pcall0 codec e).certx
                        (Dafny.IMap.get priv.extra e h).priv cert
      else (pCallAt pcall0 codec e).ccertx (Dafny.IMap.get priv.extra e h).priv
                        cert := by
  unfold privCertAt
  split
  · rename_i hn; exact absurd h hn
  · rfl

theorem nextPriv_is {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : QueryMatchesDest st tr qy) (h3 : HonestDest st tr) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    AbstractSlotMultiview.nextPriv (interpretPrivateCall pcall0 codec)
        (aState codec st) (aTr pcall0 cparams crypto codec st tr qy) =
      interpretPrivate st' := by
  dsimp only
  have hqm := h2
  have hc :=
      fun e => epochTr_cases pcall0 cparams crypto codec st tr qy e hqm h3
  have hloc :
      match tr.base with | .local_ _ _ _ => True | .global _ => False := by
    obtain ⟨base, abs⟩ := tr
    cases base with
    | global g => exact h3
    | local_ _ _ _ => trivial
  have hmono :
      AbstractSlotMultiview.CertxMonotonic (interpretPrivateCall pcall0 codec)
      (interpretPrivate st)
        (interpretPrivate (simNext pcall0 cparams crypto codec st tr qy)) := by
    intro e kind cert hs
    have he : Dafny.IMap.Mem st.extra e := by
      by_contra hne
      simp [interpretPrivateCall, privateCertx, privCertAt,
          interpretPrivate, hne] at hs
    obtain ⟨he', hx⟩ :=
        step_extra_local pcall0 cparams crypto codec st tr qy e hloc he
    show privCertAt pcall0 codec
      (interpretPrivate (simNext pcall0 cparams crypto codec st tr qy)) e
      kind cert = privCertAt pcall0 codec (interpretPrivate st) e kind cert
    have hs' :
        (privCertAt pcall0 codec (interpretPrivate st) e kind cert).isSome =
        true := hs
    rw [privCertAt_mem pcall0 codec _ e kind cert he] at hs'
    rw [privCertAt_mem pcall0 codec _ e kind cert he', privCertAt_mem pcall0
        codec _ e kind cert he]
    simp only [interpretPrivate] at hs' ⊢
    rw [hx]
    obtain ⟨base, abs⟩ := tr
    cases base with
    | global g => exact h3.elim
    | local_ dest ctx l =>
      obtain ⟨q, rfl, hcase⟩ := hc e
      rcases hcase with ⟨hb, -⟩ | ⟨hb, -⟩
      · simp only [epochExtraNext, hb]
      · have hd : HonestAt st dest := h3
        obtain ⟨_, hlen, hnodes⟩ := epoch_nodes st e h1
        have hdn := hnodes dest hd.1
        simp only [hd.2, ↓reduceIte] at hdn
        obtain ⟨_, hdn⟩ := hdn
        have hreq : dest < (epochSt st e he).nodes.length ∧
            (epochSt st e he).nodes[dest]!.isSome = true :=
          ⟨hlen ▸ hd.1, by rw [hdn]; rfl⟩
        obtain ⟨m1, m2⟩ :=
          round_extra_mono_at pcall0 crypto (JoinProgram.codecAt codec e)
          (epochSt st e he) _ _ _ _ hb hreq
        simp only [epochExtraNext, hb]
        split_ifs at hs' ⊢ with hk
        · exact (m1 cert hs').symm
        · exact (m2 cert hs').symm
  simp only [AbstractSlotMultiview.nextPriv]
  split_ifs with hh
  · rfl
  · exact absurd hmono hh

theorem pfs_next {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr)
    (h4 : PI st)
    (h5 : AbstractSlotMultiview.ContextStep (interpretPrivateCall pcall0 codec)
      (aState codec st) (aTr pcall0 cparams crypto codec st tr qy)) :
    match tr.base with
    | .local_ _ ctx _ =>
      let st' := simNext pcall0 cparams crypto codec st tr qy
      let apcall := interpretPrivateCall pcall0 codec
      let kept :=
          if RetiringStep st
          tr then {p | p ∈ pfsOf st ∧ p ∈ pfsOf st'} else pfsOf st
      kept ∪
          {p | p ∈ pfsOf st' ∧
            AbstractSlotMultiview.ValidContextPfAt apcall (interpretPrivate st)
              p ctx.checks} =
        pfsOf st'
    | .global _ => True := by
  have hqm := query_matches_of_validity pcall0 cparams crypto codec st tr qy h2
  have hpi := h4
  have hgood :=
      good_step_is_early pcall0 cparams crypto codec st tr qy h1 h2 h3 hpi h5
  obtain ⟨-, s2, s3, -⟩ := step_nodes_shape pcall0 cparams crypto codec st tr qy
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => trivial
  | local_ dest ctx l =>
    dsimp only
    obtain ⟨-, -, gfl, grr, gheld, gret⟩ := hgood
    have hvi : AbstractSlotMultiview.ValidContextInterrupt
        (interpretPrivateCall pcall0 codec) (interpretPrivate st)
          (aTr pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy) :=
      h5.2.2.1
    have hX := fun e => epoch_step_extra_honest pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ qy e h1 h2 h3 gheld gret
    have hXe := fun e => step_extra_local pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ qy e trivial (h1.1 e)
    have hNH := fun e => epoch_stepNode_honest pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ qy e h1 h2 h3 grr gfl gheld gret
    ext ⟨e, pf, v⟩
    have hnode : ∀ id, HonestAt
        (simNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy)
        id → HonestAt st id ∧ ∃ (hn : Dafny.IMap.Mem st.nodes[id]!.get! e)
          (hn' : Dafny.IMap.Mem
              (simNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
              qy).nodes[id]!.get! e),
          Dafny.IMap.get
            (simNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
            qy).nodes[id]!.get! e hn' =
            epochNodeNext pcall0 cparams crypto codec st
            ⟨.local_ dest ctx l, abs⟩ qy id
              (Dafny.IMap.get st.nodes[id]!.get! e hn) e (h1.1 e) := by
      intro id hon'
      have hid : id < st.nodes.length := s2 ▸ hon'.1
      have hon : HonestAt st id := ⟨hid, (s3 id hid) ▸ hon'.2⟩
      obtain ⟨_, hn, hk⟩ := stepNode_at pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ qy id e h1 trivial hon
      obtain ⟨-, hn', hk⟩ := hk
      exact ⟨hon, hn, hn', hk⟩
    have hnode0 : ∀ id, HonestAt st id → HonestAt
        (simNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy)
        id := by
      intro id hon
      obtain ⟨_, _, hk⟩ := stepNode_at pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ qy id e h1 trivial hon
      exact hk.1
    obtain ⟨he', hx⟩ := hXe e
    obtain ⟨_, xs⟩ := hX e
    obtain ⟨-, xmono, xlret, -, -, xnew, -⟩ := xs
    have hstay : ¬ RetiringStep st ⟨.local_ dest ctx l, abs⟩ →
        HeldAt st (e, pf, v) →
        HeldAt (simNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
            qy) (e, pf, v) := by
      intro hR
      rintro (⟨h, hs⟩ | ⟨id, hon, hn, hh⟩)
      · left
        refine ⟨he', ?_⟩
        rw [hx, xmono ⟨fun hl => hR hl.1.2, by rw [hs]; rfl⟩, hs]
      · right
        obtain ⟨-, hn0, hn', hk⟩ := hnode id (hnode0 id hon)
        refine ⟨id, hnode0 id hon, hn', ?_⟩
        rw [hk]
        by_cases hid : id = dest
        · subst hid
          obtain ⟨_, _, hns⟩ := hNH e
          obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, p12, -, -, p15, -⟩ := hns
          rcases hh with ⟨hv1, hv2, hv3⟩ | hp
          · left
            rw [p12 ⟨hv1, fun hr => hR hr.2⟩]
            exact ⟨hv1, hv2, hv3⟩
          · right
            rw [p15 ⟨by rw [hp]; rfl, fun hr => hR hr.2⟩, hp]
        · obtain ⟨_, _, ho⟩ :=
            epoch_step_other_node pcall0 cparams crypto codec st
            ⟨.local_ dest ctx l, abs⟩ qy id e h1 hqm hon hid
          rw [ho]
          exact hh
    have hnew :
        HeldAt (simNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
        qy) (e, pf, v) → ¬ HeldAt st (e, pf, v) →
        AbstractSlotMultiview.ValidContextPfAt
          (interpretPrivateCall pcall0 codec)
          (interpretPrivate st) (e, pf, v) ctx.checks := by
      intro hh' hno
      rcases hh' with ⟨h, hs⟩ | ⟨id, hon', hn', hh⟩
      · rw [hx] at hs
        by_cases hxs : (Dafny.IMap.get st.extra e (h1.1 e)).send.isSome = true
        · by_cases hlr : RetiresAt st codec ⟨.local_ dest ctx l, abs⟩ qy e ∧
              dest = AbstractSlotMultiview.leader (interpretParams st)
                st.nodes.length e ∧
              RoundLeaderOk st e
          · rcases xlret hlr with hn | ⟨-, hv⟩
            · rw [hs] at hn; simp at hn
            · rw [hs] at hv; simp at hv
          · exact absurd (Or.inl ⟨h1.1 e, by rw [← xmono ⟨hlr, hxs⟩, hs]⟩) hno
        · rcases xnew ⟨by simpa using hxs, by rw [hs]; rfl⟩ with
            ⟨hp, hv⟩ | ⟨-, pf', -, hv⟩
          · obtain ⟨hl, hpr, hep⟩ := hp
            cases l with
            | interrupt =>
              simp only [AbstractSlotMultiview.ValidContextInterrupt, aTr]
                  at hvi
              cases hi : ctx.interrupt () with
              | propose val pay =>
                rw [hi] at hv hvi
                rw [hs] at hv
                simp only [Option.some.injEq, Prod.mk.injEq] at hv
                obtain ⟨rfl, rfl⟩ := hv
                subst hep
                exact hvi
              | noop => rw [hi] at hpr; exact hpr.elim
            | timeout _ => exact hl.elim
            | message _ _ _ _ => exact hl.elim
          · rw [hs] at hv
            simp at hv
      · obtain ⟨hon, hn0, hn'', hk⟩ := hnode id hon'
        by_cases hid : id = dest
        · subst hid
          obtain ⟨_, _, hns⟩ := hNH e
          obtain ⟨p0, -, -, -, -, -, -, -, -, -, -, -, p12, -, p14, p15, p16⟩ :=
              hns
          rw [hk] at hh
          by_cases hr : RetiresAt st codec ⟨.local_ id ctx l, abs⟩ qy e
          · obtain ⟨q1, -, -, q4, -⟩ := p0 hr
            rcases hh with ⟨hv1, -, -⟩ | hp
            · exact (is_some_is_none ⟨hv1, q1⟩).elim
            · rw [hp] at q4; simp at q4
          rcases hh with ⟨hv1, hv2, hv3⟩ | hp
          · by_cases hv0 :
                (Dafny.IMap.get st.nodes[id]!.get! e hn0).vproof.isSome = true
            · rw [p12 ⟨hv0, hr⟩] at hv1 hv2 hv3
              exact absurd (Or.inr ⟨id, hon, hn0, Or.inl ⟨hv1, hv2, hv3⟩⟩) hno
            · rcases p14 ⟨hv1, by simpa using hv0⟩ with ⟨-, hok⟩ | ⟨hp, hv⟩
              · simp only at hv2 hv3
                rw [hv2, hv3] at hok
                exact hok
              · obtain ⟨hl, hpr, hep⟩ := hp
                cases l with
                | interrupt =>
                  simp only [AbstractSlotMultiview.ValidContextInterrupt, aTr]
                      at hvi
                  cases hi : ctx.interrupt () with
                  | propose val pay =>
                    rw [hi] at hv hvi
                    rw [hv] at hv2 hv3
                    simp only [Option.get!_some] at hv2 hv3
                    subst hv2 hv3
                    subst hep
                    exact hvi
                  | noop => rw [hi] at hpr; exact hpr.elim
                | timeout _ => exact hl.elim
                | message _ _ _ _ => exact hl.elim
          · by_cases hp0 :
                (Dafny.IMap.get st.nodes[id]!.get! e hn0).precv.isSome = true
            · rw [p15 ⟨hp0, hr⟩] at hp
              exact absurd (Or.inr ⟨id, hon, hn0, Or.inr hp⟩) hno
            · have := p16 ⟨by rw [hp]; rfl, by simpa using hp0⟩
              rw [hp] at this
              exact this
        · obtain ⟨_, _, ho⟩ :=
            epoch_step_other_node pcall0 cparams crypto codec st
            ⟨.local_ dest ctx l, abs⟩ qy id e h1 hqm hon hid
          rw [hk, ho] at hh
          exact absurd (Or.inr ⟨id, hon, hn0, hh⟩) hno
    by_cases hR : RetiringStep st ⟨.local_ dest ctx l, abs⟩
    · rw [ite_eq_left hR]
      simp only [Set.mem_union, Set.mem_ofPred_eq, pfsOf]
      constructor
      · rintro (⟨-, h⟩ | ⟨h, -⟩) <;> exact h
      · intro h
        by_cases h0 : HeldAt st (e, pf, v)
        · exact Or.inl ⟨h0, h⟩
        · exact Or.inr ⟨h, hnew h h0⟩
    · rw [ite_eq_right hR]
      simp only [Set.mem_union, Set.mem_ofPred_eq, pfsOf]
      constructor
      · rintro (h | ⟨h, -⟩)
        · exact hstay hR h
        · exact h
      · intro h
        by_cases h0 : HeldAt st (e, pf, v)
        · exact Or.inl h0
        · exact Or.inr ⟨h, hnew h h0⟩

theorem ccertAfter_is {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (id : NodeID) (h1 : InvarAt st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr)
    (h4 : HonestAt st id) (h5 : PI st)
    (h6 : AbstractSlotMultiview.ContextStep (interpretPrivateCall pcall0 codec)
      (aState codec st) (aTr pcall0 cparams crypto codec st tr qy)) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    let ast := aState codec st
    id < ast.nodes.length ∧ ast.nodes[id]!.isSome = true ∧ HonestAt st' id ∧
    AbstractSlotMultiview.ccertAfter (interpretPrivateCall pcall0 codec)
        crypto codec ast
        (aTr pcall0 cparams crypto codec st tr qy) id ast.nodes[id]!.get! =
      ccertOf st'.nodes[id]!.get! := by
  dsimp only
  have hqm := query_matches_of_validity pcall0 cparams crypto codec st tr qy h2
  obtain ⟨-, s2, s3, -⟩ := step_nodes_shape pcall0 cparams crypto codec st tr qy
  obtain ⟨-, -, -, -, a3, a4⟩ := ast_facts codec st
  have hast : (aState codec st).nodes[id]! =
      some (interpretNodeAt st.nodes[id]!.get!) := by
    rw
      [show aState codec st = ProofBuilder.semiInterpretStateExtra
        codec interpretExtra
      interpretNode st from rfl, a4 id h4.1, h4.2]
    rfl
  have hon' : HonestAt (simNext pcall0 cparams crypto codec st tr qy) id :=
    ⟨by rw [s2]; exact h4.1, by rw [s3 id h4.1]; exact h4.2⟩
  refine ⟨by rw [show (aState codec st).nodes.length = st.nodes.length from a3];
              exact h4.1,
    by rw [hast]; rfl, hon', ?_⟩
  have key : AbstractSlotMultiview.ccertAfter
      (interpretPrivateCall pcall0 codec) crypto codec
      (aState codec st) (aTr pcall0 cparams crypto codec st tr qy) id
        (aState codec st).nodes[id]!.get! =
      (AbstractSlotMultiview.nextNode ((interpretPrivateCall pcall0) codec)
        crypto codec (aState codec st)
        (aTr pcall0 cparams crypto codec st tr qy) id
          (aState codec st).nodes[id]!.get!).ccert := by
    unfold AbstractSlotMultiview.ccertAfter AbstractSlotMultiview.nextNode
    split
    · split_ifs <;> rfl
    · rfl
  rw [key, hast, Option.get!_some]
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact h3.elim
  | local_ dest ctx l =>
    by_cases hid : id = dest
    · subst hid
      have := (transition_node_dest pcall0 cparams crypto codec st
          ⟨.local_ id ctx l, abs⟩ qy h1 h2 h3 h5 h6).2
      rw [← this]
      rfl
    · have := (transition_node_other pcall0 cparams crypto codec st
        ⟨.local_ dest ctx l, abs⟩ qy id h1 hqm trivial ⟨h4, hid⟩).2
      rw [← this]
      rfl

theorem good_step_is {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr)
    (h4 : PI st)
    (h5 : AbstractSlotMultiview.ContextStep (interpretPrivateCall pcall0 codec)
      (aState codec st) (aTr pcall0 cparams crypto codec st tr qy)) :
    StepGood pcall0 cparams crypto codec st tr qy :=
  good_step_is_early pcall0 cparams crypto codec st tr qy h1 h2 h3 h4 h5

theorem sentOf_mem {P : Type} (s : State P) (e : Nat)
    (h : Dafny.IMap.Mem s.extra e) : sentOf s e = if RoundLeaderOk s e ∧
      (Dafny.IMap.get s.extra e h).send.isSome = true then
      some (Dafny.IMap.get s.extra e h).send.get!.1 else none := by
  unfold sentOf
  split
  · rfl
  · rename_i hn; exact absurd h hn

theorem sent_next {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr)
    (h4 : PI st)
    (h5 : AbstractSlotMultiview.ContextStep (interpretPrivateCall pcall0 codec)
      (aState codec st) (aTr pcall0 cparams crypto codec st tr qy)) :
    sentOf (simNext pcall0 cparams crypto codec st tr qy) =
      AbstractSlotMultiview.nextSent (aState codec st)
        (aTr pcall0 cparams crypto codec st tr qy) := by
  have hgood :=
      good_step_is_early pcall0 cparams crypto codec st tr qy h1 h2 h3 h4 h5
  obtain ⟨-, a1, -, -, a3, -⟩ := ast_facts codec st
  funext e
  obtain ⟨he, he', c1, c2, c3, c4, c5, c6, c7, c8⟩ :=
    send_step pcall0 cparams crypto codec st tr qy e h1 hgood
  have hlh := leaderHonest_is codec st e
  have hsent : (aState codec st).extra.sent = sentOf st := rfl
  have hwit : (aTr pcall0 cparams crypto codec st tr qy).abs.sent =
      sentOf (simNext pcall0 cparams crypto codec st tr qy) := rfl
  have hgret := hgood.2.2.2.2.2
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact h3.elim
  | local_ dest ctx l =>
    dsimp only at c1 c2 c3 c4 c5 c6 c7 c8
    have hR : AbstractSlotMultiview.Retiring (aState codec st).time
        (aTr pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy) ↔
        RetiringStep st ⟨.local_ dest ctx l, abs⟩ := by
      have : (aState codec st).time = st.time := a1
      simp only [AbstractSlotMultiview.Retiring, RetiringStep, aTr, this]
      cases l <;> exact Iff.rfl
    have hL : AbstractSlotMultiview.leader (aState codec st).extra.params
        (aState codec st).nodes.length e =
        AbstractSlotMultiview.leader (interpretParams st)
          st.nodes.length e := by
      rw [show (aState codec st).nodes.length = st.nodes.length from a3]; rfl
    have hRLO' : RoundLeaderOk
        (simNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy)
        e → RoundLeaderOk st e := by
      rintro ⟨hlo', hnr'⟩
      refine ⟨c1.1 hlo', fun hr => hnr' ?_⟩
      by_cases hl : RetiresAt st codec ⟨.local_ dest ctx l, abs⟩ qy e ∧
          dest = AbstractSlotMultiview.leader (interpretParams st)
            st.nodes.length e
      · exact c3 hl hr
      · exact (c2 hl).2 hr
    have hHP : AbstractSlotMultiview.HonestProposeAt (aState codec st)
          (aTr pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy) e ∧
        ¬ RetiringStep st ⟨.local_ dest ctx l, abs⟩ → RoundLeaderOk st e := by
      rintro ⟨⟨hpa, hdl, hlo⟩, hnR⟩
      refine ⟨hlh.1 hlo, ?_⟩
      have hdl' : dest = AbstractSlotMultiview.leader (interpretParams st)
          st.nodes.length e := by rw [← hL]; exact hdl
      rintro ⟨hl1, hl2, hm, hr⟩
      obtain ⟨hli, -, -⟩ := (proposeAt_local dest ctx l _ e).1 hpa
      have hret : ctx.retire = true := by
        apply hgret
        refine ⟨⟨hdl' ▸ hl1, hdl' ▸ hl2⟩, ?_⟩
        rw [hdl']; exact ⟨e, hm, hr⟩
      apply hnR
      subst hli
      exact ⟨hret, trivial⟩
    have hnlret : ¬ RetiringStep st ⟨.local_ dest ctx l, abs⟩ →
        ¬ (RetiresAt st codec ⟨.local_ dest ctx l, abs⟩ qy e ∧
          dest = AbstractSlotMultiview.leader (interpretParams st)
            st.nodes.length e) :=
      fun hnR hl => hnR hl.1.2
    unfold AbstractSlotMultiview.nextSent
    rw [hsent, hwit, sentOf_mem _ e he', sentOf_mem st e he]
    simp only [aTr] at hR
    by_cases hA : RoundLeaderOk st e ∧
        (Dafny.IMap.get st.extra e he).send.isSome = true
    · by_cases hlr : RetiresAt st codec ⟨.local_ dest ctx l, abs⟩ qy e ∧
          dest = AbstractSlotMultiview.leader (interpretParams st)
            st.nodes.length e
      · have hB : ¬ RoundLeaderOk (simNext pcall0 cparams crypto codec st
            ⟨.local_ dest ctx l, abs⟩ qy) e :=
          fun h => h.2 (c4 ⟨hlr, hA.1, hA.2⟩)
        have hRet : AbstractSlotMultiview.Retiring (aState codec st).time
            ⟨.local_ dest ctx l, (aTr pcall0 cparams crypto codec st
                ⟨.local_ dest ctx l, abs⟩ qy).abs⟩ :=
          hR.2 hlr.1.2
        simp only [hB, false_and, ↓reduceIte, Option.isSome_none,
            Bool.false_eq_true, or_false]
        rw [ite_eq_right]
        rintro (⟨-, hc⟩ | ⟨-, hc⟩)
        · exact hc ⟨hRet, by rw [hL]; exact hlr.2⟩
        · exact hc hRet
      · have hx := c6 ⟨fun h => hlr h.1, hA.2⟩
        have hB : RoundLeaderOk (simNext pcall0 cparams crypto codec st
            ⟨.local_ dest ctx l, abs⟩ qy) e :=
          ⟨c1.2 hA.1.1, fun h => hA.1.2 ((c2 hlr).1 h)⟩
        rw [hx]
        simp only [hA, hB, and_self, ↓reduceIte, Option.isSome_some,
          or_true, true_or, Option.get!_some]
    · by_cases hB : RoundLeaderOk
          (simNext pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩ qy)
          e ∧
          (Dafny.IMap.get (simNext pcall0 cparams crypto codec st
            ⟨.local_ dest ctx l, abs⟩ qy).extra e he').send.isSome = true
      · have hro := hRLO' hB.1
        have hxn : (Dafny.IMap.get st.extra e he).send.isNone = true := by
          cases h : (Dafny.IMap.get st.extra e he).send.isSome
          · simpa using h
          · exact absurd ⟨hro, h⟩ hA
        have hnl : ¬ ((RetiresAt st codec ⟨.local_ dest ctx l, abs⟩ qy e ∧
            dest = AbstractSlotMultiview.leader (interpretParams st)
              st.nodes.length e) ∧
            RoundLeaderOk st e) := by
          intro h
          have := c5 ⟨h.1, h.2, hxn⟩
          rw [Option.isNone_iff_eq_none] at this
          rw [this] at hB; exact absurd hB.2 (by simp)
        rcases c7 ⟨hnl, hxn, hB.2⟩ with ⟨⟨hpa, hnR⟩, -, hv⟩ | hnro
        · simp only [hA, hB, and_self, ↓reduceIte, Option.isSome_none,
            Bool.false_eq_true, false_and, false_or]
          rw [ite_eq_left ⟨hpa, fun h => hnR (hR.1 h)⟩]
          simp only [aTr]
          cases hi : ctx.interrupt () with
          | propose val pay => rw [hi] at hv; rw [hv]; rfl
          | noop => rw [hi] at hv; exact hv.elim
        · exact absurd hro hnro
      · simp only [hA, hB, ↓reduceIte, Option.isSome_none, Bool.false_eq_true,
            false_and, false_or]
        rw [ite_eq_right]
        rintro ⟨hpa, hnR'⟩
        have hnR : ¬ RetiringStep st ⟨.local_ dest ctx l, abs⟩ :=
            fun h => hnR' (hR.2 h)
        have hro := hHP ⟨hpa, hnR⟩
        have hB1 : RoundLeaderOk (simNext pcall0 cparams crypto codec st
            ⟨.local_ dest ctx l, abs⟩ qy) e :=
          ⟨c1.2 hro.1, fun h => hro.2 ((c2 (hnlret hnR)).1 h)⟩
        have hxn : (Dafny.IMap.get st.extra e he).send.isNone = true := by
          cases h : (Dafny.IMap.get st.extra e he).send.isSome
          · simpa using h
          · exact absurd ⟨hro, h⟩ hA
        have hv := c8 ⟨⟨hpa, hnR⟩, hro, hxn⟩
        apply hB
        refine ⟨hB1, ?_⟩
        cases hi : ctx.interrupt () with
        | propose val pay => rw [hi] at hv; rw [hv]; rfl
        | noop =>
          obtain ⟨-, ⟨val, pay, hpr⟩, -⟩ :=
              (proposeAt_local dest ctx l _ e).1 hpa.1
          rw [hi] at hpr; cases hpr

theorem unstable_next {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr)
    (h4 : PI st)
    (h5 : AbstractSlotMultiview.ContextStep (interpretPrivateCall pcall0 codec)
      (aState codec st) (aTr pcall0 cparams crypto codec st tr qy)) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    let ast := aState codec st
    let atr := aTr pcall0 cparams crypto codec st tr qy
    unstableOf st'.extra = AbstractSlotMultiview.nextUnstable ast atr := by
  dsimp only
  ext e
  simp only [AbstractSlotMultiview.nextUnstable, Set.mem_ofPred_eq]
  have hu' : (aTr pcall0 cparams crypto codec st tr qy).abs.unstable =
      unstableOf (simNext pcall0 cparams crypto codec st tr qy).extra := rfl
  have hu : (aState codec st).extra.unstable = unstableOf st.extra := rfl
  rw [hu', hu]
  constructor
  · intro h
    refine ⟨?_, h⟩
    by_cases hk : AbstractSlotMultiview.KeepsStable (aState codec st)
        (aTr pcall0 cparams crypto codec st tr qy) e
    · left
      have hrest := hk
      obtain ⟨he, he', -, k2, -⟩ :=
        epoch_stability_honest pcall0 cparams crypto codec st tr qy e
        h1 h2 h3 h4 h5
      obtain ⟨h0, hp'⟩ := h
      refine ⟨he, ?_⟩
      cases hp : (Dafny.IMap.get st.extra e he).pstable
      · rfl
      · have := k2 ⟨hp, hrest⟩
        rw [hp'] at this
        exact absurd this Bool.false_ne_true
    · exact Or.inr hk
  · exact fun h => h.2

theorem delivered_committed {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (e : Nat)
    (h1 : InvarAt st) (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr)
    (h4 : AbstractEphemeralBroadcast.AllDelivered
      (nodesAt (interpretPrivate (simNext pcall0 cparams crypto codec st tr qy))
          e)) (h5 : PI st)
    (h6 : AbstractSlotMultiview.ContextStep (interpretPrivateCall pcall0 codec)
      (aState codec st) (aTr pcall0 cparams crypto codec st tr qy)) :
    AbstractSlotMultiview.AllCommittedAfter
      (interpretPrivateCall pcall0 codec) crypto codec
      (aState codec st) (aTr pcall0 cparams crypto codec st tr qy) := by
  have hqm := query_matches_of_validity pcall0 cparams crypto codec st tr qy h2
  rw [AbstractSlotMultiview.allCommittedAfter_iff]
  intro id ⟨hid, hs⟩
  obtain ⟨-, -, -, -, a3, a4⟩ := ast_facts codec st
  have hid0 : id < st.nodes.length := by
    rw [show (aState codec st).nodes.length = st.nodes.length from a3]
        at hid; exact hid
  have hs0 : st.nodes[id]!.isSome = true := by
    rw
      [show aState codec st = ProofBuilder.semiInterpretStateExtra
        codec interpretExtra
      interpretNode st from rfl, a4 id hid0] at hs
    revert hs
    cases st.nodes[id]!.isSome <;> simp
  obtain ⟨-, -, hon', hc⟩ :=
      ccertAfter_is pcall0 cparams crypto codec st tr qy id h1 h2 h3 ⟨hid0, hs0⟩
        h5 h6
  rw [hc]
  have hinv' := step_invar pcall0 cparams crypto codec st tr qy h1 hqm
  obtain ⟨he', hlen', hnodes'⟩ := epoch_nodes _ e hinv'
  have hn := hnodes' id hon'.1
  simp only [hon'.2, ↓reduceIte] at hn
  obtain ⟨hn, hget⟩ := hn
  have hd := ((AbstractEphemeralBroadcast.allDelivered_iff _).1 h4) id ⟨by rw
                                                                            [show nodesAt _ e = (epochSt _ e he').nodes from rfl, hlen']; exact hon'.1,
    by rw [show nodesAt _ e = (epochSt _ e he').nodes from rfl, hget]; rfl⟩
  rw [show nodesAt _ e = (epochSt _ e he').nodes from rfl, hget] at hd
  exact (ccertOf_is _).1.2 ⟨e, hn, hd⟩

theorem deadlinesOf_mem {P : Type} (extra : ExtraState P) (e : Nat)
    (h : Dafny.IMap.Mem extra e) :
    deadlinesOf extra e = (Dafny.IMap.get extra e h).deadline := by
  unfold deadlinesOf
  split
  · split_ifs with hd
    · exact (opt_some_get_bang hd).symm
    · simp only [Bool.not_eq_true, Option.isSome_eq_false_iff,
          Option.isNone_iff_eq_none] at hd
      exact hd.symm
  · rename_i hn; exact absurd h hn

theorem opt_eta {α : Type} [Inhabited α] (o : Option α) :
    (if o.isSome = true then some o.get! else none) = o := by
  cases o <;> rfl

theorem ite_none_is_some {α : Type} {c : Prop} [Decidable c] {x d : Option α}
    (h : x = if c then d else none) (hs : x.isSome = true) : c ∧ x = d := by
  by_cases hc : c
  · exact ⟨hc, by rw [h, ite_eq_left hc]⟩
  · rw [h, ite_eq_right hc] at hs; simp at hs

theorem retiring_deadline {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query) (e : Nat)
    (h1 : InvarAt st) (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr)
    (h6 : match tr.base with
      | .local_ _ ctx _ => HeldProofsOk pcall0 codec st ctx.checks
      | .global _ => True)
    (h7 : RetireOkAt st tr)
    (h8 : RetiringStep st tr) :
    ∃ (h : Dafny.IMap.Mem st.extra e)
      (h' : Dafny.IMap.Mem (simNext pcall0 cparams crypto codec st tr qy).extra
          e),
      let x := Dafny.IMap.get st.extra e h
      let x' :=
        Dafny.IMap.get (simNext pcall0 cparams crypto codec st tr qy).extra e h'
      x'.deadline.isSome = true →
        if x.deadline.isSome = true
        then x'.deadline.get! = x.deadline.get! ∨
          (st.time ≤ x'.deadline.get! ∧ x'.deadline.get! ≤ x.deadline.get!)
        else AbstractSlotMultiview.ValidAcquire x'.deadline.get!
              st.time st.delay := by
  have hqm := query_matches_of_validity pcall0 cparams crypto codec st tr qy h2
  obtain ⟨he, hX⟩ :=
      epoch_step_extra_honest pcall0 cparams crypto codec st tr qy e h1
      h2 h3 h6 h7
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact h3.elim
  | local_ dest ctx l =>
    obtain ⟨he', hx⟩ := step_extra_local pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ qy e trivial he
    refine ⟨he, he', ?_⟩
    dsimp only at hX ⊢
    obtain ⟨-, -, -, -, xret, -, xsame⟩ := hX
    rw [hx]
    intro hs
    by_cases hr : RetiresAt st codec ⟨.local_ dest ctx l, abs⟩ qy e
    · obtain ⟨hc, hxd⟩ := ite_none_is_some (xret hr) hs
      rw [hxd]
      have hcond := hc.2.2
      split_ifs at hcond ⊢ with hxd'
      · rcases hcond with h | h
        · left; rw [h]
        · right; exact h
      · exact ⟨hcond.2.1, hcond.2.2⟩
    · have hqs : qy.isSome = true := (hqm.2 h3)
      have hnr : ¬ ReachesAt codec ⟨.local_ dest ctx l, abs⟩ qy e :=
          fun h => hr ⟨h, h8⟩
      have hsame := xsame ⟨fun hm => hnr (Or.inr (Or.inl hm)),
        fun hp => hnr (Or.inr (Or.inr ⟨hqs, hp⟩)), fun ht => hnr (Or.inl ht)⟩
      rw [hsame] at hs ⊢
      rw [ite_eq_left hs]
      left; rfl

theorem deadlines_next {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (cparams : List (Option SlotMultiviewAPI.Parameters))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P) (tr : Transition P Nonce) (qy : Option Query)
    (h1 : InvarAt st) (h2 : ProofBuilder.QueryValidity crypto codec
      ((simVertex (M := M) (P := P) (Nonce := Nonce)).Qyp crypto codec pcall0)
        st tr.base qy)
    (h3 : HonestDest st tr)
    (h4 : PI st)
    (h5 : AbstractSlotMultiview.ContextStep (interpretPrivateCall pcall0 codec)
      (aState codec st) (aTr pcall0 cparams crypto codec st tr qy)) :
    let st' := simNext pcall0 cparams crypto codec st tr qy
    deadlinesOf st'.extra = AbstractSlotMultiview.nextDeadlines
        (interpretPrivateCall pcall0 codec) crypto codec
        (aState codec st) (aTr pcall0 cparams crypto codec st tr qy) := by
  dsimp only
  funext e
  have he := h1.1 e
  obtain ⟨s1, -, -⟩ := step_extra pcall0 cparams crypto codec st tr qy
  have he' : Dafny.IMap.Mem (simNext pcall0 cparams crypto codec st tr qy).extra
      e := (s1 e).2 he
  rw [deadlinesOf_mem _ e he']
  have hw :
      (if ((aTr pcall0 cparams crypto codec st tr qy).abs.deadlines e).isSome =
      true then some ((aTr pcall0 cparams crypto codec st tr qy).abs.deadlines
                 e).get! else none) =
      (Dafny.IMap.get (simNext pcall0 cparams crypto codec st tr qy).extra e
          he').deadline := by
    rw [opt_eta]; exact deadlinesOf_mem _ e he'
  have hR : AbstractSlotMultiview.Retiring (aState codec st).time
      (aTr pcall0 cparams crypto codec st tr qy) ↔ RetiringStep st tr := by
    obtain ⟨-, a1, -⟩ := ast_facts codec st
    have : (aState codec st).time = st.time := a1
    obtain ⟨base, abs⟩ := tr
    cases base with
    | global g => simp [AbstractSlotMultiview.Retiring, RetiringStep, aTr]
    | local_ dest ctx l =>
      simp only [AbstractSlotMultiview.Retiring, RetiringStep, aTr, this]
      cases l <;> exact Iff.rfl
  unfold AbstractSlotMultiview.nextDeadlines
      AbstractSlotMultiview.nextDeadlineAt
  simp only [hw]
  rw [opt_eta]
  have hxd : (aState codec st).extra.deadlines e =
      (Dafny.IMap.get st.extra e he).deadline := deadlinesOf_mem _ e he
  by_cases c0 : AbstractSlotMultiview.Retiring (aState codec st).time
      (aTr pcall0 cparams crypto codec st tr qy)
  · rw [ite_eq_left c0]
    have hgood := good_step_is_early pcall0 cparams crypto codec st tr qy h1 h2
        h3 h4 h5
    obtain ⟨h0, h0', hrd⟩ :=
      retiring_deadline pcall0 cparams crypto codec st tr qy e h1 h2 h3
        hgood.2.2.2.2.1 hgood.2.2.2.2.2 (hR.1 c0)
    obtain ⟨-, a1, a2, -⟩ := ast_facts codec st
    rw [hxd, show (aState codec st).time = st.time from a1,
      show (aState codec st).delay = st.delay from a2]
    dsimp only at hrd
    by_cases hs :
        (Dafny.IMap.get (simNext pcall0 cparams crypto codec st tr qy).extra e
        he').deadline.isSome = true
    · rw [ite_eq_left ⟨hs, hrd hs⟩]
    · rw [ite_eq_right (fun h => hs h.1)]
      simpa using hs
  rw [ite_eq_right c0]
  have hun := unstable_next pcall0 cparams crypto codec st tr qy h1 h2 h3 h4 h5
  simp only at hun
  have hxs : (aState codec st).extra.sent e = sentOf st e := rfl
  have hpstOf :
      ∀ (hnu : ¬ e ∈ AbstractSlotMultiview.nextUnstable (aState codec st)
      (aTr pcall0 cparams crypto codec st tr qy)),
      (Dafny.IMap.get (simNext pcall0 cparams crypto codec st tr qy).extra e
          he').pstable = true := by
    intro hnu
    cases hp :
        (Dafny.IMap.get (simNext pcall0 cparams crypto codec st tr qy).extra e
        he').pstable
    · exact absurd (hun ▸ (⟨he', hp⟩ : e ∈ unstableOf
          (simNext pcall0 cparams crypto codec st tr qy).extra)) hnu
    · rfl
  have hnDOf : ¬ AbstractSlotMultiview.AllCommittedAfter
      (interpretPrivateCall pcall0 codec) crypto
      codec (aState codec st) (aTr pcall0 cparams crypto codec st tr qy) →
        ¬ AbstractEphemeralBroadcast.AllDelivered
        (nodesAt
          (interpretPrivate (simNext pcall0 cparams crypto codec st tr qy))
          e) :=
    fun hnac hD =>
      hnac
      (delivered_committed pcall0 cparams crypto codec st tr qy e h1 h2 h3 hD
        h4 h5)
  by_cases c1 : AbstractSlotMultiview.AllCommittedAfter
      (interpretPrivateCall pcall0 codec) crypto codec (aState codec st)
        (aTr pcall0 cparams crypto codec st tr qy) ∨
        e ∈ AbstractSlotMultiview.nextUnstable (aState codec st)
        (aTr pcall0 cparams crypto codec st tr qy)
  · rw [ite_eq_left c1]
  rw [ite_eq_right c1]
  simp only [not_or] at c1
  obtain ⟨hnac, hnu⟩ := c1
  have hnR : ¬ RetiringStep st tr := fun h => c0 (hR.2 h)
  obtain ⟨_, he'', -, -, k3, k4, k5⟩ :=
    epoch_stability_honest pcall0 cparams crypto codec st
    tr qy e h1 h2 h3 h4 h5
  have hpst := hpstOf hnu
  have hnD := hnDOf hnac
  by_cases c2 : ((aState codec st).extra.deadlines e).isSome = true ∧
      ((aState codec st).extra.sent e).isSome = true
  · rw [ite_eq_left c2]
    rw [hxd, hxs] at c2
    obtain ⟨k3a, k3b⟩ := k3 ⟨hpst, hnR, c2.2, c2.1, hnD⟩
    rw [hxd]
    conv_lhs => rw [opt_some_get_bang k3a]
    congr 1
    split_ifs with hh
    · rfl
    · rcases k3b with k | k
      · exact k
      · exact absurd ⟨k3a, k⟩ hh
  rw [ite_eq_right c2]
  by_cases c3 : AbstractSlotMultiview.HonestProposeAt (aState codec st)
      (aTr pcall0 cparams crypto codec st tr qy) e ∧
      ¬ ((aState codec st).extra.sent e).isSome = true ∧
        (aState codec st).stable = true
  · rw [ite_eq_left c3]
    rw [hxs] at c3
    obtain ⟨k4a, k4b⟩ := k4 ⟨hpst, hnR, c3.1, c3.2.1, c3.2.2, hnD⟩
    conv_lhs => rw [opt_some_get_bang k4a]
    congr 1
    split_ifs with hh
    · rfl
    · exact absurd ⟨k4a, k4b⟩ hh
  rw [ite_eq_right c3]
  by_cases c4 : ¬ ((aState codec st).extra.sent e).isSome = true ∧
      ¬ AbstractSlotMultiview.HonestProposeAt (aState codec st)
      (aTr pcall0 cparams crypto codec st tr qy) e
  · rw [ite_eq_left c4]
    rw [hxs] at c4
    rw [hxd]
    rcases k5 ⟨hpst, hnR, c4.1, c4.2, hnD⟩ with k | ⟨kx, k⟩
    · rw [Option.isNone_iff_eq_none.1 k]
      simp
    · rw [k, ite_eq_left ⟨kx, kx, rfl⟩]
  · rw [ite_eq_right c4]

end SlotMultiviewRestriction
