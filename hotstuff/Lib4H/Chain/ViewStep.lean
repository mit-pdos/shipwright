import Lib4H.Chain.Defs

open Runtime (NodeID Signature Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace ViewStep

open AbstractHotStuffView

variable {P M Nonce : Type}

noncomputable def stepPriv (pcall : PrivateCall P) (st : StateProxy P)
    (tr : AbstractHotStuffView.Transition P Nonce) : P :=
  if NextCheckCertificateValid pcall st.extra.priv tr.abs.priv then
    tr.abs.priv else st.extra.priv

theorem stepPriv_monotonic (pcall : PrivateCall P) (st : StateProxy P)
    (tr : AbstractHotStuffView.Transition P Nonce) :
    CheckPrepareCertificateMonotonic pcall.pcertx st.extra.priv
        (stepPriv pcall st tr) ∧
    CheckPrepareCertificateMonotonic pcall.pccertx st.extra.priv
        (stepPriv pcall st tr) ∧
    CheckPrepareCertificateMonotonic pcall.ccertx st.extra.priv
        (stepPriv pcall st tr) := by
  unfold stepPriv
  split
  · rename_i h; exact ⟨h.1, h.2.1, h.2.2.1⟩
  · exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem nextNodeLocal_pvote (pcall : PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (st : StateProxy P) (tr : AbstractHotStuffView.Transition P Nonce) :
    (nextNodeLocal pcall crypto codec st tr).pvote =
      match tr.base with
      | .global _ => st.node.pvote
      | .local_ .. =>
        nextPrepareVote pcall (EnumeratedNetwork.transitionEvent crypto tr.base)
          st tr (nextNodeViewProof pcall crypto st tr) := by
  unfold nextNodeLocal
  cases tr.base with
  | global _ => rfl
  | local_ dest ctx l =>
    simp only
    split_ifs <;> (try split) <;> (try split_ifs) <;> rfl

theorem nextNodeLocal_vproof (pcall : PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (st : StateProxy P) (tr : AbstractHotStuffView.Transition P Nonce) :
    (nextNodeLocal pcall crypto codec st tr).vproof =
      match tr.base with
      | .global _ => st.node.vproof
      | .local_ .. => nextNodeViewProof pcall crypto st tr := by
  unfold nextNodeLocal
  cases tr.base with
  | global _ => rfl
  | local_ dest ctx l =>
    simp only
    split_ifs <;> (try split) <;> (try split_ifs) <;> rfl

theorem nextNodeViewProof_keep (pcall : PrivateCall P)
    (crypto : Cryptosystem Nonce) (st : StateProxy P)
    (tr : AbstractHotStuffView.Transition P Nonce)
    (h : st.node.vproof.isSome = true) :
    nextNodeViewProof pcall crypto st tr = st.node.vproof := by
  unfold nextNodeViewProof
  simp [h]

theorem nextNodeLocal_vproof_keep (pcall : PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (st : StateProxy P) (tr : AbstractHotStuffView.Transition P Nonce)
    (h : st.node.vproof.isSome = true) :
    (nextNodeLocal pcall crypto codec st tr).vproof = st.node.vproof := by
  rw [nextNodeLocal_vproof]
  cases tr.base with
  | global _ => rfl
  | local_ _ _ _ => exact nextNodeViewProof_keep pcall crypto st tr h

theorem nextPrepareVote_keep (pcall : PrivateCall P) (evt : Event)
    (st : StateProxy P)
    (tr : AbstractHotStuffView.Transition P Nonce)
    (vp : Option (ViewProof × ViewValue × Option ValueCertificate))
    {x : ViewValue × ViewProof}
    (h : st.node.pvote = some x) : nextPrepareVote pcall evt st tr vp = some x := by
  unfold nextPrepareVote
  simp [h]

theorem nextPrepareVote_new (pcall : PrivateCall P) (evt : Event)
    (st : StateProxy P)
    (tr : AbstractHotStuffView.Transition P Nonce)
    (vp : Option (ViewProof × ViewValue × Option ValueCertificate))
    {val : ViewValue} {pay : ViewProof} (h0 : st.node.pvote = none)
    (h : nextPrepareVote pcall evt st tr vp = some (val, pay)) :
    ∃ dest ctx l, tr.base = .local_ dest ctx l ∧
      (ctx.unseal_ pay ()).isSome = true ∧
      val = (ctx.unseal_ pay ()).get!.1 ∧
      ctx.mayVote pay = true ∧ NotStopped st.node ctx ∧
      vp.isSome = true ∧
      ∃ msg sigs, evt = .message msg sigs ∧
        pcall.pproof ctx.unseal_ st.extra.priv dest msg sigs = some pay := by
  unfold nextPrepareVote at h
  simp only [h0, Option.isSome_none, Bool.false_eq_true, ite_false] at h
  cases hb : tr.base with
  | global _ => rw [hb] at h; simp at h
  | local_ dest ctx l =>
    rw [hb] at h
    simp only at h
    split_ifs at h with hc
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      subst h1 h2
      have hm := hc.2.1
      refine ⟨dest, ctx, l, rfl, hc.2.2.1, rfl, hc.2.2.2.1, hc.2.2.2.2.1,
        hc.2.2.2.2.2, ?_⟩
      cases evt with
      | message msg sigs => exact ⟨msg, sigs, rfl, hm⟩
      | _ => exact (hm : False).elim

theorem nextNodeLocal_pvote_cases (pcall : PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (st : StateProxy P) (tr : AbstractHotStuffView.Transition P Nonce) :
    (nextNodeLocal pcall crypto codec st tr).pvote = st.node.pvote ∨
    (st.node.pvote = none ∧ ∃ val pay,
      (nextNodeLocal pcall crypto codec st tr).pvote = some (val, pay) ∧
      (nextNodeLocal pcall crypto codec st tr).vproof.isSome = true ∧
      ∃ dest ctx l, tr.base = .local_ dest ctx l ∧
        (ctx.unseal_ pay ()).isSome = true ∧
        val = (ctx.unseal_ pay ()).get!.1 ∧
        ctx.mayVote pay = true ∧ NotStopped st.node ctx) := by
  rw [nextNodeLocal_pvote, nextNodeLocal_vproof]
  cases hb : tr.base with
  | global _ => left; rfl
  | local_ dest ctx l =>
    simp only
    cases hp : st.node.pvote with
    | some x => left; exact nextPrepareVote_keep pcall _ st tr _ hp
    | none =>
      cases hn : nextPrepareVote pcall
          (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l))
          st tr (nextNodeViewProof pcall crypto st tr) with
      | none => left; rfl
      | some vp =>
        obtain ⟨val, pay⟩ := vp
        right
        obtain ⟨d, c, l', hb', h1, h2, h3, h4, h5, -⟩ :=
          nextPrepareVote_new pcall _ st tr _ hp hn
        exact ⟨rfl, val, pay, rfl, h5, d, c, l', by rw [← hb, hb'],
          h1, h2, h3, h4⟩

theorem nextNodeLocal_pvote_msg (pcall : PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (st : StateProxy P) (tr : AbstractHotStuffView.Transition P Nonce)
    {x : ViewValue × ViewProof} (h0 : st.node.pvote = none)
    (h : (nextNodeLocal pcall crypto codec st tr).pvote = some x) :
    ∃ dest ctx l msg sigs, tr.base = .local_ dest ctx l ∧
      EnumeratedNetwork.transitionEvent crypto tr.base = .message msg sigs ∧
      pcall.pproof ctx.unseal_ st.extra.priv dest msg sigs = some x.2 := by
  obtain ⟨val, pay⟩ := x
  rw [nextNodeLocal_pvote] at h
  cases hb : tr.base with
  | global _ => rw [hb] at h; simp [h0] at h
  | local_ dest ctx l =>
    rw [hb] at h
    simp only at h
    obtain ⟨d, c, l', hb', -, -, -, -, -, msg, sigs, he, hp⟩ :=
      nextPrepareVote_new pcall _ st tr _ h0 h
    rw [hb] at hb'
    cases hb'
    exact ⟨_, _, _, msg, sigs, rfl, he, hp⟩

theorem nextNodeLocal_votedHeld (pcall : PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (st : StateProxy P) (tr : AbstractHotStuffView.Transition P Nonce)
    (h : st.node.pvote.isSome = true → st.node.vproof.isSome = true) :
    (nextNodeLocal pcall crypto codec st tr).pvote.isSome = true →
      (nextNodeLocal pcall crypto codec st tr).vproof.isSome = true := by
  intro hv
  rcases nextNodeLocal_pvote_cases pcall crypto codec st tr with h1 | h1
  · rw [h1] at hv
    rw [nextNodeLocal_vproof_keep pcall crypto codec st tr (h hv)]
    exact h hv
  · obtain ⟨-, _, _, _, hvp, -⟩ := h1
    exact hvp

theorem nextNodeLocal_lock_cases (pcall : PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (st : StateProxy P) (tr : AbstractHotStuffView.Transition P Nonce) :
    ((nextNodeLocal pcall crypto codec st tr).lock = st.node.lock ∧
      (nextNodeLocal pcall crypto codec st tr).cvote = st.node.cvote) ∨
    (st.node.lock = none ∧ ∃ c,
      (nextNodeLocal pcall crypto codec st tr).lock = some c ∧
      c.1.view = st.extra.params.view ∧
      pcall.pccertx (stepPriv pcall st tr) c.1 = some c.2 ∧
      st.extra.send.isSome = true ∧
      pcall.pccertx st.extra.priv c.1 = some st.extra.send.get!.1 ∧
      ((nextNodeLocal pcall crypto codec st tr).cvote = true →
        ∃ dest ctx l, tr.base = .local_ dest ctx l ∧ NotStopped st.node ctx))
    := by
  unfold nextNodeLocal
  cases hb : tr.base with
  | global _ => left; exact ⟨rfl, rfl⟩
  | local_ dest ctx l =>
    simp only
    rw [show (if NextCheckCertificateValid pcall st.extra.priv tr.abs.priv
      then tr.abs.priv else st.extra.priv) = stepPriv pcall st tr from rfl]
    split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
    all_goals try first
      | (left; exact ⟨rfl, rfl⟩)
      | (split <;> (left; exact ⟨rfl, rfl⟩))
    all_goals (
         right
         obtain ⟨-, -, hpr, -⟩ := h3
         generalize EnumeratedNetwork.transitionEvent crypto
           (EnumeratedNetwork.Transition.local_ dest ctx l) = evt at hpr h4 ⊢
         cases evt with
         | message msg sigs =>
           simp only [PrecommitReceiveTransitionOk] at hpr
           obtain ⟨c0, hc0⟩ := Option.isSome_iff_exists.mp hpr.2.2.2.2.1
           dsimp only at h4 ⊢
           rw [hc0] at h4 ⊢
           simp only [setCertificateView, Option.isSome_some, ite_true,
             Option.get!_some] at h4 ⊢
           exact ⟨Option.isNone_iff_eq_none.mp h4.1, _, rfl, rfl, h4.2.2.1,
             h4.2.1, h4.2.2.2, fun hc => ⟨dest, ctx, l, rfl, by simpa using hc⟩⟩
         | _ => simp [PrecommitReceiveTransitionOk] at hpr)

theorem nextNodeLocal_pcert_cases (pcall : PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (st : StateProxy P) (tr : AbstractHotStuffView.Transition P Nonce) :
    ((nextNodeLocal pcall crypto codec st tr).pcert = st.node.pcert ∧
      (nextNodeLocal pcall crypto codec st tr).pcommit = st.node.pcommit) ∨
    (st.node.pcert = none ∧ ∃ c,
      (nextNodeLocal pcall crypto codec st tr).pcert = some c ∧
      c.1.view = st.extra.params.view ∧
      pcall.pcertx (stepPriv pcall st tr) c.1 = some c.2 ∧
      st.extra.send.isSome = true ∧
      pcall.pcertx st.extra.priv c.1 = some st.extra.send.get!.1 ∧
      ((nextNodeLocal pcall crypto codec st tr).pcommit = true →
        ∃ dest ctx l, tr.base = .local_ dest ctx l ∧ NotStopped st.node ctx))
    := by
  unfold nextNodeLocal
  cases hb : tr.base with
  | global _ => left; exact ⟨rfl, rfl⟩
  | local_ dest ctx l =>
    simp only
    rw [show (if NextCheckCertificateValid pcall st.extra.priv tr.abs.priv
      then tr.abs.priv else st.extra.priv) = stepPriv pcall st tr from rfl]
    split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
    all_goals try first
      | (left; exact ⟨rfl, rfl⟩)
      | (split <;> (left; exact ⟨rfl, rfl⟩))
    all_goals (
         right
         obtain ⟨-, -, hpr, -⟩ := h7
         generalize EnumeratedNetwork.transitionEvent crypto
           (EnumeratedNetwork.Transition.local_ dest ctx l) = evt at hpr h8 ⊢
         cases evt with
         | message msg sigs =>
           simp only [PrepareReceiveTransitionOk] at hpr
           obtain ⟨c0, hc0⟩ := Option.isSome_iff_exists.mp hpr.2.2.2.2.1
           dsimp only at h8 ⊢
           rw [hc0] at h8 ⊢
           simp only [setCertificateView, Option.isSome_some, ite_true,
             Option.get!_some] at h8 ⊢
           exact ⟨Option.isNone_iff_eq_none.mp h8.1, _, rfl, rfl, h8.2.2.1,
             h8.2.1, h8.2.2.2, fun hc => ⟨dest, ctx, l, rfl, by simpa using hc⟩⟩
         | _ => simp [PrepareReceiveTransitionOk] at hpr)

theorem nextNodeLocal_lock_keep (pcall : PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (st : StateProxy P) (tr : AbstractHotStuffView.Transition P Nonce)
    {c : ValueCertificate × ViewValue} (h : st.node.lock = some c) :
    (nextNodeLocal pcall crypto codec st tr).lock = some c := by
  rcases nextNodeLocal_lock_cases pcall crypto codec st tr with h1 | h1
  · rw [h1.1, h]
  · rw [h] at h1; cases h1.1

theorem nextNodeLocal_pcert_keep (pcall : PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (st : StateProxy P) (tr : AbstractHotStuffView.Transition P Nonce)
    {c : ValueCertificate × ViewValue} (h : st.node.pcert = some c) :
    (nextNodeLocal pcall crypto codec st tr).pcert = some c := by
  rcases nextNodeLocal_pcert_cases pcall crypto codec st tr with h1 | h1
  · rw [h1.1, h]
  · rw [h] at h1; cases h1.1

theorem nextNodeLocal_cvoteLocked (pcall : PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (st : StateProxy P) (tr : AbstractHotStuffView.Transition P Nonce)
    (h : st.node.cvote = true → st.node.lock.isSome = true) :
    (nextNodeLocal pcall crypto codec st tr).cvote = true →
      (nextNodeLocal pcall crypto codec st tr).lock.isSome = true := by
  rcases nextNodeLocal_lock_cases pcall crypto codec st tr with h1 | h1
  · rw [h1.1, h1.2]; exact h
  · obtain ⟨-, c, hc, -⟩ := h1
    intro _; rw [hc]; rfl

theorem nextNodeLocal_cvote_keep (pcall : PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (st : StateProxy P) (tr : AbstractHotStuffView.Transition P Nonce)
    (h : st.node.cvote = true → st.node.lock.isSome = true)
    (hc : st.node.cvote = true) :
    (nextNodeLocal pcall crypto codec st tr).cvote = true := by
  rcases nextNodeLocal_lock_cases pcall crypto codec st tr with h1 | h1
  · rw [h1.2]; exact hc
  · have := h hc; rw [h1.1] at this; cases this

theorem nextNodeLocal_pcommitCerted (pcall : PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (st : StateProxy P) (tr : AbstractHotStuffView.Transition P Nonce)
    (h : st.node.pcommit = true → st.node.pcert.isSome = true) :
    (nextNodeLocal pcall crypto codec st tr).pcommit = true →
      (nextNodeLocal pcall crypto codec st tr).pcert.isSome = true := by
  rcases nextNodeLocal_pcert_cases pcall crypto codec st tr with h1 | h1
  · rw [h1.1, h1.2]; exact h
  · obtain ⟨-, c, hc, -⟩ := h1
    intro _; rw [hc]; rfl

theorem nextNodeLocal_cvoteChecked (pcall : PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (st : StateProxy P) (tr : AbstractHotStuffView.Transition P Nonce)
    (h : st.node.cvote = true → ∃ c, st.node.lock = some c ∧
      pcall.pccertx st.extra.priv c.1 = some c.2) :
    (nextNodeLocal pcall crypto codec st tr).cvote = true →
      ∃ c, (nextNodeLocal pcall crypto codec st tr).lock = some c ∧
        pcall.pccertx (stepPriv pcall st tr) c.1 = some c.2 := by
  rcases nextNodeLocal_lock_cases pcall crypto codec st tr with h1 | h1
  · rw [h1.1, h1.2]
    intro hc
    obtain ⟨c, hl, hck⟩ := h hc
    refine ⟨c, hl, ?_⟩
    rw [← (stepPriv_monotonic pcall st tr).2.1 c.1 (by rw [hck]; rfl), hck]
  · obtain ⟨-, c, hc, -, hck, -⟩ := h1
    intro _; exact ⟨c, hc, hck⟩

theorem nextNodeLocal_pcommitChecked (pcall : PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (st : StateProxy P) (tr : AbstractHotStuffView.Transition P Nonce)
    (h : st.node.pcommit = true → ∃ c, st.node.pcert = some c ∧
      pcall.pcertx st.extra.priv c.1 = some c.2) :
    (nextNodeLocal pcall crypto codec st tr).pcommit = true →
      ∃ c, (nextNodeLocal pcall crypto codec st tr).pcert = some c ∧
        pcall.pcertx (stepPriv pcall st tr) c.1 = some c.2 := by
  rcases nextNodeLocal_pcert_cases pcall crypto codec st tr with h1 | h1
  · rw [h1.1, h1.2]
    intro hc
    obtain ⟨c, hl, hck⟩ := h hc
    refine ⟨c, hl, ?_⟩
    rw [← (stepPriv_monotonic pcall st tr).1 c.1 (by rw [hck]; rfl), hck]
  · obtain ⟨-, c, hc, -, hck, -⟩ := h1
    intro _; exact ⟨c, hc, hck⟩

end ViewStep

end ChainRestriction
