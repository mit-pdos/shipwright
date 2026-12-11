import Lib4H.Chain.RefContext
import Lib4H.Chain.InvarMore
import Lib4H.Chain.InvarCtxDefs

open Runtime (NodeID)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace InvarCtx

open RefContext

section Stable

variable {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)
    (nodes' : List (Option Node))

def VcertxRefl {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ w priv, AbstractHotStuffView.CheckViewChangeCertificateMonotonic
    (pcallAt pcall0 codec w).vcertx priv priv

def AnyStable {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (priv priv' : Private P) : Prop :=
  ∀ c v, privateCheckAny pcall0 codec priv c = some v →
    privateCheckAny pcall0 codec priv' c = some v

noncomputable abbrev postPriv : Private P :=
  { extra := joinExtra pcall0 crypto codec st tr, nodes := nodes' }

theorem ccert_stable (c : ValueCertificate)
    (h : (privateCheckPhase pcall0 codec (·.ccertx) (interpretPrivate st)
      c).isSome = true) :
    (privateCheckPhase pcall0 codec (·.ccertx)
      (postPriv pcall0 crypto codec st tr nodes') c).isSome = true := by
  simp only [privateCheckPhase, checkAt, interpretPrivate] at h ⊢
  cases he : st.extra c.view with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h
    obtain ⟨e', he'⟩ : ∃ e', joinExtra pcall0 crypto codec st tr c.view = some e' :=
      Option.isSome_iff_exists.mp
        (joinExtra_live pcall0 crypto codec st tr c.view (by simp [he]))
    rw [he']
    dsimp only at h ⊢
    rcases joinExtra_priv pcall0 crypto codec st tr c.view e e' he he' with
      hp | hp
    · rw [hp]; exact h
    · obtain ⟨-, -, h3, -⟩ := hp
      rw [← h3 c h]; exact h

theorem highQC_stable (hrefl : VcertxRefl pcall0 codec)
    (hstab : AnyStable pcall0 codec (interpretPrivate st)
      (postPriv pcall0 crypto codec st tr nodes'))
    (u : View) (p : ViewProof)
    (h : (privateHighQCOf pcall0 codec (interpretPrivate st) u p).isSome = true) :
    (privateHighQCOf pcall0 codec (postPriv pcall0 crypto codec st tr nodes') u
      p).isSome = true := by
  simp only [privateHighQCOf, interpretPrivate, postPriv] at h ⊢
  cases he : st.extra u with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h
    obtain ⟨e', he'⟩ : ∃ e', joinExtra pcall0 crypto codec st tr u = some e' :=
      Option.isSome_iff_exists.mp
        (joinExtra_live pcall0 crypto codec st tr u (by simp [he]))
    rw [he']
    dsimp only at h ⊢
    rw [Option.isSome_map] at h ⊢
    have hmono : AbstractHotStuffView.CheckEarlierPrepareCertificateMonotonic
        (routedAt pcall0 codec (interpretPrivate st))
        (routedAt pcall0 codec (postPriv pcall0 crypto codec st tr nodes')) := by
      intro c hc
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hc
      rw [hv]; exact hstab c v hv
    rcases joinExtra_priv pcall0 crypto codec st tr u e e' he he' with hp | hp
    · rw [hp]
      have := hrefl u e.priv _ (routedAt pcall0 codec
        (postPriv pcall0 crypto codec st tr nodes')) p ⟨hmono, h⟩
      simp only [interpretPrivate] at this
      rw [← this]; exact h
    · obtain ⟨-, -, -, h4⟩ := hp
      have := h4 _ (routedAt pcall0 codec
        (postPriv pcall0 crypto codec st tr nodes')) p ⟨hmono, h⟩
      simp only [interpretPrivate] at this
      rw [← this]; exact h

theorem checkEntry_stable (hrefl : VcertxRefl pcall0 codec)
    (hstab : AnyStable pcall0 codec (interpretPrivate st)
      (postPriv pcall0 crypto codec st tr nodes'))
    (w : View) (p : ViewProof)
    (h : privateCheckEntry pcall0 codec (interpretPrivate st) w p = true) :
    privateCheckEntry pcall0 codec (postPriv pcall0 crypto codec st tr nodes')
      w p = true := by
  unfold privateCheckEntry at h ⊢
  split at h
  · cases h
  · exact h
  · simp only [Bool.and_eq_true] at h ⊢
    exact ⟨h.1, highQC_stable pcall0 crypto codec st tr nodes' hrefl hstab _ _ h.2⟩
  · rename_i c _
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ccert_stable pcall0 crypto codec st tr nodes' c h.2⟩

theorem parentOk_stable
    (hstab : AnyStable pcall0 codec (interpretPrivate st)
      (postPriv pcall0 crypto codec st tr nodes'))
    (b : AbstractChain.Block) (qc : Option ValueCertificate)
    (h : AbstractChain.parentOkAt (interpretPrivateCall pcall0 codec)
      (interpretPrivate st) b qc = true) :
    AbstractChain.parentOkAt (interpretPrivateCall pcall0 codec)
      (postPriv pcall0 crypto codec st tr nodes') b qc = true := by
  unfold AbstractChain.parentOkAt at h ⊢
  cases qc with
  | none => rfl
  | some c =>
    simp only [interpretPrivateCall] at h ⊢
    cases hc : privateCheckAny pcall0 codec (interpretPrivate st) c with
    | none => rw [hc] at h; cases h
    | some v =>
      rw [hc] at h
      rw [hstab c v hc]
      exact h

theorem proposalOk_stable (hrefl : VcertxRefl pcall0 codec)
    (hstab : AnyStable pcall0 codec (interpretPrivate st)
      (postPriv pcall0 crypto codec st tr nodes'))
    (w : View) (pay rq : ViewProof)
    (h : ProposalOk pcall0 codec st w pay rq) :
    ProposalOk pcall0 codec
      ({ st with extra := joinExtra pcall0 crypto codec st tr,
                 nodes := nodes' } : State P) w pay rq := by
  obtain ⟨p, hd, hx, hr, he, hp⟩ := h
  exact ⟨p, hd, hx, hr,
    checkEntry_stable pcall0 crypto codec st tr nodes' hrefl hstab w _ he,
    parentOk_stable pcall0 crypto codec st tr nodes' hstab _ _ hp⟩

end Stable

section ViewRules

variable {M P Nonce : Type}

open AbstractHotStuffView in
theorem nextNodeLocal_eproof (pcall : PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (st : StateProxy P) (tr : AbstractHotStuffView.Transition P Nonce) :
    (nextNodeLocal pcall crypto codec st tr).eproof =
      match tr.base with
      | .global _ => st.node.eproof
      | .local_ .. => nextNodeEntryProof pcall crypto st tr := by
  unfold nextNodeLocal
  cases tr.base with
  | global _ => rfl
  | local_ dest ctx l =>
    simp only
    split_ifs <;> (try split) <;> (try split_ifs) <;> rfl

open AbstractHotStuffView in
theorem nextNodeEntryProof_new (pc : PrivateCall P)
    (crypto : Cryptosystem Nonce)
    (sp : StateProxy P) (trk : AbstractHotStuffView.Transition P Nonce)
    (q : ViewProof) (hq : nextNodeEntryProof pc crypto sp trk = some q) :
    sp.node.eproof = some q ∨ ∃ d c l, trk.base = .local_ d c l ∧
      (c.interrupt () = .wake q ∨
       (∃ v pay oc, c.interrupt () = .propose v pay oc ∧
         proposalEntry pay = some q) ∨
       (∃ p, (c.unseal_ p ()).isSome = true ∧ proposalEntry p = some q) ∨
       c.checkEntry q () = true) := by
  unfold nextNodeEntryProof at hq
  split at hq
  · exact Or.inl hq
  cases hb : trk.base with
  | global g => rw [hb] at hq; exact Or.inl hq
  | local_ d c l =>
    rw [hb] at hq
    right
    refine ⟨d, c, l, rfl, ?_⟩
    cases l with
    | timeout t => simp_all
    | interrupt =>
      simp only at hq
      split at hq
      · rename_i p hi; cases hq; exact Or.inl hi
      · rename_i v pay oc hi; exact Or.inr (Or.inl ⟨v, pay, oc, hi, hq⟩)
      · simp_all
    | message cr src msg ps =>
      simp only at hq
      split at hq
      · split at hq
        · rename_i p hr
          cases hq
          split at hr
          · obtain ⟨p', hm, hp'⟩ := Option.bind_eq_some_iff.mp hr
            exact Or.inr (Or.inr (Or.inl ⟨p',
              messageViewProof_unseals _ _ _ _ _ _ _ _ hm, hp'⟩))
          · cases hr
        · split at hq
          · split at hq
            · rename_i hc; cases hq; exact Or.inr (Or.inr (Or.inr hc))
            · simp_all
          · simp_all
      · simp_all

open AbstractHotStuffView in
theorem nextNodeLocal_eproof_new (pc : PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (sp : StateProxy P) (trk : AbstractHotStuffView.Transition P Nonce)
    (q : ViewProof)
    (hq : (nextNodeLocal pc crypto codec sp trk).eproof = some q) :
    sp.node.eproof = some q ∨ ∃ d c l, trk.base = .local_ d c l ∧
      (c.interrupt () = .wake q ∨
       (∃ v pay oc, c.interrupt () = .propose v pay oc ∧
         proposalEntry pay = some q) ∨
       (∃ p, (c.unseal_ p ()).isSome = true ∧ proposalEntry p = some q) ∨
       c.checkEntry q () = true) := by
  rw [nextNodeLocal_eproof] at hq
  split at hq
  · exact Or.inl hq
  · exact nextNodeEntryProof_new pc crypto sp trk q hq

open AbstractHotStuffView in
theorem nextNodeLocal_vproof_new (pc : PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (sp : StateProxy P) (trk : AbstractHotStuffView.Transition P Nonce)
    (q : ViewProof × ViewValue × Option ValueCertificate)
    (hq : (nextNodeLocal pc crypto codec sp trk).vproof = some q) :
    sp.node.vproof = some q ∨ ∃ d c l, trk.base = .local_ d c l ∧
      ((∃ v oc, c.interrupt () = .propose v q.1 oc) ∨
       (c.unseal_ q.1 ()).isSome = true) := by
  rw [ViewStep.nextNodeLocal_vproof] at hq
  cases hb : trk.base with
  | global _ => rw [hb] at hq; exact Or.inl hq
  | local_ d c l =>
    rw [hb] at hq
    simp only at hq
    unfold nextNodeViewProof at hq
    rw [hb] at hq
    simp only at hq
    repeat' (first
      | exact Or.inl hq
      | (simp only [Option.some.injEq] at hq; subst hq
         first
          | exact Or.inr ⟨_, _, _, rfl, Or.inl ⟨_, _, by assumption⟩⟩
          | exact Or.inr ⟨_, _, _, rfl, Or.inr
              (messageViewProof_unseals _ _ _ _ _ _ _ _ (by assumption))⟩)
      | split at hq)

open AbstractHotStuffView in
theorem nextNodeLocal_payload_new (pc : PrivateCall P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes M)
    (sp : StateProxy P) (trk : AbstractHotStuffView.Transition P Nonce)
    (q : ValueCertificate × ViewValue)
    (hq : (nextNodeLocal pc crypto codec sp trk).payload = some q) :
    sp.node.payload = some q ∨ ∃ d c l, trk.base = .local_ d c l ∧
      c.getPrepareCertificate () = some q := by
  unfold nextNodeLocal at hq
  cases hb : trk.base with
  | global _ => rw [hb] at hq; exact Or.inl hq
  | local_ d c l =>
    rw [hb] at hq
    simp only at hq
    repeat' (first
      | exact Or.inl hq
      | exact Or.inr ⟨_, _, _, rfl, hq⟩
      | split at hq)

open AbstractHotStuffView in
theorem nextSend_new {pc : AbstractHotStuffView.PrivateCall P}
    {cr : Cryptosystem Nonce} (sp : StateProxy P)
    (trk : AbstractHotStuffView.Transition P Nonce) (val : ViewValue)
    (pay : ViewProof) (h : nextSend pc cr sp trk = some (val, some pay)) :
    sp.extra.send = some (val, some pay) ∨ ∃ d c l oc,
      trk.base = .local_ d c l ∧ c.interrupt () = .propose val pay oc := by
  unfold nextSend at h
  split at h
  · exact Or.inl h
  split at h
  · split at h
    · rename_i d c l hb
      split at h
      · rename_i v p oc hi
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, hp⟩ := h
        cases hp
        exact Or.inr ⟨d, c, l, oc, hb, hi⟩
      · exact Or.inl h
    · exact Or.inl h
  split at h
  · split at h
    · simp at h
    · exact Or.inl h
  · exact Or.inl h

open AbstractHotStuffView in
theorem nextBase_send (pc : PrivateCall P) (crypto : Cryptosystem Nonce)
    (codecw : Codec.Bytes M) (stk : AbstractHotStuffView.State P)
    (trk : AbstractHotStuffView.Transition P Nonce) (val : ViewValue)
    (pay : ViewProof)
    (h : (nextBase pc crypto codecw stk trk).send = some (val, some pay)) :
    stk.extra.send = some (val, some pay) ∨
      ∃ (dest : NodeID) (ctx : HotStuffViewAPI.Context)
        (l : EnumeratedNetwork.LocalTransition Nonce) (x : AbstractHotStuffView.Node)
        (oc : Option ValueCertificate),
        trk.base = .local_ dest ctx l ∧ HonestNode stk.nodes dest x ∧
        ctx.interrupt () = .propose val pay oc := by
  unfold nextBase at h
  cases hb : trk.base with
  | global g => simp only [hb] at h; exact Or.inl h
  | local_ dest ctx l =>
    simp only [hb] at h
    unfold ifHonest at h
    cases hn : stk.nodes[dest]? with
    | none => simp only [hn] at h; exact Or.inl h
    | some o =>
      cases o with
      | none => simp only [hn] at h; exact Or.inl h
      | some x =>
        simp only [hn] at h
        unfold nextExtra at h
        simp only [hb] at h
        split_ifs at h
        · rcases nextSend_new _ trk val pay h with h | ⟨d, c, l', oc, hb', hi⟩
          · exact Or.inl h
          · rw [hb] at hb'
            simp only [EnumeratedNetwork.Transition.local_.injEq] at hb'
            obtain ⟨rfl, rfl, rfl⟩ := hb'
            exact Or.inr ⟨dest, _, _, x, oc, rfl, hn, hi⟩
        · exact Or.inl h

end ViewRules

abbrev chainCtx (ctx : ChainAPI.Context)
    (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query) (w : View) :
    HotStuffViewAPI.Context :=
  { ChainImplementation.viewReads ctx.toReads qy w with
    interrupt := ChainImplementation.viewInterrupt ctx w }

structure CtxGood {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) (w : View)
    (c : HotStuffViewAPI.Context) : Prop where
  wake : ∀ q, c.interrupt () = .wake q →
    privateCheckEntry pcall0 codec (interpretPrivate st) w q = true
  propose : ∀ v pay oc, c.interrupt () = .propose v pay oc →
    ∃ p rq, HotStuffBlock.decodeProposal pay = some p ∧
      ProposalOk pcall0 codec st w pay rq ∧
      v = some (HotStuffBlock.encodeBlock p.block)
  unsealOk : ∀ p, (c.unseal_ p ()).isSome = true →
    ∃ rq, ProposalOk pcall0 codec st w p rq
  entry : ∀ q, c.checkEntry q () = true →
    privateCheckEntry pcall0 codec (interpretPrivate st) w q = true
  pqc : ∀ q, c.getPrepareCertificate () = some q →
    privateCheckAny pcall0 codec (interpretPrivate st) q.1 = some q.2

theorem proposalOk_of_unsealAt {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) (r : ChainAPI.Reads)
    (w : View) (pay : ViewProof)
    (h : (AbstractChain.unsealAt (interpretPrivateCall pcall0 codec)
      (interpretPrivate st) r w pay ()).isSome = true) :
    ∃ rq, ProposalOk pcall0 codec st w pay rq := by
  simp only [AbstractChain.unsealAt] at h
  cases hd : HotStuffBlock.decodeProposal pay with
  | none => simp [hd, RuntimeLibrary.futureNone] at h
  | some p =>
    simp only [hd] at h
    split at h
    · simp [RuntimeLibrary.futureNone] at h
    · rename_i hx
      cases hr : p.block.request with
      | none => simp [hr, RuntimeLibrary.futureNone] at h
      | some rq =>
        simp only [hr] at h
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          refine ⟨rq, p, hd, ?_, hr, hc.1.1, hc.2⟩
          simpa using hx
        · simp at h

theorem entry_of_proposalOk {M P : Type} {pcall0 : PrePrivateCall M P}
    {codec : Codec.Bytes (View × M)} {st : State P} {w : View}
    {pay rq q : ViewProof} (h : ProposalOk pcall0 codec st w pay rq)
    (hq : AbstractHotStuffView.proposalEntry pay = some q) :
    privateCheckEntry pcall0 codec (interpretPrivate st) w q = true := by
  obtain ⟨p, hd, -, -, he, -⟩ := h
  simp only [AbstractHotStuffView.proposalEntry, hd, Option.map_some,
    Option.some.injEq] at hq
  subst hq; exact he

theorem ctxGood_chain {M P Nonce : Type} {pcall0 : PrePrivateCall M P}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (View × M)}
    {st : State P} {id : NodeID} {evt : Runtime.Event}
    {qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query}
    (hqv : ChildQueryValid pcall0 crypto codec st id evt qy)
    (hl : ViewChangeLocalized pcall0 codec st qy) (ctx : ChainAPI.Context)
    (hS4 : AbstractChain.PrepareQCChecks (interpretPrivateCall pcall0 codec)
      (interpretPrivate st) ctx.toReads)
    (hS5 : AbstractChain.InterruptOk (interpretPrivateCall pcall0 codec)
      (interpretPrivate st) ctx.toReads (ctx.interrupt ()))
    (w : View) : CtxGood pcall0 codec st w (chainCtx ctx qy w) where
  wake q h := by
    simp only [ChainImplementation.viewInterrupt] at h
    split at h
    · split at h <;> cases h
    · rename_i w' entry hi
      split at h
      · rename_i hw
        cases h; subst hw
        rw [hi] at hS5; exact hS5
      · cases h
    · cases h
  propose v pay oc h := by
    simp only [ChainImplementation.viewInterrupt] at h
    split at h
    · rename_i w' b qc entry hi
      split at h
      · rename_i hw
        simp only [HotStuffViewAPI.InterruptR.propose.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        subst hw
        rw [hi] at hS5
        obtain ⟨he, hx, hp, rq, hr, -⟩ := hS5
        refine ⟨_, rq, HotStuffBlock.decodeProposal_encodeProposal _, ⟨_,
          HotStuffBlock.decodeProposal_encodeProposal _, hx, hr, he, hp⟩, rfl⟩
      · cases h
    · split at h <;> cases h
    · cases h
  unsealOk p h := by
    have h' : (AbstractChain.unsealAt (interpretPrivateCall pcall0 codec)
        (interpretPrivate st) ctx.toReads w p ()).isSome = true := by
      rw [unseal_eq hqv hl]; exact h
    exact proposalOk_of_unsealAt pcall0 codec st ctx.toReads w p h'
  entry q h := by
    rw [← checkEntry_agrees hqv hl w q]; exact h
  pqc q h := hS4 q h

theorem ctx_at {M C Nonce : Type} (codec : Codec.Bytes (View × M))
    (b : EnumeratedNetwork.Transition (JoinProgram.MapContext View C) Nonce)
    (w : View) (d : NodeID) (c : C) (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : JoinNetwork.baseTransitionAt codec b w = .local_ d c l) :
    ∃ jctx l0, b = .local_ d jctx l0 ∧ c = jctx.kctx w := by
  obtain ⟨c0, l0, hb⟩ := ProofStep.baseTransitionAt_dest codec b w d c l h
  subst hb
  exact ⟨c0, l0, rfl, ProofStep.baseTransitionAt_ctx codec d c0 l0 w d c l h⟩

theorem heldProposalOk_of {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) (r : ChainAPI.Reads)
    (w : View) (h : HeldOk pcall0 codec st)
    (hreq : ∀ id n p rq, HonestNode st.nodes id n →
      (viewNode n w).vproof.isSome = true →
      HotStuffBlock.decodeProposal (viewNode n w).vproof.get!.1 = some p →
      p.block.request = some rq → (r.checkRequest rq ()).isSome = true) :
    HeldProposalOk pcall0 codec st r w := by
  intro id n hn hv
  obtain ⟨rq, hok⟩ := h id n w hn hv
  obtain ⟨p, hd, _, hr, _⟩ := hok
  exact ⟨rq, ⟨p, hd, by assumption, hr, by assumption⟩,
    hreq id n p rq hn hv hd hr⟩

theorem payloadChecked_of {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P)
    (h : PayloadOk pcall0 codec st) : PayloadChecked pcall0 codec st := by
  intro id n w e hn he ⟨_, hps⟩
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hps
  have hc := h id n w q hn hq
  rw [hq]
  simp only [Option.get!_some, AbstractHotStuffView.checkCertificate]
  split_ifs with hv
  · simpa [privateCheckAny, checkAt, interpretPrivate, hv, he] using hc
  · simp only [earlierAt, RuntimeLibrary.FutureOption.get_of, hv, ↓reduceIte]
    exact hc

theorem unsealAt_eq {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) (r : ChainAPI.Reads)
    (w : View) (pay rq : ViewProof) (p : HotStuffBlock.Proposal)
    (hd : HotStuffBlock.decodeProposal pay = some p)
    (h : ProposalOk pcall0 codec st w pay rq)
    (hr : (r.checkRequest rq ()).isSome = true) :
    (AbstractChain.unsealAt (interpretPrivateCall pcall0 codec)
      (interpretPrivate st) r w pay ()).get!.1 =
      some (HotStuffBlock.encodeBlock p.block) := by
  obtain ⟨p', hd', hx, hq, he, hp⟩ := h
  rw [hd] at hd'; cases hd'
  simp only [AbstractChain.unsealAt, hd, hx, Bool.not_true, Bool.false_eq_true,
    ite_false]
  have he' : (interpretPrivateCall pcall0 codec).checkEntry (interpretPrivate st)
      w p.entry = true := he
  have hr' : (RuntimeLibrary.futureOptionBool (r.checkRequest rq)).force () =
      true := hr
  split
  · rename_i hq'; rw [hq] at hq'; cases hq'
  · rename_i rq' hq'
    rw [hq] at hq'; cases hq'
    simp [he', hr', hp]

theorem sendUnseals_of {M P : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M)) (st : State P) (r : ChainAPI.Reads)
    (w : View) (h : SendOk pcall0 codec st)
    (hreq : ∀ e val pay p rq, st.extra w = some e →
      e.send = some (val, some pay) →
      HotStuffBlock.decodeProposal pay = some p →
      p.block.request = some rq → (r.checkRequest rq ()).isSome = true) :
    SendUnseals pcall0 codec st r w := by
  intro e he ⟨hs1, hs2⟩
  obtain ⟨⟨val, opay⟩, hs⟩ := Option.isSome_iff_exists.mp hs1
  rw [hs] at hs2 ⊢
  simp only [Option.get!_some] at hs2 ⊢
  obtain ⟨pay, rfl⟩ := Option.isSome_iff_exists.mp hs2
  simp only [Option.get!_some]
  obtain ⟨p, rq, hd, hok, hv⟩ := h w e val pay he hs
  have hq : p.block.request = some rq := by
    obtain ⟨p', hd', -, hq, -⟩ := hok
    rw [hd] at hd'; cases hd'; exact hq
  have hr := hreq e val pay p rq he hs hd hq
  exact ⟨unseal_some_of pcall0 codec st r w pay rq hok hr,
    by rw [unsealAt_eq pcall0 codec st r w pay rq p hd hok hr, hv]⟩

theorem invarCtx_init {MPP M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (codec : Codec.Bytes (View × M))
    (pgen : Nat → MPP → HotStuffViewAPI.Parameters)
    (params : List (Option MPP)) (st : State P)
    (h : ProofBuilder.TreeOverNatInit pgen
      (AbstractHotStuffView.spec (Private := P) (Message := M)
        (Nonce := Nonce)) pcall0 params st) :
    EntryChecked pcall0 codec st ∧ HeldOk pcall0 codec st ∧
      PayloadOk pcall0 codec st ∧ SendOk pcall0 codec st := by
  have hrec := initRecords_of_init (Nonce := Nonce) pgen pcall0 params st h
  refine ⟨fun id n w hn hs => ?_, fun id n w hn hs => ?_,
    fun id n w q hn hq => ?_, fun w e val pay he hs => ?_⟩
  · rw [hrec id n w hn] at hs; simp [AbstractHotStuffView.initNode] at hs
  · rw [hrec id n w hn] at hs; simp [AbstractHotStuffView.initNode] at hs
  · rw [hrec id n w hn] at hq; simp [AbstractHotStuffView.initNode] at hq
  · obtain ⟨hm, _, _, hinit⟩ := h w
    have hge : Dafny.IMap.get st.extra w hm = e := by
      have := Dafny.IMap.get_eq st.extra w hm
      rw [he] at this
      exact (Option.some.inj this).symm
    have hn : e.send.isNone = true := by rw [← hge]; exact hinit.2.2.1
    rw [hs] at hn; cases hn

section Step

variable {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)

def StepCtxGood : Prop :=
  ∀ dest (jctx : JoinProgram.MapContext View HotStuffViewAPI.Context) l,
    tr.base = .local_ dest jctx l → ∀ w, CtxGood pcall0 codec st w (jctx.kctx w)

theorem stepCtxGood_of {id : NodeID} {evt : Runtime.Event}
    {qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query}
    (hqv : ChildQueryValid pcall0 crypto codec st id evt qy)
    (hl : ViewChangeLocalized pcall0 codec st qy)
    (hchain : ∀ dest (jctx : JoinProgram.MapContext View HotStuffViewAPI.Context) l,
      tr.base = .local_ dest jctx l → ∃ ctx : ChainAPI.Context,
      (∀ w, jctx.kctx w = chainCtx ctx qy w) ∧
      AbstractChain.PrepareQCChecks (interpretPrivateCall pcall0 codec)
        (interpretPrivate st) ctx.toReads ∧
      AbstractChain.InterruptOk (interpretPrivateCall pcall0 codec)
        (interpretPrivate st) ctx.toReads (ctx.interrupt ())) :
    StepCtxGood pcall0 codec st tr := by
  intro dest jctx l hb w
  obtain ⟨ctx, hk, hS4, hS5⟩ := hchain dest jctx l hb
  rw [hk w]
  exact ctxGood_chain hqv hl ctx hS4 hS5 w

theorem joinNode_good (hg : StepCtxGood pcall0 codec st tr) (id : NodeID)
    (n : Node) (hn : HonestNode st.nodes id n) (w : View)
    (x' : AbstractHotStuffView.Node)
    (hx' : joinNode pcall0 crypto codec st tr id n w = some x') :
    ∃ x, n w = some x ∧ (x' = x ∨ ∃ sp trk, sp.node = x ∧
      x' = AbstractHotStuffView.nextNodeLocal (pcallAt pcall0 codec w) crypto
        (JoinProgram.codecAt codec w) sp trk ∧
      ∀ d c l, trk.base = .local_ d c l → CtxGood pcall0 codec st w c) := by
  obtain ⟨x, e, hx, -, hc⟩ :=
    ProofStep.joinNode_cases_at pcall0 crypto codec st tr id n hn w x' hx'
  refine ⟨x, hx, ?_⟩
  rcases hc with hc | ⟨sp, hsp, -, hc⟩
  · exact Or.inl hc
  · refine Or.inr ⟨sp, _, hsp, hc, fun d c l hb => ?_⟩
    simp only [JoinNetwork.transitionAt] at hb
    obtain ⟨jctx, l0, htb, rfl⟩ := ctx_at codec tr.base w d c l hb
    exact hg d jctx l0 htb w

theorem viewNode_of_some {n : Node} {w : View} {x : AbstractHotStuffView.Node}
    (h : n w = some x) : viewNode n w = x := by simp [viewNode, h]

theorem entryChecked_step (hrefl : VcertxRefl pcall0 codec)
    (hstab : AnyStable pcall0 codec (interpretPrivate st)
      (postPriv pcall0 crypto codec st tr (joinNodes pcall0 crypto codec st tr)))
    (hg : StepCtxGood pcall0 codec st tr)
    (h : EntryChecked pcall0 codec st) :
    EntryChecked pcall0 codec
      ({ st with extra := joinExtra pcall0 crypto codec st tr,
                 nodes := joinNodes pcall0 crypto codec st tr } : State P) := by
  intro id n' w hn' hs
  obtain ⟨n, hn, rfl⟩ :=
    joinNodes_honest_pre pcall0 crypto codec st tr id n' hn'
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hs
  rw [hq, Option.get!_some]
  apply checkEntry_stable pcall0 crypto codec st tr _ hrefl hstab
  cases hx' : joinNode pcall0 crypto codec st tr id n w with
  | none => simp [viewNode, hx', AbstractHotStuffView.initNode] at hq
  | some x' =>
    rw [viewNode_of_some hx'] at hq
    obtain ⟨x, hx, hc⟩ := joinNode_good pcall0 crypto codec st tr hg id n hn w x' hx'
    have hold : ∀ q, x.eproof = some q →
        privateCheckEntry pcall0 codec (interpretPrivate st) w q = true := by
      intro q hq
      have := h id n w hn (by simp [viewNode_of_some hx, hq])
      rwa [viewNode_of_some hx, hq, Option.get!_some] at this
    rcases hc with rfl | ⟨sp, trk, hsp, rfl, hgood⟩
    · exact hold q hq
    · rcases nextNodeLocal_eproof_new _ crypto _ sp trk q hq with
        h1 | ⟨d, c, l, hb, hcase⟩
      · exact hold q (hsp ▸ h1)
      · have hcg := hgood d c l hb
        rcases hcase with h2 | ⟨v, pay, oc, hi, hpe⟩ | ⟨p, hu, hpe⟩ | h2
        · exact hcg.wake q h2
        · obtain ⟨-, rq, -, hok, -⟩ := hcg.propose v pay oc hi
          exact entry_of_proposalOk hok hpe
        · obtain ⟨rq, hok⟩ := hcg.unsealOk p hu
          exact entry_of_proposalOk hok hpe
        · exact hcg.entry q h2

theorem heldOk_step (hrefl : VcertxRefl pcall0 codec)
    (hstab : AnyStable pcall0 codec (interpretPrivate st)
      (postPriv pcall0 crypto codec st tr (joinNodes pcall0 crypto codec st tr)))
    (hg : StepCtxGood pcall0 codec st tr)
    (h : HeldOk pcall0 codec st) :
    HeldOk pcall0 codec
      ({ st with extra := joinExtra pcall0 crypto codec st tr,
                 nodes := joinNodes pcall0 crypto codec st tr } : State P) := by
  intro id n' w hn' hs
  obtain ⟨n, hn, rfl⟩ :=
    joinNodes_honest_pre pcall0 crypto codec st tr id n' hn'
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hs
  rw [hq, Option.get!_some]
  suffices hk : ∃ rq, ProposalOk pcall0 codec st w q.1 rq by
    obtain ⟨rq, hk⟩ := hk
    exact ⟨rq, proposalOk_stable pcall0 crypto codec st tr _ hrefl hstab w _ rq hk⟩
  cases hx' : joinNode pcall0 crypto codec st tr id n w with
  | none => simp [viewNode, hx', AbstractHotStuffView.initNode] at hq
  | some x' =>
    rw [viewNode_of_some hx'] at hq
    obtain ⟨x, hx, hc⟩ := joinNode_good pcall0 crypto codec st tr hg id n hn w x' hx'
    have hold : ∀ q, x.vproof = some q →
        ∃ rq, ProposalOk pcall0 codec st w q.1 rq := by
      intro q hq
      have := h id n w hn (by simp [viewNode_of_some hx, hq])
      rwa [viewNode_of_some hx, hq, Option.get!_some] at this
    rcases hc with rfl | ⟨sp, trk, hsp, rfl, hgood⟩
    · exact hold q hq
    · rcases nextNodeLocal_vproof_new _ crypto _ sp trk q hq with
        h1 | ⟨d, c, l, hb, hcase⟩
      · exact hold q (hsp ▸ h1)
      · have hcg := hgood d c l hb
        rcases hcase with ⟨v, oc, hi⟩ | hu
        · obtain ⟨-, rq, -, hok, -⟩ := hcg.propose v q.1 oc hi
          exact ⟨rq, hok⟩
        · exact hcg.unsealOk q.1 hu

theorem payloadOk_step
    (hstab : AnyStable pcall0 codec (interpretPrivate st)
      (postPriv pcall0 crypto codec st tr (joinNodes pcall0 crypto codec st tr)))
    (hg : StepCtxGood pcall0 codec st tr)
    (h : PayloadOk pcall0 codec st) :
    PayloadOk pcall0 codec
      ({ st with extra := joinExtra pcall0 crypto codec st tr,
                 nodes := joinNodes pcall0 crypto codec st tr } : State P) := by
  intro id n' w q hn' hq
  obtain ⟨n, hn, rfl⟩ :=
    joinNodes_honest_pre pcall0 crypto codec st tr id n' hn'
  apply hstab
  cases hx' : joinNode pcall0 crypto codec st tr id n w with
  | none => simp [viewNode, hx', AbstractHotStuffView.initNode] at hq
  | some x' =>
    rw [viewNode_of_some hx'] at hq
    obtain ⟨x, hx, hc⟩ := joinNode_good pcall0 crypto codec st tr hg id n hn w x' hx'
    have hold : ∀ q, x.payload = some q →
        privateCheckAny pcall0 codec (interpretPrivate st) q.1 = some q.2 :=
      fun q hq => h id n w q hn (by rw [viewNode_of_some hx, hq])
    rcases hc with rfl | ⟨sp, trk, hsp, rfl, hgood⟩
    · exact hold q hq
    · rcases nextNodeLocal_payload_new _ crypto _ sp trk q hq with
        h1 | ⟨d, c, l, hb, h2⟩
      · exact hold q (hsp ▸ h1)
      · exact (hgood d c l hb).pqc q h2

theorem joinExtra_send (w : View) (e e' : AbstractHotStuffView.ExtraState P)
    (he : st.extra w = some e)
    (he' : joinExtra pcall0 crypto codec st tr w = some e')
    (val : ViewValue) (pay : ViewProof)
    (hs : e'.send = some (val, some pay)) :
    e.send = some (val, some pay) ∨
      ∃ (d : NodeID) (jctx : JoinProgram.MapContext View HotStuffViewAPI.Context)
        (l : EnumeratedNetwork.LocalTransition Nonce) (oc : Option ValueCertificate),
        tr.base = .local_ d jctx l ∧
        (jctx.kctx w).interrupt () = .propose val pay oc := by
  have hm : Dafny.IMap.Mem st.extra w := by simp [Dafny.IMap.Mem, he]
  simp only [joinExtra, ProofBuilder.treeOverNatVertexExtra, hm, dite_true,
    Option.some.injEq] at he'
  subst he'
  have hge : Dafny.IMap.get st.extra w hm = e := by simp [Dafny.IMap.get, he]
  unfold ProofBuilder.treeOverNatVertexExtraKey at hs
  simp only [hge] at hs
  split at hs
  · left; exact hs
  · rcases nextBase_send (pcallAt pcall0 codec w) crypto
        (JoinProgram.codecAt codec w) _ _ val pay hs with
      hs | ⟨dest, ctx, l, x, oc, hb, hx, hi⟩
    · left; exact hs
    · right
      obtain ⟨hd, hsx⟩ := nodesOverNat_present st.nodes w dest x hx
      simp only [JoinNetwork.transitionAt] at hb
      obtain ⟨c0, l0, hw⟩ := ProofStep.baseTransitionAt_dest codec _ w dest ctx
        l hb
      obtain ⟨c1, l1, htb⟩ := ProofStep.wrap_dest crypto codec _ st tr.base
        dest c0 l0 hw
      rw [htb, ProofStep.wrap_local crypto codec _ st dest c1 l1 hd hsx] at hb
      have hctx := ProofStep.baseTransitionAt_ctx codec dest c1 l1 w dest ctx l hb
      subst hctx
      exact ⟨dest, c1, l1, oc, htb, hi⟩

theorem sendOk_step (hrefl : VcertxRefl pcall0 codec)
    (nodes' : List (Option Node))
    (hstab : AnyStable pcall0 codec (interpretPrivate st)
      (postPriv pcall0 crypto codec st tr nodes'))
    (hg : StepCtxGood pcall0 codec st tr)
    (h : SendOk pcall0 codec st) :
    SendOk pcall0 codec
      ({ st with extra := joinExtra pcall0 crypto codec st tr,
                 nodes := nodes' } : State P) := by
  intro w e' val pay he' hs
  have he'' : joinExtra pcall0 crypto codec st tr w = some e' := he'
  have hm : Dafny.IMap.Mem st.extra w := by
    simp only [joinExtra, ProofBuilder.treeOverNatVertexExtra] at he''
    split at he''
    · assumption
    · cases he''
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hm
  suffices hk : ∃ p rq, HotStuffBlock.decodeProposal pay = some p ∧
      ProposalOk pcall0 codec st w pay rq ∧
      val = some (HotStuffBlock.encodeBlock p.block) by
    obtain ⟨p, rq, hd, hok, hv⟩ := hk
    exact ⟨p, rq, hd,
      proposalOk_stable pcall0 crypto codec st tr _ hrefl hstab w _ rq hok, hv⟩
  rcases joinExtra_send pcall0 crypto codec st tr w e e' he he'' val pay hs with
    h1 | ⟨d, jctx, l, oc, hb, hi⟩
  · exact h w e val pay he h1
  · exact (hg d jctx l hb w).propose val pay oc hi

theorem invarCtx_step (hrefl : VcertxRefl pcall0 codec)
    (hlive : LiveViews st) (hvc : ViewChecksVoted pcall0 codec st)
    (hnc : NodeCertsChecked pcall0 codec st)
    (hvc' : ViewChecksVoted pcall0 codec
      ({ st with extra := joinExtra pcall0 crypto codec st tr,
                 nodes := joinNodes pcall0 crypto codec st tr } : State P))
    (hg : StepCtxGood pcall0 codec st tr)
    (h : EntryChecked pcall0 codec st ∧ HeldOk pcall0 codec st ∧
      PayloadOk pcall0 codec st ∧ SendOk pcall0 codec st) :
    let st' : State P := { st with extra := joinExtra pcall0 crypto codec st tr,
                                   nodes := joinNodes pcall0 crypto codec st tr }
    EntryChecked pcall0 codec st' ∧ HeldOk pcall0 codec st' ∧
      PayloadOk pcall0 codec st' ∧ SendOk pcall0 codec st' := by
  intro st'
  have hnc' := joinNodes_certsChecked pcall0 crypto codec st tr hlive hnc
  have hstab : AnyStable pcall0 codec (interpretPrivate st)
      (postPriv pcall0 crypto codec st tr (joinNodes pcall0 crypto codec st tr)) :=
    fun c v hc => checkAny_stable pcall0 crypto codec st st' tr rfl (Or.inr rfl)
      hvc hnc hvc' hnc' c v hc
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨entryChecked_step pcall0 crypto codec st tr hrefl hstab hg h1,
    heldOk_step pcall0 crypto codec st tr hrefl hstab hg h2,
    payloadOk_step pcall0 crypto codec st tr hstab hg h3,
    sendOk_step pcall0 crypto codec st tr hrefl _ hstab hg h4⟩

end Step

end InvarCtx

end ChainRestriction
