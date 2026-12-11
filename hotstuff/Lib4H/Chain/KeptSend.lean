import Lib4H.Chain.KeptExtra

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace KeptSend

variable {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))

open AbstractHotStuffView in
theorem nextBase_send_kept' (pc : PrivateCall P)
    (codecw : Codec.Bytes M) (stk : AbstractHotStuffView.State P)
    (trk : AbstractHotStuffView.Transition P Nonce) (s : ViewValue × Option ViewProof)
    (h : stk.extra.send = some s) :
    (nextBase pc crypto codecw stk trk).send = some s := by
  unfold nextBase
  split
  · exact h
  · unfold ifHonest
    split
    · simp [nextExtra, nextSend, proxy, h]; split <;> first | rfl | exact h
    · exact h

theorem joinExtra_send_kept' (st : State P)
    (tr : RefStep.ChildTr M P Nonce) (w : View) (e : AbstractHotStuffView.ExtraState P)
    (he : st.extra w = some e) (s : ViewValue × Option ViewProof)
    (hs : e.send = some s) :
    (joinExtra pcall0 crypto codec st tr w).bind (·.send) = some s := by
  have hm : Dafny.IMap.Mem st.extra w := by simp [Dafny.IMap.Mem, he]
  simp only [joinExtra, ProofBuilder.treeOverNatVertexExtra, hm, dite_true,
    Option.bind_some]
  have hge : Dafny.IMap.get st.extra w hm = e := by simp [Dafny.IMap.get, he]
  unfold ProofBuilder.treeOverNatVertexExtraKey
  simp only [hge]
  split
  · exact hs
  · exact nextBase_send_kept' crypto _ _ _ _ s hs

theorem post_send_kept (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (q : Option Query) {d : NodeID} {c : ChainAPI.Context}
    {l : EnumeratedNetwork.LocalTransition Nonce} (hb : tr.base = .local_ d c l)
    (w : View) (s : ViewValue × Option ViewProof)
    (hs : (interpretExtra st).send w = some s) :
    (interpretExtra (nextState pcall0 crypto codec st tr q)).send w = some s := by
  simp only [interpretExtra] at hs ⊢
  rw [Bridge.nextState_extra_local pcall0 crypto codec st q hb]
  cases he : st.extra w with
  | none => simp [he] at hs
  | some e =>
    simp only [he, Option.bind_some] at hs
    exact joinExtra_send_kept' pcall0 crypto codec st _ w e he s hs

theorem malicious_send_none (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (q : Option Query) (w : View)
    (hpost : (interpretExtra (nextState pcall0 crypto codec st tr q)).send w = none) :
    ¬ AbstractChain.MaliciousProposal (interpretPrivateCall pcall0 codec)
      (RefStep.ast st)
      (RefExtra.absTr pcall0 crypto codec st (nextState pcall0 crypto codec st tr q) tr) w := by
  intro hm
  unfold AbstractChain.MaliciousProposal at hm
  split at hm
  · rename_i d ctx cr src msg ps hb
    obtain ⟨hv, _, pay, hpay, _⟩ := hm
    simp only [interpretExtra] at hpost
    have hb' : tr.base = .local_ d ctx (.message cr src msg ps) := hb
    simp only [RefExtra.absTr, RefStep.interpretTransition, hb',
      AbstractChain.msgViewOf, EnumeratedNetwork.transitionEvent, hv,
      Option.bind_some, hpost, Option.isSome_none] at hpay
    simp at hpay
  · exact hm

open AbstractHotStuffView in
theorem nextBase_send_new (pc : PrivateCall P)
    (codecw : Codec.Bytes M) (stk : AbstractHotStuffView.State P)
    (trk : AbstractHotStuffView.Transition P Nonce) (s : ViewValue × Option ViewProof)
    (h0 : stk.extra.send = none)
    (h : (nextBase pc crypto codecw stk trk).send = some s) :
    ∃ (dest : NodeID) (ctx : HotStuffViewAPI.Context)
      (l : EnumeratedNetwork.LocalTransition Nonce) (x : AbstractHotStuffView.Node),
      trk.base = .local_ dest ctx l ∧ HonestNode stk.nodes dest x ∧
      ((HonestSendTransitionOk pc crypto (proxy stk x) trk ∧
          ∃ val pay oc, ctx.interrupt () = .propose val pay oc ∧ s = (val, some pay)) ∨
       (¬ HonestSendTransitionOk pc crypto (proxy stk x) trk ∧
          MaliciousSendTransitionOk (proxy stk x) trk ∧
          s = ((ctx.unseal_ trk.abs.msend.get! ()).get!.1, none))) := by
  unfold nextBase at h
  cases hb : trk.base with
  | global g => simp only [hb, h0] at h; cases h
  | local_ dest ctx l =>
    simp only [hb] at h
    unfold ifHonest at h
    split at h
    · rename_i x hx
      refine ⟨dest, ctx, l, x, rfl, hx, ?_⟩
      unfold nextExtra at h
      simp only [hb] at h
      split_ifs at h with hv
      · unfold nextSend at h
        have h0' : (proxy stk x).extra.send = none := h0
        simp only [h0', Option.isSome_none, Bool.false_eq_true, if_false] at h
        split_ifs at h with hH hM
        · left
          refine ⟨hH, ?_⟩
          rw [hb] at h
          simp only at h
          split at h
          · rename_i val pay oc hi
            exact ⟨val, pay, oc, hi, (Option.some.inj h).symm⟩
          · cases h
        · right
          refine ⟨hH, hM, ?_⟩
          rw [hb] at h
          exact (Option.some.inj h).symm
      · simp [proxy, h0] at h
    · simp [h0] at h

open AbstractHotStuffView in
theorem joinExtra_send_new (st : State P) (ctr : RefStep.ChildTr M P Nonce)
    (w : View) (e : AbstractHotStuffView.ExtraState P) (he : st.extra w = some e)
    (h0 : e.send = none) (s : ViewValue × Option ViewProof)
    (hs : (joinExtra pcall0 crypto codec st ctr w).bind (·.send) = some s) :
    ∃ (d : NodeID) (c1 : JoinProgram.MapContext View HotStuffViewAPI.Context)
      (l1 : EnumeratedNetwork.LocalTransition Nonce)
      (stk : AbstractHotStuffView.State P) (trk : AbstractHotStuffView.Transition P Nonce)
      (l : EnumeratedNetwork.LocalTransition Nonce) (x : AbstractHotStuffView.Node),
      ctr.base = .local_ d c1 l1 ∧ stk.extra = e ∧
      stk.nodes = ProofBuilder.nodesOverNat st.nodes w ∧
      trk.abs = ctr.abs w ∧
      trk.base = .local_ d (c1.kctx w) l ∧ HonestNode stk.nodes d x ∧
      ((HonestSendTransitionOk (pcallAt pcall0 codec w) crypto (proxy stk x) trk ∧
          ∃ val pay oc, (c1.kctx w).interrupt () = .propose val pay oc ∧
            s = (val, some pay)) ∨
       (¬ HonestSendTransitionOk (pcallAt pcall0 codec w) crypto (proxy stk x) trk ∧
          MaliciousSendTransitionOk (proxy stk x) trk ∧
          s = (((c1.kctx w).unseal_ trk.abs.msend.get! ()).get!.1, none))) := by
  have hm : Dafny.IMap.Mem st.extra w := by simp [Dafny.IMap.Mem, he]
  simp only [joinExtra, ProofBuilder.treeOverNatVertexExtra, hm, dite_true,
    Option.bind_some] at hs
  have hge : Dafny.IMap.get st.extra w hm = e := by simp [Dafny.IMap.get, he]
  unfold ProofBuilder.treeOverNatVertexExtraKey at hs
  simp only [hge] at hs
  split at hs
  · rw [h0] at hs; cases hs
  · obtain ⟨dest, ctx, l, x, hb, hx, harm⟩ :=
      nextBase_send_new crypto _ _ _ _ s h0 hs
    obtain ⟨hd, hsx⟩ := nodesOverNat_present st.nodes w dest x hx
    simp only [JoinNetwork.transitionAt] at hb
    obtain ⟨c0, l0, hw⟩ := ProofStep.baseTransitionAt_dest codec _ w dest ctx l hb
    obtain ⟨c1, l1, htb⟩ := ProofStep.wrap_dest crypto codec _ st ctr.base dest c0 l0 hw
    rw [htb, ProofStep.wrap_local crypto codec _ st dest c1 l1 hd hsx] at hb
    have hctx := ProofStep.baseTransitionAt_ctx codec dest c1 l1 w dest ctx l hb
    subst hctx
    exact ⟨dest, c1, l1, _, _, l, x, htb, rfl, rfl, rfl, by
      simp only [JoinNetwork.transitionAt, htb,
        ProofStep.wrap_local crypto codec _ st dest c1 l1 hd hsx]; exact hb, hx, harm⟩

def HonestAdopt : Prop :=
  ∀ (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (q : Option Query) (d : NodeID) (c : ChainAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (n : Node),
    RefAssemble.StepPremise pcall0 params crypto codec st tr q →
    tr.base = .local_ d c l → st.nodes[d]? = some (some n) →
    ∀ w, (interpretExtra st).send w = none →
      AbstractChain.HonestProposal (interpretPrivateCall pcall0 codec) crypto (RefStep.ast st)
        (RefExtra.absTr pcall0 crypto codec st (nextState pcall0 crypto codec st tr q) tr) w →
      (interpretExtra (nextState pcall0 crypto codec st tr q)).send w =
        AbstractChain.proposeSend (c.interrupt ())

def ByzantineAdopt : Prop :=
  ∀ (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (q : Option Query) (d : NodeID) (c : ChainAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (n : Node),
    RefAssemble.StepPremise pcall0 params crypto codec st tr q →
    tr.base = .local_ d c l → st.nodes[d]? = some (some n) →
    ∀ w s, (interpretExtra st).send w = none →
      ¬ AbstractChain.HonestProposal (interpretPrivateCall pcall0 codec) crypto (RefStep.ast st)
        (RefExtra.absTr pcall0 crypto codec st (nextState pcall0 crypto codec st tr q) tr) w →
      (interpretExtra (nextState pcall0 crypto codec st tr q)).send w = some s →
      AbstractChain.MaliciousProposal (interpretPrivateCall pcall0 codec) (RefStep.ast st)
        (RefExtra.absTr pcall0 crypto codec st (nextState pcall0 crypto codec st tr q) tr) w ∧
      (match (RefStep.interpretTransition pcall0 crypto codec st
          (nextState pcall0 crypto codec st tr q) tr).msend with
        | some pay =>
          (AbstractChain.unsealAt (interpretPrivateCall pcall0 codec)
            (interpretExtra st).priv c.toReads w pay ()).map fun x => (x.1, none)
        | none => none) = some s

def ViewHonestArm : Prop :=
  ∀ (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (q : Option Query) (d : NodeID) (c : ChainAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (n : Node),
    RefAssemble.StepPremise pcall0 params crypto codec st tr q →
    tr.base = .local_ d c l → st.nodes[d]? = some (some n) →
    ∀ (w : View) (e : AbstractHotStuffView.ExtraState P)
      (c1 : JoinProgram.MapContext View HotStuffViewAPI.Context)
      (l1 : EnumeratedNetwork.LocalTransition Nonce)
      (stk : AbstractHotStuffView.State P) (trk : AbstractHotStuffView.Transition P Nonce)
      (lk : EnumeratedNetwork.LocalTransition Nonce) (x : AbstractHotStuffView.Node),
      st.extra w = some e → e.send = none →
      (rTr crypto codec tr q).base = .local_ d c1 l1 → stk.extra = e →
      stk.nodes = ProofBuilder.nodesOverNat st.nodes w →
      trk.base = .local_ d (c1.kctx w) lk → HonestNode stk.nodes d x →
      AbstractHotStuffView.HonestSendTransitionOk (pcallAt pcall0 codec w) crypto (AbstractHotStuffView.proxy stk x) trk →
      AbstractChain.HonestProposal (interpretPrivateCall pcall0 codec) crypto (RefStep.ast st)
        (RefExtra.absTr pcall0 crypto codec st (nextState pcall0 crypto codec st tr q) tr) w

def ViewByzantineArm : Prop :=
  ∀ (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (q : Option Query) (d : NodeID) (c : ChainAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (n : Node),
    RefAssemble.StepPremise pcall0 params crypto codec st tr q →
    tr.base = .local_ d c l → st.nodes[d]? = some (some n) →
    ∀ (w : View) (e : AbstractHotStuffView.ExtraState P)
      (c1 : JoinProgram.MapContext View HotStuffViewAPI.Context)
      (l1 : EnumeratedNetwork.LocalTransition Nonce)
      (stk : AbstractHotStuffView.State P) (trk : AbstractHotStuffView.Transition P Nonce)
      (lk : EnumeratedNetwork.LocalTransition Nonce) (x : AbstractHotStuffView.Node),
      st.extra w = some e → e.send = none →
      (rTr crypto codec tr q).base = .local_ d c1 l1 → stk.extra = e →
      stk.nodes = ProofBuilder.nodesOverNat st.nodes w →
      trk.abs = (rTr crypto codec tr q).abs w →
      trk.base = .local_ d (c1.kctx w) lk → HonestNode stk.nodes d x →
      AbstractHotStuffView.MaliciousSendTransitionOk (AbstractHotStuffView.proxy stk x) trk →
      (interpretExtra (nextState pcall0 crypto codec st tr q)).send w =
        some (((c1.kctx w).unseal_ trk.abs.msend.get! ()).get!.1, none) →
      AbstractChain.MaliciousProposal (interpretPrivateCall pcall0 codec) (RefStep.ast st)
        (RefExtra.absTr pcall0 crypto codec st (nextState pcall0 crypto codec st tr q) tr) w ∧
      (match (RefStep.interpretTransition pcall0 crypto codec st
          (nextState pcall0 crypto codec st tr q) tr).msend with
        | some pay =>
          (AbstractChain.unsealAt (interpretPrivateCall pcall0 codec)
            (interpretExtra st).priv c.toReads w pay ()).map fun x => (x.1, none)
        | none => none) =
        (some (((c1.kctx w).unseal_ trk.abs.msend.get! ()).get!.1, none) :
          Option (ViewValue × Option ViewProof))

theorem byzantineAdopt_of (hhon : ViewHonestArm pcall0 params crypto codec)
    (hbyz : ViewByzantineArm pcall0 params crypto codec) :
    ByzantineAdopt pcall0 params crypto codec := by
  intro st tr q d c l n hP hb hsd w s hpre hH hpost
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp ((hP.1.2.2.2.1 w).1)
  have h0 : e.send = none := by simpa [interpretExtra, he] using hpre
  have hpost' := hpost
  simp only [interpretExtra] at hpost'
  rw [Bridge.nextState_extra_local pcall0 crypto codec st q hb] at hpost'
  obtain ⟨d', c1, l1, stk, trk, lk, x, htb, hse, hsn, hta, htrk, hx, harm⟩ :=
    joinExtra_send_new pcall0 crypto codec st _ w e he h0 s hpost'
  have hdd : d' = d := by
    cases q <;> simp [rTr, hb, ProofBuilder.restrictTransition] at htb <;> exact htb.1.symm
  subst hdd
  rcases harm with ⟨hh, _⟩ | ⟨_, hm, hs⟩
  · exact absurd (hhon st tr q d' c l n hP hb hsd w e c1 l1 stk trk lk x he h0 htb hse hsn
      htrk hx hh) hH
  · subst hs
    exact hbyz st tr q d' c l n hP hb hsd w e c1 l1 stk trk lk x he h0 htb hse hsn hta
      htrk hx hm hpost

theorem sendKept_of (hhon : HonestAdopt pcall0 params crypto codec)
    (hbyz : ByzantineAdopt pcall0 params crypto codec) :
    KeptExtra.SendKept pcall0 params crypto codec := by
  intro st tr q d c l n hP hb hsd w
  have hb' : (RefExtra.absTr pcall0 crypto codec st
      (nextState pcall0 crypto codec st tr q) tr).base = .local_ d c l := hb
  cases hpre : (interpretExtra st).send w with
  | some s =>
    rw [post_send_kept pcall0 crypto codec st tr q hb w s hpre]
    have hpre' : (RefStep.ast st).extra.send w = some s := hpre
    simp only [AbstractChain.nextSend, hpre', Option.isSome_some, ite_true]
  | none =>
    have hpre' : (RefStep.ast st).extra.send w = none := hpre
    unfold AbstractChain.nextSend
    rw [hb']
    simp only [hpre', Option.isSome_none, Bool.false_eq_true, ite_false]
    by_cases hH : AbstractChain.HonestProposal (interpretPrivateCall pcall0 codec) crypto
        (RefStep.ast st)
        (RefExtra.absTr pcall0 crypto codec st (nextState pcall0 crypto codec st tr q) tr) w
    · rw [if_pos hH]
      exact hhon st tr q d c l n hP hb hsd w hpre hH
    · rw [if_neg hH]
      cases hpost : (interpretExtra (nextState pcall0 crypto codec st tr q)).send w with
      | none =>
        rw [if_neg (malicious_send_none pcall0 crypto codec st tr q w hpost)]
      | some s =>
        obtain ⟨hM, hv⟩ := hbyz st tr q d c l n hP hb hsd w s hpre hH hpost
        rw [if_pos hM]
        exact hv.symm

theorem sendKept (hhon : HonestAdopt pcall0 params crypto codec)
    (hva : ViewHonestArm pcall0 params crypto codec)
    (hvb : ViewByzantineArm pcall0 params crypto codec) :
    KeptExtra.SendKept pcall0 params crypto codec :=
  sendKept_of pcall0 params crypto codec hhon (byzantineAdopt_of pcall0 params crypto codec hva hvb)

end KeptSend

end ChainRestriction
