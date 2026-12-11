import Lib4H.Chain.KeptSend
import Lib4H.Chain.RefNodeLinks

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction
namespace KeptSendHon

variable {M P Nonce : Type}

theorem base_interrupt_of_sees (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))
    (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query) (c : ChainAPI.Context)
    (d : NodeID) (l : EnumeratedNetwork.LocalTransition Nonce) (w : View)
    (hs : AbstractChain.SeesInterrupt (interpretPrivateCall pcall0 codec) c l w) :
    JoinNetwork.baseTransitionAt codec
      (.local_ d (ChainImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto (.local_ d c l)) qy c) l) w =
      .local_ d ((ChainImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto (.local_ d c l)) qy c).kctx w) .interrupt := by
  cases l with
  | timeout t => simp [AbstractChain.SeesInterrupt] at hs
  | interrupt =>
    simp only [AbstractChain.SeesInterrupt] at hs
    subst hs
    simp [JoinNetwork.baseTransitionAt, EnumeratedNetwork.transitionEvent,
      ChainImplementation.context, JoinProgram.setOf_, Dafny.Seq.set_]
  | message cr src msg ps =>
    simp only [AbstractChain.SeesInterrupt, interpretPrivateCall] at hs
    cases hd : codec.dec msg with
    | none => simp [hd] at hs
    | some km =>
      simp only [hd, Option.map_some] at hs
      obtain ⟨hne, hw⟩ := hs
      have hnd : ([km.1, km.1+1] ++ (if (c.curView () = km.1 || c.curView () = km.1+1) then []
          else [c.curView ()])).Nodup := by
        split
        · simp_all
        · rename_i hc; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
          simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, List.nodup_nil, not_false_eq_true, and_true]
          generalize c.curView () = a at *; generalize km.1 = b at *
          grind
      have hmem : w ∈ ([km.1, km.1+1] ++ (if (c.curView () = km.1 || c.curView () = km.1+1) then []
          else [c.curView ()])) := by
        split
        · rename_i hc; simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
          simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false]
          generalize c.curView () = a at *; generalize km.1 = b at *
          grind
        · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
            or_false]
          generalize c.curView () = a at *; generalize km.1 = b at *
          grind
      have hne' : km.1 ≠ w := fun e => hne e.symm
      simp only [JoinNetwork.baseTransitionAt, EnumeratedNetwork.transitionEvent,
        ChainImplementation.context, hd, hne', ite_false]
      simp only [RefNodeSame.iter_card _ hnd, hmem, ite_true]

open AbstractHotStuffView in
theorem extra'_send_honest (pc : Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
    (crypto : Cryptosystem Nonce) (codecw : Codec.Bytes M)
    (stk : AbstractHotStuffView.State P) (trk : AbstractHotStuffView.Transition P Nonce)
    (d : NodeID) (ctx : HotStuffViewAPI.Context) (x : AbstractHotStuffView.Node)
    (hb : trk.base = .local_ d ctx .interrupt) (hx : HonestNode stk.nodes d x)
    (hH : HonestSendTransitionOk (pc codecw) crypto (proxy stk x) trk)
    (val : ViewValue) (pay : ViewProof) (oc : Option ValueCertificate)
    (hi : ctx.interrupt () = .propose val pay oc) :
    ((AbstractHotStuffView.spec (Private := P) (Message := M) (Nonce := Nonce)).extra'
      crypto codecw pc stk trk).send = some (val, some pay) := by
  have hd : d < stk.nodes.length := (List.getElem?_eq_some_iff.mp hx).1
  have hsn : stk.extra.send.isNone = true := by
    simp only [HonestSendTransitionOk, hb] at hH; exact hH.2.2.1
  have hvp : (nextNodeViewProof (pc codecw) crypto (proxy stk x) trk).isSome = true := by
    unfold nextNodeViewProof
    split
    · assumption
    · rename_i hv
      rw [hb]
      simp only
      have hw : InterruptWakeTransitionOk (pc codecw) crypto (proxy stk x) trk := by
        simp only [InterruptWakeTransitionOk, hb, hi, and_true]
        exact ⟨hd, by simpa using hv⟩
      simp only [hw, hi, ite_true, Option.isSome_some]
      simp
  show (nextBase (pc codecw) crypto codecw stk trk).send = _
  unfold nextBase
  rw [hb]
  simp only [ifHonest, hx]
  unfold nextExtra
  rw [hb]
  simp only [hvp, imp_true_iff, ite_true]
  unfold nextSend
  have hsn' : (proxy stk x).extra.send.isSome = false := by
    simpa [proxy] using hsn
  simp only [hsn', Bool.false_eq_true, ite_false, hH, ite_true, hb, hi]

open AbstractHotStuffView in
theorem extra'_send_honest_msg (pc : Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
    (crypto : Cryptosystem Nonce) (codecw : Codec.Bytes M)
    (stk : AbstractHotStuffView.State P) (trk : AbstractHotStuffView.Transition P Nonce)
    (d : NodeID) (ctx : HotStuffViewAPI.Context) (x : AbstractHotStuffView.Node)
    {cr : Runtime.Time} {src : NodeID} {msg : Runtime.Message}
    {ps : List (Runtime.Message × Nonce)}
    (hb : trk.base = .local_ d ctx (.message cr src msg ps)) (hx : HonestNode stk.nodes d x)
    (hH : HonestSendTransitionOk (pc codecw) crypto (proxy stk x) trk)
    (val : ViewValue) (pay : ViewProof) (oc : Option ValueCertificate)
    (hi : ctx.interrupt () = .propose val pay oc) :
    ((AbstractHotStuffView.spec (Private := P) (Message := M) (Nonce := Nonce)).extra'
      crypto codecw pc stk trk).send = some (val, some pay) := by
  have hd : d < stk.nodes.length := (List.getElem?_eq_some_iff.mp hx).1
  have hve : VoteEntersOnStep (pc codecw) crypto (proxy stk x) trk := by
    have h := hH
    simp only [HonestSendTransitionOk, hb] at h; exact h.2.2.2.1
  have hsn : stk.extra.send.isNone = true := by
    have h := hH
    simp only [HonestSendTransitionOk, hb] at h; exact h.2.2.1
  have hvp : (nextNodeViewProof (pc codecw) crypto (proxy stk x) trk).isSome = true := by
    unfold nextNodeViewProof
    split
    · assumption
    · rename_i hv
      have hw : InterruptWakeTransitionOk (pc codecw) crypto (proxy stk x) trk := by
        unfold InterruptWakeTransitionOk
        rw [hb]
        simp only [hi, and_true]
        exact ⟨hd, by simpa using hv, hve⟩
      rw [hb]
      simp only
      simp only [hw, hi, ite_true, Option.isSome_some]
      simp
  show (nextBase (pc codecw) crypto codecw stk trk).send = _
  unfold nextBase
  rw [hb]
  simp only [ifHonest, hx]
  unfold nextExtra
  rw [hb]
  simp only [hvp, imp_true_iff, ite_true]
  unfold nextSend
  have hsn' : (proxy stk x).extra.send.isSome = false := by
    simpa [proxy] using hsn
  simp only [hsn', Bool.false_eq_true, ite_false, hH, ite_true, hb, hi]

open AbstractHotStuffView in
theorem voteEnters_iff (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) {st : State P} {d : NodeID}
    {qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query} {ctx : ChainAPI.Context}
    {cr : Runtime.Time} {src : NodeID} {msg : Runtime.Message}
    {ps : List (Runtime.Message × Nonce)}
    (hq : ChildQueryValid pcall0 crypto codec st d
      (EnumeratedNetwork.transitionEvent crypto (.local_ d ctx (.message cr src msg ps))) qy)
    (hpv : ViewParams st) (w : View) (e : AbstractHotStuffView.ExtraState P) (he : st.extra w = some e)
    (sp : StateProxy P) (hsp : sp.extra.priv = e.priv)
    (trk : AbstractHotStuffView.Transition P Nonce)
    (htk : trk.base = .local_ d ((ChainImplementation.context codec
      (EnumeratedNetwork.transitionEvent crypto (.local_ d ctx (.message cr src msg ps)))
        qy ctx).kctx w) (.message cr src msg ps))
    (hmv : (interpretPrivateCall pcall0 codec).msgView msg = some w) :
    VoteEntersOnStep (pcallAt pcall0 codec w) crypto sp trk ↔
      sp.node.eproof.isNone = true ∧
      AbstractChain.EntryVoteStep (interpretPrivateCall pcall0 codec)
        (RefStep.ast st).extra.priv d
        (EnumeratedNetwork.transitionEvent crypto (.local_ d ctx (.message cr src msg ps))) w := by
  have hent := (RefNodeLinks.hpriv_of pcall0 codec hpv d w e he).2.2.2.2.2.1
  have hchkE := RefNodeLinks.hchkE_of hq hpv ctx _
    (RefNodeLinks.hk_of codec
      (EnumeratedNetwork.transitionEvent crypto (.local_ d ctx (.message cr src msg ps)))
      qy ctx _ rfl)
  simp only [EnumeratedNetwork.transitionEvent] at hchkE
  simp only [VoteEntersOnStep, htk, EnumeratedNetwork.transitionEvent,
    AbstractChain.EntryVoteStep, AbstractChain.voteEntry, hmv, if_true, hent, hsp]
  cases (pcallAt pcall0 codec w).eproof e.priv d msg
    (EnumeratedNetwork.signMessages crypto ps src) <;> simp [hchkE]

def LeaderAgree (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
  ∀ (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (q : Option Query),
    RefAssemble.StepPremise pcall0 params crypto codec st tr q →
    ∀ w e, st.extra w = some e → e.params.leader0 = (interpretExtra st).params.leader0

theorem honestAdopt (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (hla : LeaderAgree pcall0 params crypto codec) :
    KeptSend.HonestAdopt pcall0 params crypto codec := by
  intro st tr q d c l n hP hb hsd w hpre hH
  have hd : d < st.nodes.length := (List.getElem?_eq_some_iff.mp hsd).1
  have hsx : (st.nodes[d]'hd).isSome = true := by
    rw [(List.getElem?_eq_some_iff.mp hsd).2]; rfl
  obtain ⟨qy, rfl⟩ : ∃ qy, q = some qy := by
    have := hP.2.1.1
    rw [hb] at this
    simp only [hd, hsx, getElem!_pos st.nodes d hd, and_self, true_iff] at this
    exact Option.isSome_iff_exists.mp this
  have hb' : (RefExtra.absTr pcall0 crypto codec st
      (nextState pcall0 crypto codec st tr (some qy)) tr).base = .local_ d c l := hb
  simp only [AbstractChain.HonestProposal] at hH
  rw [hb] at hH
  obtain ⟨hlead, -, hsee, hint⟩ := hH
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp ((hP.1.2.2.2.1 w).1)
  have h0 : e.send = none := by simpa [interpretExtra, he] using hpre
  simp only [interpretExtra]
  rw [Bridge.nextState_extra_local pcall0 crypto codec st (some qy) hb]
  have hm : Dafny.IMap.Mem st.extra w := by simp [Dafny.IMap.Mem, he]
  simp only [joinExtra, ProofBuilder.treeOverNatVertexExtra, hm, dite_true,
    Option.bind_some]
  have hge : Dafny.IMap.get st.extra w hm = e := by simp [Dafny.IMap.get, he]
  unfold ProofBuilder.treeOverNatVertexExtraKey
  simp only [hge]
  have hrb := Bridge.rTr_base_local (P := P) crypto codec qy hb
  have hx := viewNode_honest hP.1.2.2.2.1 hsd w
  obtain ⟨b, qc, en, hci⟩ : ∃ b qc en, c.interrupt () = .propose w b qc en := by
    revert hint; cases c.interrupt () <;> simp
  have hlen : (ProofBuilder.nodesOverNat st.nodes w).length = st.nodes.length := by
    simp [ProofBuilder.nodesOverNat]
  have hvl : d = AbstractHotStuffView.leader e.params
      (ProofBuilder.nodesOverNat st.nodes w).length := by
    rw [hlead]
    simp only [AbstractChain.leader, AbstractHotStuffView.leader, hlen,
      hP.1.2.2.2.2.params w e he, hla st tr _ hP w e he, RefStep.ast, List.length_map]
  rcases hsee (interpretNode n) (by simp [RefStep.ast, HonestNode, hsd]) with hs | ⟨hen, hev⟩
  swap
  ·
    have hq : ChildQueryValid pcall0 crypto codec st d
        (EnumeratedNetwork.transitionEvent crypto (.local_ d c l)) qy := by
      have := hP.2.1.2 qy rfl
      rw [hb] at this
      exact this
    cases l with
    | timeout t => simp [AbstractChain.EntryVoteStep, AbstractChain.voteEntry,
        EnumeratedNetwork.transitionEvent] at hev
    | interrupt => simp [AbstractChain.EntryVoteStep, AbstractChain.voteEntry,
        EnumeratedNetwork.transitionEvent] at hev
    | message cr src msg ps =>
    have hmv : (interpretPrivateCall pcall0 codec).msgView msg = some w := by
      by_contra hc
      simp [AbstractChain.EntryVoteStep, AbstractChain.voteEntry,
        EnumeratedNetwork.transitionEvent, hc] at hev
    obtain ⟨km, hkm, hk1⟩ : ∃ km, codec.dec msg = some km ∧ km.1 = w := by
      simpa [interpretPrivateCall, Option.map_eq_some_iff] using hmv
    have hA : JoinNetwork.baseTransitionAt codec
        (.local_ d (ChainImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto (.local_ d c (.message cr src msg ps))) qy c)
          (.message cr src msg ps)) w =
        .local_ d ((ChainImplementation.context codec
          (EnumeratedNetwork.transitionEvent crypto (.local_ d c (.message cr src msg ps)))
            qy c).kctx w) (.message cr src msg ps) := by
      simp [JoinNetwork.baseTransitionAt, hkm, hk1]
    simp only [JoinNetwork.transitionAt, hrb,
      ProofStep.wrap_local crypto codec _ st d _ _ hd hsx, hb, hA]
    have hvi : ((ChainImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto (.local_ d c (.message cr src msg ps))) qy c).kctx
          w).interrupt () =
        .propose (some (HotStuffBlock.encodeBlock b))
          (HotStuffBlock.encodeProposal { block := b, highQC := qc, entry := en }) qc := by
      rw [ProofStep.context_kctx]
      simp [ChainImplementation.viewInterrupt, hci]
    rw [extra'_send_honest_msg _ crypto _ _ _ d _ (viewNode n w) rfl hx ?_ _ _ _ hvi, hci]
    · rfl
    · simp only [AbstractHotStuffView.HonestSendTransitionOk, AbstractHotStuffView.proxy, hvi]
      refine ⟨hvl, ?_, by simp [h0], ?_, trivial⟩
      · rw [← hvl]
        simpa using ⟨_, hx⟩
      · exact (voteEnters_iff pcall0 crypto codec hq hP.1.2.2.2.2.params w e he _ rfl _
          rfl hmv).2 ⟨hen, hev⟩
  have hA := base_interrupt_of_sees pcall0 crypto codec qy c d l w hs
  simp only [JoinNetwork.transitionAt, hrb,
    ProofStep.wrap_local crypto codec _ st d _ l hd hsx, hb, hA]
  have hvi : ((ChainImplementation.context codec
      (EnumeratedNetwork.transitionEvent crypto (.local_ d c l)) qy c).kctx w).interrupt () =
      .propose (some (HotStuffBlock.encodeBlock b))
        (HotStuffBlock.encodeProposal { block := b, highQC := qc, entry := en }) qc := by
    rw [ProofStep.context_kctx]
    simp [ChainImplementation.viewInterrupt, hci]
  rw [extra'_send_honest _ crypto _ _ _ d _ (viewNode n w) rfl hx ?_ _ _ _ hvi, hci]
  · rfl
  · simp only [AbstractHotStuffView.HonestSendTransitionOk, AbstractHotStuffView.proxy, hvi]
    refine ⟨hvl, ?_, by simp [h0], trivial⟩
    rw [← hvl]
    simpa using ⟨_, hx⟩

open AbstractHotStuffView in
theorem joinExtra_send_new_at (pcall0 : PrePrivateCall M P) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (st : State P) (ctr : RefStep.ChildTr M P Nonce)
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
      trk.base = .local_ d (c1.kctx w) l ∧
      JoinNetwork.baseTransitionAt codec (.local_ d c1 l1) w = trk.base ∧
      HonestNode stk.nodes d x ∧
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
      KeptSend.nextBase_send_new crypto _ _ _ _ s h0 hs
    obtain ⟨hd, hsx⟩ := nodesOverNat_present st.nodes w dest x hx
    simp only [JoinNetwork.transitionAt] at hb
    obtain ⟨c0, l0, hw⟩ := ProofStep.baseTransitionAt_dest codec _ w dest ctx l hb
    obtain ⟨c1, l1, htb⟩ := ProofStep.wrap_dest crypto codec _ st ctr.base dest c0 l0 hw
    rw [htb, ProofStep.wrap_local crypto codec _ st dest c1 l1 hd hsx] at hb
    have hctx := ProofStep.baseTransitionAt_ctx codec dest c1 l1 w dest ctx l hb
    subst hctx
    exact ⟨dest, c1, l1, _, _, l, x, htb, rfl, rfl, rfl, by
      simp only [JoinNetwork.transitionAt, htb,
        ProofStep.wrap_local crypto codec _ st dest c1 l1 hd hsx]; exact hb, by
      simp only [JoinNetwork.transitionAt, htb,
        ProofStep.wrap_local crypto codec _ st dest c1 l1 hd hsx], hx, harm⟩

def ViewHonestArmAt (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) : Prop :=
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
      trk.base = .local_ d (c1.kctx w) lk →
      JoinNetwork.baseTransitionAt codec (.local_ d c1 l1) w = trk.base →
      HonestNode stk.nodes d x →
      AbstractHotStuffView.HonestSendTransitionOk (pcallAt pcall0 codec w) crypto (AbstractHotStuffView.proxy stk x) trk →
      AbstractChain.HonestProposal (interpretPrivateCall pcall0 codec) crypto (RefStep.ast st)
        (RefExtra.absTr pcall0 crypto codec st (nextState pcall0 crypto codec st tr q) tr) w

theorem viewHonestArmAt (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (hla : LeaderAgree pcall0 params crypto codec) :
    ViewHonestArmAt pcall0 params crypto codec := by
  intro st tr q d c l n hP hb hsd w e c1 l1 stk trk lk x he h0 htb hse hsn htrk hlink hx hh
  have hd : d < st.nodes.length := (List.getElem?_eq_some_iff.mp hsd).1
  have hsx : (st.nodes[d]'hd).isSome = true := by
    rw [(List.getElem?_eq_some_iff.mp hsd).2]; rfl
  obtain ⟨qy, rfl⟩ : ∃ qy, q = some qy := by
    have := hP.2.1.1
    rw [hb] at this
    simp only [hd, hsx, getElem!_pos st.nodes d hd, and_self, true_iff] at this
    exact Option.isSome_iff_exists.mp this
  rw [Bridge.rTr_base_local (P := P) crypto codec qy hb] at htb
  cases htb
  have hb' : (RefExtra.absTr pcall0 crypto codec st
      (nextState pcall0 crypto codec st tr (some qy)) tr).base = .local_ d c l := hb
  simp only [AbstractChain.HonestProposal]
  rw [hb']
  simp only [AbstractHotStuffView.HonestSendTransitionOk, AbstractHotStuffView.proxy,
    htrk] at hh
  cases lk with
  | timeout t => exact hh.elim
  | message cr src msg ps =>
  simp only at hh ⊢
  obtain ⟨hvl, -, -, hve, hpr⟩ := hh
  obtain ⟨jctx, m, hl0, hdec, -⟩ := baseTransitionAt_message codec _ w d _
    cr src msg ps (hlink.trans htrk)
  injection hl0 with _ _ hl'
  subst hl'
  have hmv : (interpretPrivateCall pcall0 codec).msgView msg = some w := by
    simp [interpretPrivateCall, hdec]
  have hq : ChildQueryValid pcall0 crypto codec st d
      (EnumeratedNetwork.transitionEvent crypto (.local_ d c (.message cr src msg ps))) qy := by
    have := hP.2.1.2 qy rfl
    rw [hb] at this
    exact this
  obtain ⟨hen, hev⟩ := (voteEnters_iff pcall0 crypto codec hq hP.1.2.2.2.2.params w e he _
    (by simp [hse]) trk (by rw [htrk, hb]) hmv).1 hve
  have hxv : x = viewNode n w := by
    have h1 := viewNode_honest hP.1.2.2.2.1 hsd w
    rw [← hsn] at h1
    have h2 := Eq.trans (Eq.symm hx) h1
    simpa using h2
  subst hxv
  refine ⟨?_, ⟨interpretNode n, by simp [RefStep.ast, HonestNode, hsd]⟩, ?_, ?_⟩
  · rw [hvl]
    have hlen : (ProofBuilder.nodesOverNat st.nodes w).length = st.nodes.length := by
      simp [ProofBuilder.nodesOverNat]
    simp only [AbstractChain.leader, AbstractHotStuffView.leader, hse, hsn, hlen,
      hP.1.2.2.2.2.params w e he, hla st tr _ hP w e he, RefStep.ast, List.length_map]
  · intro node hnode
    obtain rfl : node = interpretNode n := by
      simp [RefStep.ast, HonestNode, hsd] at hnode
      exact hnode.symm
    exact Or.inr ⟨hen, hev⟩
  · revert hpr
    split
    · rename_i val pay oc hi
      intro _
      rw [ProofStep.context_kctx] at hi
      obtain ⟨b, qc, en, hci⟩ := ProofStep.viewInterrupt_propose c w val pay oc hi
      simp [hci]
    · simp
  | interrupt =>
  simp only at hh ⊢
  obtain ⟨hvl, -, -, hpr⟩ := hh
  have hsee := RefNodeLinks.hsee_of pcall0 crypto codec qy c d l _ rfl w (by rw [← hb]; exact hlink.trans htrk)
  refine ⟨?_, ⟨interpretNode n, by simp [RefStep.ast, HonestNode, hsd]⟩, fun _ _ => Or.inl hsee, ?_⟩
  · rw [hvl]
    have hlen : (ProofBuilder.nodesOverNat st.nodes w).length = st.nodes.length := by
      simp [ProofBuilder.nodesOverNat]
    simp only [AbstractChain.leader, AbstractHotStuffView.leader, hse, hsn, hlen,
      hP.1.2.2.2.2.params w e he, hla st tr _ hP w e he, RefStep.ast, List.length_map]
  · revert hpr
    split
    · rename_i val pay oc hi
      intro _
      rw [ProofStep.context_kctx] at hi
      obtain ⟨b, qc, en, hci⟩ := ProofStep.viewInterrupt_propose c w val pay oc hi
      simp [hci]
    · simp

theorem byzantineAdopt_at (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (hhon : ViewHonestArmAt pcall0 params crypto codec)
    (hbyz : KeptSend.ViewByzantineArm pcall0 params crypto codec) :
    KeptSend.ByzantineAdopt pcall0 params crypto codec := by
  intro st tr q d c l n hP hb hsd w s hpre hH hpost
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp ((hP.1.2.2.2.1 w).1)
  have h0 : e.send = none := by simpa [interpretExtra, he] using hpre
  have hpost' := hpost
  simp only [interpretExtra] at hpost'
  rw [Bridge.nextState_extra_local pcall0 crypto codec st q hb] at hpost'
  obtain ⟨d', c1, l1, stk, trk, lk, x, htb, hse, hsn, hta, htrk, hlink, hx, harm⟩ :=
    joinExtra_send_new_at pcall0 crypto codec st _ w e he h0 s hpost'
  have hdd : d' = d := by
    cases q <;> simp [rTr, hb, ProofBuilder.restrictTransition] at htb <;> exact htb.1.symm
  subst hdd
  rcases harm with ⟨hh, _⟩ | ⟨_, hm, hs⟩
  · exact absurd (hhon st tr q d' c l n hP hb hsd w e c1 l1 stk trk lk x he h0 htb hse hsn
      htrk hlink hx hh) hH
  · subst hs
    exact hbyz st tr q d' c l n hP hb hsd w e c1 l1 stk trk lk x he h0 htb hse hsn hta
      htrk hx hm hpost

theorem sendKept (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M)) (hla : LeaderAgree pcall0 params crypto codec)
    (hvb : KeptSend.ViewByzantineArm pcall0 params crypto codec) :
    KeptExtra.SendKept pcall0 params crypto codec :=
  KeptSend.sendKept_of pcall0 params crypto codec (honestAdopt pcall0 params crypto codec hla)
    (byzantineAdopt_at pcall0 params crypto codec
      (viewHonestArmAt pcall0 params crypto codec hla) hvb)

end KeptSendHon
end ChainRestriction
