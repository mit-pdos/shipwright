import Lib4H.Chain.KeptSend
import Lib4H.Chain.RefNodeLinks
import Lib4H.Chain.CommitVoteStep

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace KeptSendByz

variable {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))

def ViewLeaders (st : State P) : Prop :=
  ∀ w e, st.extra w = some e → (interpretExtra st).params.leader0 = e.params.leader0

def LeaderAgree : Prop :=
  ∀ (st : State P)
    (tr : AbstractNetwork.Transition ChainAPI.Context Nonce (ExtraTransition P))
    (q : Option Query),
    RefAssemble.StepPremise pcall0 params crypto codec st tr q → ViewLeaders st

open AbstractHotStuffView in
theorem joinExtra_send_new' (st : State P) (ctr : RefStep.ChildTr M P Nonce)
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
      JoinNetwork.baseTransitionAt codec (.local_ d c1 l1) w = .local_ d (c1.kctx w) l ∧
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
        ProofStep.wrap_local crypto codec _ st dest c1 l1 hd hsx]; exact hb, hb, hx, harm⟩

theorem no_leader (st : State P) (hlive : LiveViews st) (hpv : ViewParams st)
    (hla : ViewLeaders st) (w : View) (e : AbstractHotStuffView.ExtraState P)
    (he : st.extra w = some e)
    (h : ¬ ∃ node, HonestNode (ProofBuilder.nodesOverNat st.nodes w)
      (AbstractHotStuffView.leader e.params (ProofBuilder.nodesOverNat st.nodes w).length)
      node) :
    ¬ ∃ node, HonestNode (RefStep.ast st).nodes
      (AbstractChain.leader (RefStep.ast st).extra.params (RefStep.ast st).nodes.length w)
      node := by
  rintro ⟨node, hn⟩
  apply h
  have hL : AbstractChain.leader (RefStep.ast st).extra.params (RefStep.ast st).nodes.length w =
      AbstractHotStuffView.leader e.params (ProofBuilder.nodesOverNat st.nodes w).length := by
    simp only [AbstractChain.leader, AbstractHotStuffView.leader, RefStep.ast,
      List.length_map, ProofBuilder.nodesOverNat, Dafny.Seq.gen, List.length_ofFn,
      hla w e he, hpv w e he]
  rw [hL] at hn
  have hn' : (st.nodes.map fun o => o.map interpretNode)[
      AbstractHotStuffView.leader e.params (ProofBuilder.nodesOverNat st.nodes w).length]? =
      some (some node) := hn
  rw [List.getElem?_map] at hn'
  cases h1 : st.nodes[AbstractHotStuffView.leader e.params
      (ProofBuilder.nodesOverNat st.nodes w).length]? with
  | none => simp [h1] at hn'
  | some o =>
    cases o with
    | none => simp [h1] at hn'
    | some n0 =>
      exact ⟨_, viewNode_honest hlive (n := n0) h1 w⟩

theorem viewByzantineArm (hla : LeaderAgree pcall0 params crypto codec) :
    KeptSend.ViewByzantineArm pcall0 params crypto codec := by
  intro st tr q d c l n hP hb hsd w e c1 l1 stk trk lk x he h0 htb hse hsn hta htrk hx hm hpost
  have hinv := hP.1
  have hlive : LiveViews st := hinv.2.2.2.1
  have hmore : ChainMoreInvar pcall0 codec st := hinv.2.2.2.2
  have hd : d < st.nodes.length := (List.getElem?_eq_some_iff.mp hsd).1
  obtain ⟨qq, rfl⟩ : ∃ qq, q = some qq := by
    have h1 := hP.2.1.1
    rw [hb] at h1
    have : q.isSome = true := h1.1 ⟨hd, by
      rw [List.getElem!_eq_getElem?_getD, hsd]; rfl⟩
    exact Option.isSome_iff_exists.mp this
  have hqv : ChildQueryValid pcall0 crypto codec st d
      (EnumeratedNetwork.transitionEvent crypto tr.base) qq := by
    have := hP.2.1.2 qq rfl
    rw [hb] at this ⊢
    exact this
  have hrb := Bridge.rTr_base_local crypto codec (P := P) qq hb
  rw [htb] at hrb
  simp only [EnumeratedNetwork.Transition.local_.injEq] at hrb
  obtain ⟨-, hc1, hl1⟩ := hrb
  have hpost' := hpost
  simp only [interpretExtra] at hpost'
  rw [Bridge.nextState_extra_local pcall0 crypto codec st _ hb] at hpost'
  obtain ⟨d', c1', l1', stk', trk', l', x', htb', hse', hsn', hta', htrk', hbt', hx', harm⟩ :=
    joinExtra_send_new' pcall0 crypto codec st _ w e he h0 _ hpost'
  rw [htb] at htb'
  simp only [EnumeratedNetwork.Transition.local_.injEq] at htb'
  obtain ⟨rfl, rfl, rfl⟩ := htb'
  have hlok : (AbstractHotStuffView.proxy stk' x').leaderok =
      (AbstractHotStuffView.proxy stk x).leaderok := by
    simp only [AbstractHotStuffView.proxy, hse, hse', hsn, hsn']
  have hnlo : ¬ (AbstractHotStuffView.proxy stk x).leaderok = true := by
    have h := hm
    unfold AbstractHotStuffView.MaliciousSendTransitionOk at h
    rw [htrk] at h
    cases lk <;> simp only at h
    exact h.1
  rcases harm with ⟨hh, _⟩ | ⟨_, hm', _⟩
  · exfalso
    unfold AbstractHotStuffView.HonestSendTransitionOk at hh
    rw [htrk'] at hh
    cases l' <;> simp only at hh <;> exact hnlo (hlok ▸ hh.2.1)
  unfold AbstractHotStuffView.MaliciousSendTransitionOk at hm'
  rw [htrk'] at hm'
  cases l' with
  | timeout _ => exact hm'.elim
  | interrupt => exact hm'.elim
  | message cr src msg ps =>
  obtain ⟨-, -, hms, hun⟩ := hm'
  obtain ⟨jctx, mm, hj, hdec, -⟩ := baseTransitionAt_message codec _ w d _ cr src msg ps hbt'
  simp only [EnumeratedNetwork.Transition.local_.injEq] at hj
  obtain ⟨-, rfl, rfl⟩ := hj
  have hk := RefNodeLinks.hk_of codec _ qq c c1 hc1
  have hu := RefNodeJoin.hun_of hqv (viewChangeLocalized_of hqv hmore.params) c c1 hk w
  have hta2 : trk'.abs = trk.abs := by rw [hta', hta]
  rw [hta2] at hms hun
  subst hl1
  have hview : (interpretPrivateCall pcall0 codec).msgView msg = some w := by
    simp [interpretPrivateCall, hdec]
  have hpre : (st.extra w).bind (·.send) = none := by simp [he, h0]
  have hpost2 := hpost
  simp only [interpretExtra] at hpost2
  have hmsend : (RefStep.interpretTransition pcall0 crypto codec st
      (nextState pcall0 crypto codec st tr (some qq)) tr).msend = trk.abs.msend := by
    rw [hta, Bridge.rTr_abs]
    simp only [RefStep.interpretTransition, hb, EnumeratedNetwork.transitionEvent,
      AbstractChain.msgViewOf, hview, Option.bind_some, hpre, hpost2, Option.isNone_none,
      Option.isSome_some, and_self, ite_true]
  obtain ⟨pay, hpay⟩ := Option.isSome_iff_exists.mp hms
  rw [hpay] at hun
  simp only [Option.get!_some] at hun
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hun
  have hu' : (c1.kctx w).unseal_ = AbstractChain.unsealAt (interpretPrivateCall pcall0 codec)
      (interpretExtra st).priv c.toReads w := hu
  have hnl : ¬ ∃ node, HonestNode (ProofBuilder.nodesOverNat st.nodes w)
      (AbstractHotStuffView.leader e.params (ProofBuilder.nodesOverNat st.nodes w).length)
      node := by
    simpa [AbstractHotStuffView.proxy, hse, hsn] using hnlo
  refine ⟨?_, ?_⟩
  · unfold AbstractChain.MaliciousProposal
    simp only [hb]
    refine ⟨hview, no_leader st hlive hmore.params (hla st tr _ hP) w e he hnl, pay,
      by rw [hmsend, hpay], ?_⟩
    rw [← hu, hv]; rfl
  · rw [hmsend, hpay]
    simp only [← hu', Option.get!_some]
    rw [hv]; rfl

theorem sendKept (hhon : KeptSend.HonestAdopt pcall0 params crypto codec)
    (hva : KeptSend.ViewHonestArm pcall0 params crypto codec)
    (hla : LeaderAgree pcall0 params crypto codec) :
    KeptExtra.SendKept pcall0 params crypto codec :=
  KeptSend.sendKept pcall0 params crypto codec hhon hva (viewByzantineArm pcall0 params crypto codec hla)

end KeptSendByz

end ChainRestriction
