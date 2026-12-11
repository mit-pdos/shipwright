import Lib4H.Chain.KeptExtra
import Lib4H.Chain.EdgeStepAll
import Lib4H.Chain.Stability
import Lib4H.Chain.CtxGaps

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace KeptCert

theorem unseal_request (r : ChainAPI.Reads)
    (qy : ProgramBuilder.NatQuery HotStuffViewAPI.Query) (w : View)
    (pay : ViewProof) (v : ViewValue × Option ValueCertificate)
    (h : (ChainImplementation.unsealProposal r qy w pay).get () = some v) :
    ∃ p, HotStuffBlock.decodeProposal pay = some p ∧
      v.1 = some (HotStuffBlock.encodeBlock p.block) ∧
      ∃ rq, p.block.request = some rq ∧ (r.checkRequest rq ()).isSome = true := by
  unfold ChainImplementation.unsealProposal at h
  cases hd : HotStuffBlock.decodeProposal pay with
  | none => simp [hd] at h
  | some p =>
    simp only [hd] at h
    split at h
    · simp at h
    · cases hr : p.block.request with
      | none => simp [hr] at h
      | some rq =>
        simp only [hr] at h
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          simp only [Option.some.injEq] at h
          refine ⟨p, rfl, by rw [← h], rq, hr, ?_⟩
          simpa [RuntimeLibrary.futureOptionBool] using hc.1.2
        · cases h

theorem newVoter (nodes nodes' : List (Option Node)) (w : View) (val : ViewValue)
    (d : NodeID)
    (hhon : EnumeratedNetwork.honestNodes nodes' = EnumeratedNetwork.honestNodes nodes)
    (hlen : nodes'.length = nodes.length)
    (hsame : ∀ i (hi : i < nodes.length) (hi' : i < nodes'.length), i ≠ d →
      nodes'[i] = nodes[i])
    (hpost : AbstractHotStuffView.computePrepareSend (viewNodes nodes' w) = some val)
    (hpre : AbstractHotStuffView.computePrepareSend (viewNodes nodes w) ≠ some val) :
    ∃ n', nodes'[d]? = some (some n') ∧ (viewNode n' w).pvote.map (·.1) = some val ∧
      ∀ n, nodes[d]? = some (some n) → (viewNode n w).pvote.map (·.1) ≠ some val := by
  apply Classical.byContradiction
  intro hc
  apply hpre
  refine computePrepareSend_stable nodes' nodes w val hhon.symm hlen.symm ?_ hpost
  intro i hi hi' hv
  simp only [prepareVoters] at hv ⊢
  rw [gen_getElem] at hv ⊢
  simp only [Fin.getElem_fin, Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
  by_cases hid : i = d
  · subst hid
    obtain ⟨hs, hv⟩ := hv
    obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.mp hs
    rw [hn'] at hv
    simp only [Option.get!_some] at hv
    have hd' : nodes'[i]? = some (some n') := by
      rw [List.getElem?_eq_getElem hi]; exact congrArg some hn'
    cases hn : nodes[i] with
    | none =>
      exfalso; apply hc
      refine ⟨n', hd', hv, fun n h => ?_⟩
      rw [List.getElem?_eq_getElem hi', hn] at h; cases h
    | some n =>
      refine ⟨rfl, ?_⟩
      simp only [Option.get!_some]
      apply Classical.byContradiction
      intro hne
      apply hc
      refine ⟨n', hd', hv, fun m h => ?_⟩
      rw [List.getElem?_eq_getElem hi', hn] at h
      cases h; exact hne
  · rw [hsame i hi' hi hid] at hv; exact hv

variable {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))

theorem newCertifiedChecked_of :
    KeptExtra.NewCertifiedChecked pcall0 params crypto codec := by
  intro st tr q d c l n hP hb hsd w b rq hpre hpost hrq
  obtain ⟨hI, hQ, hA⟩ := hP
  have hlive : LiveViews st := hI.2.2.2.1
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hsd
  cases q with
  | none =>
    exfalso
    have := hQ.1
    rw [hb] at this
    simpa using this.mp ⟨hlt, by rw [getElem!_pos st.nodes d hlt, heq]; rfl⟩
  | some qy =>
    have hn : HonestNode st.nodes d n := hsd
    simp only [aCond, ProofBuilder.ContextStepAt, AbstractChain.contextStep,
      AbstractChain.ContextStep, hb] at hA
    have hN : (ProofBuilder.semiInterpretStateExtra codec
        (refinement pcall0 params crypto).refst
        (refinement pcall0 params crypto).refn st).nodes =
        st.nodes.map (Option.map interpretNode) :=
      istate_nodes codec st
    rw [hN] at hA
    obtain ⟨-, -, -, -, -, hS6, -⟩ := hA (interpretNode n) (CtxGaps.honest_interpret hn)
    rw [← hb] at hS6
    set rtr := rTr crypto codec tr (some qy) with hrtr
    have hev : EnumeratedNetwork.transitionEvent crypto rtr.base =
        EnumeratedNetwork.transitionEvent crypto tr.base :=
      EdgeStepAll.restrict_event ChainImplementation.context crypto codec
        (childSpec (M := M) (P := P) (Nonce := Nonce)).vx.ctx0 (some qy) tr.base
    have hbase : rtr.base = .local_ d (ChainImplementation.context codec
        (EnumeratedNetwork.transitionEvent crypto rtr.base) qy c) l := by
      rw [hev]; exact Bridge.rTr_base_local crypto codec qy hb
    set msgv := AbstractChain.msgViewOf (interpretPrivateCall pcall0 codec)
      (EnumeratedNetwork.transitionEvent crypto tr.base) with hmsgvdef
    have hmsgv : ChainImplementation.messageView codec
        (EnumeratedNetwork.transitionEvent crypto rtr.base) = msgv := by
      rw [hev]; exact EdgeStepAll.messageView_msgViewOf pcall0 codec _
    have hS6' : ∀ u b qc e, c.interrupt () = .propose u b qc e →
        u ≤ c.curView () ∨ msgv = some u ∨
        ∃ v, u = v + 1 ∧ msgv = some v ∧ (fun _ => True) v := by
      intro u b' qc e hi
      rcases ProofStep.proposeCovered_form _ _ _ d _ c.toReads _ msgv rfl hS6
        u b' qc e hi with h | h | ⟨v, h1, h2, -⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨v, h1, h2, trivial⟩)
    have hpnew := EdgeStepAll.joinNode_hpnewFull pcall0 crypto codec st rtr d n hn qy c
      d _ l hbase (fun u => ProofStep.context_kctx codec _ qy c u) msgv
      (fun _ => True) hmsgv hS6'
    have hnodes := Bridge.nextState_nodes_local pcall0 crypto codec st (some qy) hb
    simp only [interpretCertified, hnodes] at hpost hpre
    obtain ⟨val, hval, hbv⟩ := Option.bind_eq_some_iff.mp hpost
    have hpre' : AbstractHotStuffView.computePrepareSend (viewNodes st.nodes w) ≠
        some val := by
      intro h; rw [h] at hpre; simp [hbv] at hpre
    have hsame : ∀ i (hi : i < st.nodes.length)
        (hi' : i < (joinNodes pcall0 crypto codec st rtr).length), i ≠ d →
        (joinNodes pcall0 crypto codec st rtr)[i] = st.nodes[i] := by
      intro i hi hi' hid
      rw [joinNodes_getElem pcall0 crypto codec st rtr i hi]
      cases hni : st.nodes[i] with
      | none => rfl
      | some m =>
        simp only [Option.map_some]
        have hm : HonestNode st.nodes i m := by
          show st.nodes[i]? = some (some m)
          rw [List.getElem?_eq_getElem hi, hni]
        have := EdgeStepAll.joinNode_stationary pcall0 crypto codec st rtr hlive i m hm
          (fun dest jctx l' hb' => by
            rw [hbase] at hb'
            simp only [EnumeratedNetwork.Transition.local_.injEq] at hb'
            rw [← hb'.1]; exact hid)
        exact congrArg some this
    obtain ⟨n', hn', hv', hnot⟩ := newVoter st.nodes _ w val d
      (joinNodes_honest pcall0 crypto codec st rtr)
      (joinNodes_length pcall0 crypto codec st rtr) hsame hval hpre'
    have hjd : (joinNodes pcall0 crypto codec st rtr)[d]? =
        some (some (joinNode pcall0 crypto codec st rtr d n)) := by
      rw [List.getElem?_eq_getElem (by rw [joinNodes_length]; exact hlt),
        joinNodes_getElem pcall0 crypto codec st rtr d hlt, heq]
      rfl
    rw [hjd] at hn'
    simp only [Option.some.injEq] at hn'
    subst hn'
    obtain ⟨⟨val', pay⟩, hpv, hval'⟩ := Option.map_eq_some_iff.mp hv'
    simp only at hval'
    subst hval'
    rcases hpnew w val' pay hpv with hold | ⟨hun, hvv, -⟩
    · exact absurd (by rw [hold]; rfl) (hnot n hsd)
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hun
      obtain ⟨p, -, hp1, rq', hrq', hck⟩ := unseal_request c.toReads qy w pay v hv
      rw [hv] at hvv
      simp only [Option.get!_some] at hvv
      rw [hvv, hp1] at hbv
      simp [AbstractChain.blockOf, HotStuffBlock.blockOfValue,
        HotStuffBlock.decodeBlock_encodeBlock] at hbv
      subst hbv
      rw [hrq'] at hrq
      cases hrq
      exact hck

end KeptCert

end ChainRestriction
