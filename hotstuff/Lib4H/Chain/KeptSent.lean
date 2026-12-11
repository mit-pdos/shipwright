import Lib4H.Chain.KeptInvar
import Lib4H.Chain.PhaseAgree
import Lib4H.Chain.ChecksVotedStep

open Runtime (NodeID Event)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace ChainRestriction

namespace KeptSent

open RefAssemble

open AbstractHotStuffView in
theorem nextBase_send_kept {M P Nonce : Type} (pc : PrivateCall P) (crypto : Cryptosystem Nonce)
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

theorem joinExtra_send_kept {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce) (w : View) (e : AbstractHotStuffView.ExtraState P)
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
  · exact nextBase_send_kept _ crypto _ _ _ s hs

section Absent

variable {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (View × M))
    (st : State P)
    (tr : ProofBuilder.OverNatTransition
      (AbstractHotStuffView.sig (Codec.Bytes M → AbstractHotStuffView.PrivateCall P)
        P M) Nonce)

theorem joinExtra_pcerts_absent (w : View) (e e' : AbstractHotStuffView.ExtraState P)
    (habs : ∀ d c l, tr.base = .local_ d c l →
      ¬ ∃ hd : d < st.nodes.length, (st.nodes[d]'hd).isSome = true)
    (he : st.extra w = some e)
    (he' : joinExtra pcall0 crypto codec st tr w = some e') :
    ∀ p ∈ e'.pcerts, p ∈ e.pcerts := by
  have hm : Dafny.IMap.Mem st.extra w := by simp [Dafny.IMap.Mem, he]
  simp only [joinExtra, ProofBuilder.treeOverNatVertexExtra, hm, dite_true,
    Option.some.injEq] at he'
  subst he'
  have hge : Dafny.IMap.get st.extra w hm = e := by simp [Dafny.IMap.get, he]
  intro p hp
  unfold ProofBuilder.treeOverNatVertexExtraKey at hp
  simp only [hge] at hp
  split at hp
  · exact hp
  · rcases nextBase_pcerts (pcallAt pcall0 codec w) crypto
        (JoinProgram.codecAt codec w) _ _ p hp with
      hp | ⟨dest, ctx, l, x, hb, hx, -⟩
    · exact hp
    · exfalso
      obtain ⟨hd, hs⟩ := nodesOverNat_present st.nodes w dest x hx
      simp only [JoinNetwork.transitionAt] at hb
      obtain ⟨c0, l0, hw⟩ := ProofStep.baseTransitionAt_dest codec _ w dest ctx
        l hb
      obtain ⟨c1, l1, htb⟩ := ProofStep.wrap_dest crypto codec _ st tr.base
        dest c0 l0 hw
      exact habs dest c1 l1 htb ⟨hd, hs⟩

theorem pcertsConsistent_absent (hagree : PhaseAgree.PhasesAgree pcall0 codec)
    (nodes' : List (Option Node))
    (habs : ∀ d c l, tr.base = .local_ d c l →
      ¬ ∃ hd : d < st.nodes.length, (st.nodes[d]'hd).isSome = true)
    (h : PcertsConsistent pcall0 codec st) :
    PcertsConsistent pcall0 codec
      ({ st with extra := joinExtra pcall0 crypto codec st tr,
                 nodes := nodes' } : State P) := by
  intro w e' he' q hqm
  have he'' : joinExtra pcall0 crypto codec st tr w = some e' := he'
  have hm : Dafny.IMap.Mem st.extra w := by
    simp only [joinExtra, ProofBuilder.treeOverNatVertexExtra] at he''
    split at he''
    · assumption
    · cases he''
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hm
  exact PhaseAgree.checkAny_stable' pcall0 crypto codec st _ tr rfl hagree _ _
    (h w e he q (joinExtra_pcerts_absent pcall0 crypto codec st tr w e e' habs he he'' q hqm))

end Absent

variable {M P Nonce : Type} (pcall0 : PrePrivateCall M P)
    (params : List (Option ChainAPI.Parameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (View × M))

theorem pcertsKeptAbsent_of (hagree : PhaseAgree.PhasesAgree pcall0 codec) :
    KeptInvar.PcertsKeptAbsent pcall0 params crypto codec := by
  intro st tr d c l hb hP
  obtain ⟨hI, hQ, -⟩ := hP
  have habs : ¬ (d < st.nodes.length ∧ st.nodes[d]!.isSome = true) := by
    intro h
    have := hQ.1
    rw [hb] at this
    simpa using this.mp h
  rw [Bridge.nextState_local pcall0 crypto codec st none hb]
  refine pcertsConsistent_absent pcall0 crypto codec st _ hagree _ ?_ hI.2.2.2.2.pcerts
  intro d' c' l' hb' ⟨hd, hs⟩
  rw [Bridge.rTr_base_local_none crypto codec hb] at hb'
  cases hb'
  exact habs ⟨hd, by rw [getElem!_pos st.nodes d hd]; exact hs⟩

end KeptSent

end ChainRestriction
