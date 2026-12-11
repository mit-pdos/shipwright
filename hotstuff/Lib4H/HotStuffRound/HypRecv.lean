import Lib4H.HotStuffRound.Task

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (ViewValue ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffRoundRestriction

variable {M1 M2 M3 M4 P1 P2 P3 P4 Nonce : Type}

theorem recvVproof_init (st : State P1 P2 P3 P4)
    (hin3 : AbstractRelayedVote.InitNodes
      (AbstractProtocol3.nodes2 (AbstractProtocol2Sum.nodes2 st.nodes)))
    (hin4 : AbstractRelayedVote.InitNodes
      (AbstractProtocol3.nodes3 (AbstractProtocol2Sum.nodes2 st.nodes))) :
    RecvVproof st := by
  intro i ⟨hi, hs⟩
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
  have a3 := hin3 i n.second.p (by
    rw [honestNode_iff_getElem!, getElem!_nodes2, getElem!_sumNodes2, hn]
    rfl)
  have a4 := hin4 i n.second.c (by
    rw [honestNode_iff_getElem!, getElem!_nodes3, getElem!_sumNodes2, hn]
    rfl)
  simp only [Option.isNone_iff_eq_none] at a3 a4
  simp only [hn, Option.get!_some, a3.1, a4.1]
  exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩

theorem recvVproof_init_of (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (st : State P1 P2 P3 P4) :
    let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
      (Message := M1) (Nonce := Nonce)
    let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
      (Nonce := Nonce)
    let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
      (Nonce := Nonce)
    let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
      (Nonce := Nonce)
    let vx := AbstractProtocol2Sum.spec spec1
      (AbstractProtocol3.spec spec2 spec3 spec4)
    (vx.Init pcall0 cparams) st → RecvVproof st := by
  intro spec1 spec2 spec3 spec4 vx ⟨_, ⟨_, _, ⟨_, hin3, _⟩, ⟨_, hin4, _⟩⟩⟩
  exact recvVproof_init st hin3 hin4

def VoteContextStepsOk (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) : Prop :=
  ∀ d c l q, tr.base = .local_ d c l →
    d < st.nodes.length ∧ st.nodes[d]!.isSome → qy = some q →
    AbstractRelayedVote.ContextStepOk (pNodeAt st tr)
        (transition2 crypto codec tr ctx0 (some q)) ∧
      AbstractRelayedVote.ContextStepOk (pcNodeAt st tr)
        (transition3 crypto codec tr ctx0 (some q)) ∧
      AbstractRelayedVote.ContextStepOk (cNodeAt st tr)
        (transition4 crypto codec tr ctx0 (some q))

theorem recvKeptNext
    (pcall : PrivateCall P1 P2 P3 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (ctx0 : Context)
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query)
    (hsn : Sane st) (hl : LatchStep st tr)
    (hnrs : ∀ d c l, tr.base = .local_ d c l → d < st.nodes.length ∧
      st.nodes[d]!.isSome → ¬ RetiringStep st tr)
    (hpp : st.extra.second.pp.ctxok = true)
    (hp : st.extra.second.p.ctxok = true) (hc : st.extra.second.c.ctxok = true)
    (hq : ∀ d c l, tr.base = .local_ d c l →
      d < st.nodes.length ∧ st.nodes[d]!.isSome → ∃ q, qy = some q)
    (hcs : VoteContextStepsOk crypto codec ctx0 st tr qy) :
    RecvKeptNext pcall crypto codec ctx0 st tr qy := by
  intro i hi _
  cases hb : tr.base with
  | global g =>
    rw [(next_global pcall crypto codec ctx0 st tr qy g hb).1]
    exact ⟨id, id, id, id⟩
  | local_ d c l =>
    rw [(next_nodes_extra pcall crypto codec ctx0 st tr qy).1]
    by_cases hd : d < st.nodes.length ∧ st.nodes[d]!.isSome
    · obtain ⟨q, rfl⟩ := hq d c l hb hd
      have hnr : ¬ RetiringStep st tr := hnrs d c l hb hd
      obtain ⟨hcs2, hcs3, hcs4⟩ := hcs d c l q hb hd rfl
      rw [pNodeAt_local st tr d c l hb hd] at hcs2
      rw [pcNodeAt_local st tr d c l hb hd] at hcs3
      rw [cNodeAt_local st tr d c l hb hd] at hcs4
      obtain ⟨hk2, hk3, hk4⟩ :=
        not_broken_children crypto codec st tr ctx0 q d c l hsn hl hb hd
      obtain ⟨hl1, -⟩ := latchStep_children crypto codec st tr ctx0 q d c l hl hb hd
      rw [nextNodes_local pcall crypto codec ctx0 st tr (some q) d c l hb hd]
      by_cases hid : i = d
      · subst hid
        rw [getElem!_set_same _ _ _ hi]
        simp only [Option.get!_some]
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
        · rw [preprepare_nextNodeLocal_recv crypto (codecPP codec) _ _ _ _ _ _ _ h
            (fun hr => hnr ((transition1_retiring crypto codec tr ctx0 q i c l st
              hb).1 hr)) hl1]
          exact h
        · rcases vote_nextNodeLocal_recv_cases _ _ _ _ _ _ _ _ _ hk2
            (fun hr => hnr ((transition2_retiring crypto codec tr ctx0 q i c l st
              hb).1 hr)) hpp hcs2 with h' | ⟨h0, -⟩
          · rw [h']; exact h
          · rw [h0] at h; exact absurd h (by simp)
        · rcases vote_nextNodeLocal_recv_cases _ _ _ _ _ _ _ _ _ hk3
            (fun hr => hnr ((transition3_retiring crypto codec tr ctx0 q i c l st
              hb).1 hr)) hp hcs3 with h' | ⟨h0, -⟩
          · rw [h']; exact h
          · rw [h0] at h; exact absurd h (by simp)
        · rcases vote_nextNodeLocal_recv_cases _ _ _ _ _ _ _ _ _ hk4
            (fun hr => hnr ((transition4_retiring crypto codec tr ctx0 q i c l st
              hb).1 hr)) hc hcs4 with h' | ⟨h0, -⟩
          · rw [h']; exact h
          · rw [h0] at h; exact absurd h (by simp)
      · rw [getElem!_set_other _ _ _ _ (Ne.symm hid)]
        exact ⟨id, id, id, id⟩
    · rw [nextNodes_noop pcall crypto codec ctx0 st tr qy (by rw [hb]; exact hd)]
      exact ⟨id, id, id, id⟩

theorem voteContextStepsOk_of (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce)
    (cparams : List (Option HotStuffRoundImplementation.Parameters4))
    (codec : Codec.Bytes (Message M1 M2 M3 M4)) (st : State P1 P2 P3 P4)
    (tr : Transition P1 P2 P3 P4 Nonce) (qy : Option Query)
    (hinv : Invar crypto codec st) (hok : InterpretContextOk st)
    (hl : LatchStep st tr)
    (h3 :
      let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
        (Message := M1) (Nonce := Nonce)
      let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
      ProofBuilder.QueryValidity crypto codec (AbstractProtocol2Sum.QueryOk
          (spec1.Qyp crypto (codecPP codec) pcall0.first)
          (AbstractProtocol3.QueryOk
            (spec2.Qyp crypto (codecP codec) pcall0.second.pp)
            (spec3.Qyp crypto (codecPC codec) pcall0.second.p)
            (spec4.Qyp crypto (codecC codec) pcall0.second.c))) st
          tr.base qy)
    (h4 :
      let ast := ProofBuilder.semiInterpretStateExtra codec interpretExtraState
        interpretNode st
      match tr.base with
      | .local_ d ctx _ => d < st.nodes.length ∧ st.nodes[d]!.isSome →
        AbstractHotStuffRound.ValidContextExtra ast.extra ctx.unseal_ ∧
        AbstractHotStuffRound.ValidContextNodes ast.nodes ctx.unseal_
      | .global _ => True) :
      let spec1 := _root_.AbstractPreprepare.spec (Private := P1)
        (Message := M1) (Nonce := Nonce)
      let spec2 := AbstractRelayedVote.spec (Private := P2) (Message := M2)
        (Nonce := Nonce)
      let spec3 := AbstractRelayedVote.spec (Private := P3) (Message := M3)
        (Nonce := Nonce)
      let spec4 := AbstractRelayedVote.spec (Private := P4) (Message := M4)
        (Nonce := Nonce)
    let ctx0 : Context := ⟨spec1.ctx0, ⟨spec2.ctx0, spec3.ctx0, spec4.ctx0⟩⟩
    VoteContextStepsOk crypto codec ctx0 st tr qy := by
  intro spec1 spec2 spec3 spec4 ctx0 d c l q hb hd hqq
  subst hqq
  have hv := vote_contextStepOk_local pcall0 crypto cparams codec st tr q d c l
    (by simpa using hok.2.1) hl h3 hb
  obtain ⟨-, hvp, hvc⟩ := concrete_validContext pcall0 crypto cparams codec st
    tr q (EnumeratedNetwork.transitionEvent crypto tr.base) (by rw [hb]; trivial)
    (by simp only [hb] at h4 ⊢; exact h4 hd) hinv
  simp only [hb] at hvp hvc
  exact ⟨hv.1, hv.2.1 hvp, hv.2.2 (by simpa using hok.2.2.1) hvc⟩

theorem recvKeptNext_holds (pcall0 : PrePrivateCall M1 M2 M3 M4 P1 P2 P3 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M1 M2 M3 M4))
    (st : State P1 P2 P3 P4) (tr : Transition P1 P2 P3 P4 Nonce)
    (qy : Option Query) : RecvKeptStep pcall0 crypto codec st tr qy := by
  intro hinv hok hl hq hnrs h3 hv
  refine recvKeptNext _ crypto codec _ st tr qy hok.1 hl hnrs hok.2.1
    hok.2.2.1 hok.2.2.2.1 hq
    (voteContextStepsOk_of pcall0 crypto [] codec st tr qy hinv hok hl h3 ?_)
  rcases hb : tr.base with g | ⟨d, c, l⟩
  · trivial
  · exact hv d c l hb

end HotStuffRoundRestriction
