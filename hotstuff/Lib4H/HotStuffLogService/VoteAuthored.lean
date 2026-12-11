import Lib4H.HotStuffLogService.SrcPickOf2
import Lib4H.HotStuffLogService.InvarCover

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace VoteAuthored

open TimelyBase SrcPickOf2

variable {M CS P1 P2 Nonce : Type}

theorem vote_rise {P1 : Type} (pcall : AbstractChain.PrivateCall P1)
    (crypto : Cryptosystem Nonce) (S : AbstractChain.State P1)
    (T : AbstractChain.Transition P1 Nonce) (id : NodeID) (n : AbstractChain.Node) (u : View)
    (h0 : (n.views u).voted = false)
    (h1 : ((AbstractChain.nextNode pcall crypto S T id n).views u).voted = true) :
    ∃ ctx l pay, T.base = .local_ id ctx l ∧
      AbstractChain.votePay pcall S.extra.priv ctx.toReads id
        (EnumeratedNetwork.transitionEvent crypto T.base) u = some pay := by
  unfold AbstractChain.nextNode at h1
  cases hb : T.base with
  | global g => simp [hb, h0] at h1
  | local_ d ctx l =>
    simp only [hb] at h1
    by_cases hid : id = d ∧ id < S.nodes.length
    · rw [if_pos hid] at h1
      obtain ⟨rfl, -⟩ := hid
      simp only [AbstractChain.nextNodeLocal, AbstractChain.nextViewNode, hb] at h1
      simp only [h0, Bool.false_or, decide_eq_true_eq] at h1
      obtain ⟨pay, hp⟩ := Option.isSome_iff_exists.mp h1.2.2.1
      exact ⟨ctx, l, pay, rfl, hp⟩
    · rw [if_neg hid] at h1
      simp [h0] at h1

theorem votePay_pproof {P1 : Type} (pcall : AbstractChain.PrivateCall P1) (priv : P1)
    (r : ChainAPI.Reads) (id : NodeID) (evt : Event) (w : View) (pay : ViewProof)
    (h : AbstractChain.votePay pcall priv r id evt w = some pay) :
    ∃ u msg sigs, pcall.pproof w u priv id msg sigs = some pay := by
  cases evt with
  | message msg sigs =>
    simp only [AbstractChain.votePay] at h
    by_cases hm : pcall.msgView msg = some w
    · rw [if_pos hm] at h
      cases hp : pcall.pproof w (AbstractChain.unsealAt pcall priv r w) priv id msg sigs with
      | none => simp [hp] at h
      | some p =>
        simp only [hp] at h
        by_cases hu : (AbstractChain.unsealAt pcall priv r w p ()).isSome = true
        · rw [if_pos hu] at h; cases h; exact ⟨_, msg, sigs, hp⟩
        · rw [if_neg hu] at h; cases h
    · rw [if_neg hm] at h; cases h
  | _ => simp [AbstractChain.votePay] at h

theorem newVoteSentHL_holds (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (hq : LiveRef.StepQueryValid pcall0 crypto codec st tr qy) :
    NewVoteSentHL wf pcall0 crypto codec st tr qy := by
  intro u id n hled hn h0 h1
  obtain ⟨ctx, l, pay, hb, hvp⟩ := vote_rise _ crypto _ _ id n u h0 h1
  obtain ⟨n0, hn0, rfl⟩ := VotedStored.honest_chain_back hn
  have hbC : (InvarCover.chainTr wf crypto codec st tr qy).base = .local_ id ctx l := hb
  obtain ⟨q, trctx, l0, rfl, htb, hcc, -, -, hchq, -⟩ :=
    InvarCover.chain_step_ctx wf pcall0 crypto codec st tr _ hq.1 hn0 hbC
  have hA := (hchq.1 n0.first.first hn).2.2.2.2.2.2.2.2.2.2
  obtain ⟨u', msg, sigs, hpp⟩ := votePay_pproof _ _ _ _ _ _ _ hvp
  obtain ⟨x, hx⟩ := (TimelyParams.honestLed_iff st u).1 hled
  obtain ⟨v, hv⟩ := hA u u' msg sigs pay ⟨x, hx⟩ hpp
  have hk := MeasureV2.sendsKept_next wf pcall0 crypto codec st tr (some q) u _ hv
  intro hnone
  exact absurd (hk.symm.trans hnone) (by simp)

theorem votedSentHL_next' (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (hq : LiveRef.StepQueryValid pcall0 crypto codec st tr qy)
    (h : VotedSentHL st) :
    VotedSentHL (nextState wf pcall0 crypto codec st tr qy) :=
  votedSentHL_next wf pcall0 crypto codec st tr qy h
    (newVoteSentHL_holds wf pcall0 crypto codec st tr qy hq)

end VoteAuthored

end HotStuffLogServiceRestriction
