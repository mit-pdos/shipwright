import Lib4H.HotStuffLogService.TimelyFacts
import Lib4H.HotStuffLogService.VotedStored

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace TimelyParams

open LiveClosedLS LiveCtxCore LiveCtxStep TimelyBase MeasureV3 TimelyFacts

variable {M CS P1 P2 Nonce : Type}

theorem nN_eq (st : State P1 P2) : nN st = st.nodes.length := by
  simp [nN, chainSt, AbstractProtocol2Sum.state1, AbstractProtocol2Sum.nodes1]

theorem nN_next (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) : nN (nextState wf pcall0 crypto codec st tr qy) = nN st := by
  rw [nN_eq, nN_eq]
  exact ViewsHyps.nodesLen_next wf pcall0 crypto codec st tr qy

theorem nextBase_params {Pr : Type} (pcall : AbstractChain.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (S : AbstractChain.State Pr)
    (T : AbstractChain.Transition Pr Nonce) :
    (AbstractChain.nextBase pcall crypto S T).params = S.extra.params := by
  unfold AbstractChain.nextBase
  split
  · rfl
  · unfold ifHonest
    split <;> rfl

theorem params_next (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) :
    (chainSt (nextState wf pcall0 crypto codec st tr qy)).extra.params =
      (chainSt st).extra.params := by
  show (nextState wf pcall0 crypto codec st tr qy).extra.first.first.params =
    st.extra.first.first.params
  rcases JoinStep.chain_extra_cases wf pcall0 crypto codec st tr qy with e | e
  · rw [e]
  · rw [e, nextBase_params]
    rfl

theorem honestLed_iff (st : State P1 P2) (u : View) :
    HonestLed st u ↔ ∃ x, HonestNode (chainSt st).nodes
      (ProtocolDefinitions.leader (chainSt st).extra.params.leader0 (nN st) u) x :=
  ⟨fun ⟨_, h⟩ => ⟨_, PhaseViews.honest_chainSt h⟩,
   fun ⟨_, h⟩ => let ⟨n, hn, _⟩ := VotedStored.honest_chain_back h; ⟨n, hn⟩⟩

theorem honestLed_back (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) {u : View}
    (h : HonestLed (nextState wf pcall0 crypto codec st tr qy) u) : HonestLed st u := by
  rw [honestLed_iff, params_next, nN_next] at h
  obtain ⟨_, hx'⟩ := h
  obtain ⟨x, hx, -⟩ := VotedStored.honest_chain_bwd wf pcall0 crypto codec st tr qy hx'
  exact (honestLed_iff st u).2 ⟨x, hx⟩

theorem nextSend_none {Pr : Type} (pcall : AbstractChain.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (S : AbstractChain.State Pr)
    (T : AbstractChain.Transition Pr Nonce) (u : View) (v : ViewValue)
    (h : AbstractChain.nextSend pcall crypto S T u = some (v, none)) :
    S.extra.send u = some (v, none) ∨
      ¬ ∃ x, HonestNode S.nodes (AbstractChain.leader S.extra.params S.nodes.length u) x := by
  unfold AbstractChain.nextSend at h
  split at h
  · exact Or.inl h
  · split at h
    · rename_i heq
      split at h
      · exfalso
        unfold AbstractChain.proposeSend at h
        split at h <;> simp at h
      · split at h
        · rename_i hm
          right
          revert hm
          unfold AbstractChain.MaliciousProposal
          rw [heq]
          split
          · exact fun hm => hm.2.1
          · exact fun hm => hm.elim
        · exact absurd h (by simp)
    · exact absurd h (by simp)

theorem nextBase_send_none {Pr : Type} (pcall : AbstractChain.PrivateCall Pr)
    (crypto : Cryptosystem Nonce) (S : AbstractChain.State Pr)
    (T : AbstractChain.Transition Pr Nonce) (u : View) (v : ViewValue)
    (h : (AbstractChain.nextBase pcall crypto S T).send u = some (v, none)) :
    S.extra.send u = some (v, none) ∨
      ¬ ∃ x, HonestNode S.nodes (AbstractChain.leader S.extra.params S.nodes.length u) x := by
  unfold AbstractChain.nextBase at h
  split at h
  · exact Or.inl h
  · unfold ifHonest at h
    split at h
    · exact nextSend_none pcall crypto S T u v h
    · exact Or.inl h

theorem sendNoneByz_init {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) : SendNoneByzLS st := by
  intro u v hs
  have h0 : ((chainSt st).extra.send u).isNone = true := hi.1.2.2.1 u
  have hs' : ((chainSt st).extra.send u) = some (v, none) := hs
  rw [hs'] at h0
  exact absurd h0 (by simp)

theorem sendNoneByz_next (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (h : SendNoneByzLS st) :
    SendNoneByzLS (nextState wf pcall0 crypto codec st tr qy) := by
  intro u v hs hl
  have hlo := honestLed_back wf pcall0 crypto codec st tr qy hl
  have hs' : (nextState wf pcall0 crypto codec st tr qy).extra.first.first.send u =
    some (v, none) := hs
  rcases JoinStep.chain_extra_cases wf pcall0 crypto codec st tr qy with e | e
  · rw [e] at hs'
    exact h u v hs' hlo
  · rw [e] at hs'
    rcases nextBase_send_none _ crypto _ _ u v hs' with h1 | h1
    · exact h u v h1 hlo
    · exact h1 ((honestLed_iff st u).1 hlo)

theorem paramsHonest_of {st : State P1 P2}
    (hent : ∃ w, MeasureV2.EnteredJ st w) : ParamsHonest st := by
  obtain ⟨_, id, n, hn, -⟩ := hent
  refine ⟨id, n, ?_, hn⟩
  rw [nN_eq]
  exact HonestNode.lt hn

theorem timelyAt_final (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (hI : LiveRef.InvarLive wf pcall0 crypto codec st)
    (hq : LiveRef.StepQueryValid pcall0 crypto codec st tr qy)
    (hB : CommitEntriesHit st) (hf : CommitsFinite st) (hE : EntryBelowCur st)
    (hN : SendNoneByzLS st) (hent : ∃ w, MeasureV2.EnteredJ st w)
    {w : View} (hw : wJ st ≤ w) :
    AbstractChain.TimelyAt w (chainSt st) (JoinStep.chainTr wf crypto codec st tr qy) :=
  timelyAt_live wf pcall0 crypto codec st tr qy hI hq hB hf hN (paramsHonest_of hent) hE hw

theorem timelyAt_final' (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) (hI : LiveRef.InvarLive wf pcall0 crypto codec st)
    (hq : LiveRef.StepQueryValid pcall0 crypto codec st tr qy)
    (hB : CommitEntriesHit st) (hE : EntryBelowCur st)
    (hN : SendNoneByzLS st) (hent : ∃ w, MeasureV2.EnteredJ st w)
    {w : View} (hw : wJ st ≤ w) :
    AbstractChain.TimelyAt w (chainSt st) (JoinStep.chainTr wf crypto codec st tr qy) :=
  timelyAt_final wf pcall0 crypto codec st tr qy hI hq hB
    (ViewsHyps.commitsFinite_of hI.2.2.2.1) hE hN hent hw

end TimelyParams

end HotStuffLogServiceRestriction
