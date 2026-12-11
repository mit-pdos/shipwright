import Lib4H.HotStuffLogService.AheadCount

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace ProposalFresh

open AheadCount

def Unproposable (node : AbstractRClients.Node) (view : View)
    (expected : RClientsAPI.ExpectedQ) (k0 : Key) : Prop :=
  k0 ∉ node.arrivals ∨
  node.held.contains k0 = false ∨
  (∃ w, node.inflight.get? k0 = some w ∧ w ≥ view) ∨
  node.decided.contains k0 = true ∨
  k0.2 ≠ expected k0.1

theorem unproposable_of (node : AbstractRClients.Node) (view : View)
    (expected : RClientsAPI.ExpectedQ) (k0 : Key)
    (h : ¬ Proposable node view expected k0) : Unproposable node view expected k0 := by
  by_contra hc
  simp only [Unproposable, not_or, not_exists, not_and] at hc
  obtain ⟨_, h1, h2, h3, h4⟩ := hc
  apply h
  unfold Proposable
  cases hm : node.inflight.get? k0 with
  | none =>
    simp only [Bool.not_eq_false] at h1
    simp_all
  | some w =>
    have hw : ¬ w ≥ view := h2 w hm
    simp only [Bool.not_eq_false] at h1
    simp_all

theorem pick_cases (node : AbstractRClients.Node) (view : View)
    (expected : RClientsAPI.ExpectedQ) (k0 : Key) {a : ProtocolDefinitions.Value}
    {b : ViewProof} {k : Key}
    (h : AbstractRClients.firstProposable node view expected 0 = some (a, b, k)) :
    k = k0 ∨ k ∈ aheadOf node k0 ∨ Unproposable node view expected k0 := by
  by_cases ha : k0 ∈ node.arrivals
  · by_cases hp : Proposable node view expected k0
    · rcases firstProposable_mem node view expected k0 ha hp h with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (unproposable_of node view expected k0 hp))
  · exact Or.inr (Or.inr (Or.inl ha))

variable {M CS P1 P2 Nonce : Type}

theorem readings_proposal_pick (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2) (d : NodeID) (evt : Event) (q : Query)
    (chk : ReplicatedLogServiceAPI.CheckQ) (n : Node)
    (hcl : AbstractRClients.QueryValidHelper (clSt st) d q.second n.second)
    {v : View} {b : HotStuffBlock.Block} {qc : Option ValueCertificate}
    {e : ViewProof} {k : Key}
    (h : (HotStuffLogServiceImplementation.readings wf codec evt q
      chk).proposal = some (v, b, qc, e, k)) :
    v = (HotStuffLogServiceImplementation.readings wf codec evt q chk).pview ∧
    ∃ val proof, AbstractRClients.firstProposable n.second
        (HotStuffLogServiceImplementation.readings wf codec evt q chk).pview
        (HotStuffLogServiceImplementation.readings wf codec evt q
          chk).expected 0 = some (val, proof, k) ∧
      HotStuffLogServiceImplementation.blockOn
        (HotStuffLogServiceImplementation.readings wf codec evt q chk).highQC
        (RClientsImplementation.packRequest proof val) = some b := by
  let r := HotStuffLogServiceImplementation.readings wf codec evt q chk
  obtain ⟨_, hv, _, val, proof, hheld, hb⟩ :=
    proposal_some r.pentry _ (q.second.heldRequest r.pview r.expected)
      r.highQC r.pview v b qc e k h
  rw [hcl.1] at hheld
  exact ⟨hv, val, proof, hheld, hb⟩

def NewSendIsProposal (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) : Prop :=
  ∀ u val pf, st.extra.first.first.send u = none →
    (nextState wf pcall0 crypto codec st tr qy).extra.first.first.send u = some (val, some pf) →
    ∃ d n q trctx l0 b qc e k, HonestNode st.nodes d n ∧ qy = some q ∧
      tr.base = .local_ d trctx l0 ∧
      AbstractRClients.QueryValidHelper (clSt st) d q.second n.second ∧
      (HotStuffLogServiceImplementation.readings wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q
        trctx.checkRequest).proposal = some (u, b, qc, e, k) ∧
      AbstractChain.blockOf val = some b

theorem newSendIsProposal_of (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy) :
    NewSendIsProposal wf pcall0 crypto codec st tr qy := by
  intro u val pf h0 h1
  have h0' : (chainSt st).extra.send u = none := h0
  rcases JoinStep.chain_extra_cases wf pcall0 crypto codec st tr qy with e | e
  · rw [e, h0] at h1; cases h1
  · rw [e] at h1
    unfold AbstractChain.nextBase at h1
    split at h1
    · rw [h0'] at h1; cases h1
    · rename_i dest c l hb
      unfold ifHonest at h1
      split at h1
      · have h2 : AbstractChain.nextSend (chainPC pcall0 codec) crypto (chainSt st)
            (JoinStep.chainTr wf crypto codec st tr qy) u = some (val, some pf) := h1
        unfold AbstractChain.nextSend at h2
        rw [h0'] at h2
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h2
        rw [hb] at h2
        simp only at h2
        by_cases hhp : AbstractChain.HonestProposal (chainPC pcall0 codec) crypto (chainSt st)
            (JoinStep.chainTr wf crypto codec st tr qy) u
        · rw [if_pos hhp] at h2
          have hhp' := hhp
          unfold AbstractChain.HonestProposal at hhp'
          rw [hb] at hhp'
          obtain ⟨_, ⟨m, hm⟩, _, hint⟩ := hhp'
          obtain ⟨n1, hn1, _⟩ := honest_of_nodes1 hm
          obtain ⟨n, hn, _⟩ := honest_of_nodes1 hn1
          obtain ⟨q, trctx, l0, hq, htb, hc, _, _, hcl⟩ :=
            JoinStep.chainCtx_at wf pcall0 crypto codec st tr qy hqv hb hn
          have hI : c.interrupt () =
              HotStuffLogServiceImplementation.chainInterrupt
              (HotStuffLogServiceImplementation.readings wf codec
                (EnumeratedNetwork.transitionEvent crypto tr.base) q
                trctx.checkRequest) := by
            rw [hc]; rfl
          rw [hI] at h2 hint
          unfold HotStuffLogServiceImplementation.chainInterrupt at h2 hint
          cases hp : (HotStuffLogServiceImplementation.readings wf codec
              (EnumeratedNetwork.transitionEvent crypto tr.base) q
              trctx.checkRequest).proposal with
          | none =>
            rw [hp] at h2
            simp only at h2
            split at h2
            · cases h2
            · cases h2
          | some x =>
            obtain ⟨v, b, qc, en, k⟩ := x
            rw [hp] at h2 hint
            simp only at hint
            subst hint
            simp only [AbstractChain.proposeSend, Option.some.injEq, Prod.mk.injEq] at h2
            refine ⟨dest, n, q, trctx, l0, b, qc, en, k, hn, hq, htb, hcl,
              hp, ?_⟩
            rw [← h2.1]
            show HotStuffBlock.blockOfValue _ = _
            unfold HotStuffBlock.blockOfValue
            simp [HotStuffBlock.decodeBlock_encodeBlock]
        · rw [if_neg hhp] at h2
          split at h2
          · split at h2
            · obtain ⟨_, _, e2⟩ := Option.map_eq_some_iff.1 h2
              cases e2
            · cases h2
          · cases h2
      · rw [h0'] at h1; cases h1

def PickBlockKey (value : ViewProof → ProtocolDefinitions.Value)
    (node : AbstractRClients.Node) : Prop :=
  ∀ hq v exp val proof k b,
    AbstractRClients.firstProposable node v exp 0 = some (val, proof, k) →
    HotStuffLogServiceImplementation.blockOn hq
      (RClientsImplementation.packRequest proof val) = some b →
    Measure.blockKey value b = some k

theorem pickBlockKey_of (node : AbstractRClients.Node)
    (hhk : ∀ k, k ∈ node.held →
      ReplicatedLogServiceAPI.keyOfVal (node.held.get! k).1 = k) :
    PickBlockKey reqValue node := by
  intro hq v exp val proof k b hpick hb
  obtain ⟨hk, hget⟩ := firstProposable_held _ _ _ _ _ _ _ hpick
  have hkey := hhk k hk
  rw [Dafny.Map.get!, Dafny.Map.get_eq_get? _ _ hk] at hkey
  simp only [Option.get!_some] at hkey
  rw [hget] at hkey
  have hreq :
      b.request = some (RClientsImplementation.packRequest proof val) := by
    unfold HotStuffLogServiceImplementation.blockOn at hb
    split at hb
    · cases hb; rfl
    · obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 hb
      rw [← e]
  unfold Measure.blockKey HotStuffBlock.valueOf HotStuffLogServiceImplementation.keyOf
  rw [hreq]
  simp only [Option.map_some, reqValue, RClientsImplementation.valueOfRequest,
    unpackRequest_pack]
  exact congrArg some hkey

theorem newSend_cases (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hns : NewSendIsProposal wf pcall0 crypto codec st tr qy)
    (hheld : ∀ d n, HonestNode st.nodes d n → HeldOk wf n)
    (k0 : Key) {u : View} {val : ViewValue} {pf : ViewProof}
    (h0 : st.extra.first.first.send u = none)
    (h1 : (nextState wf pcall0 crypto codec st tr qy).extra.first.first.send u =
      some (val, some pf)) :
    ∃ d n q trctx l0 b k, HonestNode st.nodes d n ∧ qy = some q ∧
      tr.base = .local_ d trctx l0 ∧
      AbstractChain.blockOf val = some b ∧
      Measure.blockKey reqValue b = some k ∧
      u = (HotStuffLogServiceImplementation.readings wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q
        trctx.checkRequest).pview ∧
      (k = k0 ∨ k ∈ aheadOf n.second k0 ∨
        Unproposable n.second u
          (HotStuffLogServiceImplementation.readings wf codec
            (EnumeratedNetwork.transitionEvent crypto tr.base) q
            trctx.checkRequest).expected k0) := by
  obtain ⟨d, n, q, trctx, l0, b, qc, e, k, hn, hq, htb, hcl, hp, hb⟩ :=
    hns u val pf h0 h1
  obtain ⟨hv, v', proof, hpick, hblk⟩ :=
    readings_proposal_pick wf pcall0 codec st d _ q trctx.checkRequest n hcl
      hp
  have hpk : PickBlockKey reqValue n.second :=
    pickBlockKey_of _ fun k hk => (hheld d n hn k hk).1
  refine ⟨d, n, q, trctx, l0, b, k, hn, hq, htb, hb,
    hpk _ _ _ _ _ _ _ hpick hblk, hv, ?_⟩
  rw [hv]
  exact pick_cases _ _ _ k0 hpick

theorem newSend_cases_of (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy)
    (hheld : ∀ d n, HonestNode st.nodes d n → HeldOk wf n)
    (k0 : Key) {u : View} {val : ViewValue} {pf : ViewProof}
    (h0 : st.extra.first.first.send u = none)
    (h1 : (nextState wf pcall0 crypto codec st tr qy).extra.first.first.send u =
      some (val, some pf)) :
    ∃ d n q trctx l0 b k, HonestNode st.nodes d n ∧ qy = some q ∧
      tr.base = .local_ d trctx l0 ∧
      AbstractChain.blockOf val = some b ∧
      Measure.blockKey reqValue b = some k ∧
      u = (HotStuffLogServiceImplementation.readings wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q
        trctx.checkRequest).pview ∧
      (k = k0 ∨ k ∈ aheadOf n.second k0 ∨
        Unproposable n.second u
          (HotStuffLogServiceImplementation.readings wf codec
            (EnumeratedNetwork.transitionEvent crypto tr.base) q
            trctx.checkRequest).expected k0) :=
  newSend_cases wf pcall0 crypto codec st tr qy
    (newSendIsProposal_of wf pcall0 crypto codec st tr qy hqv) hheld k0 h0 h1

end ProposalFresh

end HotStuffLogServiceRestriction
