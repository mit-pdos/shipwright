import Lib4H.HotStuffLogService.SendCovers
import Lib4H.HotStuffLogService.QcLedgerStep
import Lib4H.HotStuffLogService.SrcPickOf2
import Lib4H.HotStuffLogService.CertifiedSentInv

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace EntryFresh

open LiveClosedLS LiveCtxCore LiveCtxStep LiveCtxLinks VotedStored SendCovers

variable {M CS P1 P2 Nonce : Type}

def EntryFreshLS (st : State P1 P2) : Prop :=
  ∀ id (N : Node), HonestNode st.nodes id N → ∀ u, 1 ≤ u →
    N.first.second.curView = u →
    (∃ q, N.first.second.prepareQC = some q ∧ u - 1 ≤ q.1.view) ∨
    ∃ c, AbstractChain.FreshPayload (chainSt st).nodes (u - 1) c ∧
      ∀ cv, c = some cv → ∃ q, N.first.second.prepareQC = some q ∧ cv.view ≤ q.1.view

section step

variable (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
  (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
  (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
  (qy : Option Query)

theorem isSome_map_eq {T T' : Type} (ns : List (Option T)) (ns' : List (Option T'))
    (hl : ns'.length = ns.length)
    (hfw : ∀ (i : Nat) (x : T), ns[i]! = some x → ∃ x' : T', ns'[i]! = some x')
    (hbw : ∀ (i : Nat) (x' : T'), ns'[i]! = some x' → ∃ x : T, ns[i]! = some x) :
    ns'.map Option.isSome = ns.map Option.isSome := by
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  simp only [List.getElem_map]
  have hi : i < ns.length := by simpa using h2
  have hi' : i < ns'.length := by simpa using h1
  have e1 : ns[i]! = ns[i] := getElem!_pos ns i hi
  have e2 : ns'[i]! = ns'[i] := getElem!_pos ns' i hi'
  cases ha : ns[i] with
  | none =>
    cases hb : ns'[i] with
    | none => rfl
    | some x' =>
      obtain ⟨x, hx⟩ := hbw i x' (by rw [e2, hb])
      rw [e1, ha] at hx; cases hx
  | some x =>
    obtain ⟨x', hx'⟩ := hfw i x (by rw [e1, ha])
    rw [e2] at hx'
    rw [hx']; rfl

theorem chainLen_next :
    (chainSt (nextState wf pcall0 crypto codec st tr qy)).nodes.length =
      (chainSt st).nodes.length := by
  have h : (nextState wf pcall0 crypto codec st tr qy).nodes.length = st.nodes.length :=
    ViewsHyps.nodesLen_next wf pcall0 crypto codec st tr qy
  simp [chainSt, AbstractProtocol2Sum.state1, h]

theorem honestCount_next :
    Partition.count (AbstractChain.seqHonest (chainSt (nextState wf pcall0 crypto codec st tr qy)).nodes) =
      Partition.count (AbstractChain.seqHonest (chainSt st).nodes) := by
  show Partition.count (EnumeratedNetwork.honestNodes _) =
    Partition.count (EnumeratedNetwork.honestNodes _)
  unfold EnumeratedNetwork.honestNodes
  rw [isSome_map_eq _ _ (chainLen_next wf pcall0 crypto codec st tr qy)
    (fun i x h => ⟨_, honestNode_iff_getElem!.1
      (honest_chain_fwd wf pcall0 crypto codec st tr qy (honestNode_iff_getElem!.2 h))⟩)
    (fun i x' h => by
      obtain ⟨x, hx, -⟩ := honest_chain_bwd wf pcall0 crypto codec st tr qy
        (honestNode_iff_getElem!.2 h)
      exact ⟨x, honestNode_iff_getElem!.1 hx⟩)]

theorem freshPayload_next (w : View) (pc : Option ValueCertificate)
    (h : AbstractChain.FreshPayload (chainSt st).nodes w pc) :
    AbstractChain.FreshPayload (chainSt (nextState wf pcall0 crypto codec st tr qy)).nodes w pc := by
  unfold AbstractChain.FreshPayload at h ⊢
  refine majority_gen_mono _ _ (chainLen_next wf pcall0 crypto codec st tr qy)
    (honestCount_next wf pcall0 crypto codec st tr qy) _ _ ?_ h
  intro i hf
  simp only [Bool.and_eq_true] at hf ⊢
  obtain ⟨⟨hs, hleft⟩, hpay⟩ := hf
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
  have hi : (i : Nat) < (chainSt st).nodes.length := i.2
  have hx! : (chainSt st).nodes[(i : Nat)]! = some x := by
    rw [getElem!_pos (chainSt st).nodes (i : Nat) hi]; exact hx
  have hfw := honestNode_iff_getElem!.1
    (honest_chain_fwd wf pcall0 crypto codec st tr qy (honestNode_iff_getElem!.2 hx!))
  have hi' : (i : Nat) < (chainSt (nextState wf pcall0 crypto codec st tr qy)).nodes.length := by
    rw [chainLen_next]; exact hi
  rw [getElem!_pos (chainSt (nextState wf pcall0 crypto codec st tr qy)).nodes (i : Nat) hi'] at hfw
  simp only [hx, Option.get!_some] at hleft hpay
  simp only [Fin.getElem_fin, hfw, Option.get!_some, Option.isSome_some, true_and]
  obtain ⟨hl2, hp2⟩ := node_left_payload _ crypto _ _ (i : Nat) x w hleft
  refine ⟨hl2, ?_⟩
  simp only [hp2]; exact hpay

theorem someEntered_next (w : View)
    (h : AbstractChain.SomeEntered (chainSt st).nodes w) :
    AbstractChain.SomeEntered (chainSt (nextState wf pcall0 crypto codec st tr qy)).nodes w := by
  obtain ⟨id, x, hx, he⟩ := h
  exact ⟨id, _, honest_chain_fwd wf pcall0 crypto codec st tr qy hx,
    chain_entry_keep _ crypto _ _ id x w he⟩

def NewSendFresh : Prop :=
  ∀ u v pf p,
    (∀ u', u < u' → ¬ AbstractChain.SomeEntered
      (chainSt (nextState wf pcall0 crypto codec st tr qy)).nodes u') →
    (chainSt st).extra.send u = none →
    (chainSt (nextState wf pcall0 crypto codec st tr qy)).extra.send u = some (v, some pf) →
    HotStuffBlock.decodeProposal pf = some p → 1 ≤ u →
    (∃ h, p.highQC = some h ∧ u - 1 ≤ h.view) ∨
    AbstractChain.FreshPayload (chainSt (nextState wf pcall0 crypto codec st tr qy)).nodes
      (u - 1) p.highQC

theorem sendFreshTop_next (h : SendFreshTop st)
    (hnew : NewSendFresh wf pcall0 crypto codec st tr qy) :
    SendFreshTop (nextState wf pcall0 crypto codec st tr qy) := by
  intro u v pf p htop hs hd hu
  cases h0 : (chainSt st).extra.send u with
  | none => exact hnew u v pf p htop h0 hs hd hu
  | some x =>
    have hk := MeasureV2.sendsKept_next wf pcall0 crypto codec st tr qy u x h0
    have hk' : (chainSt (nextState wf pcall0 crypto codec st tr qy)).extra.send u = some x := hk
    rw [hk'] at hs
    cases hs
    have htop0 : ∀ u', u < u' → ¬ AbstractChain.SomeEntered (chainSt st).nodes u' :=
      fun u' hlt he => htop u' hlt (someEntered_next wf pcall0 crypto codec st tr qy u' he)
    rcases h u v pf p htop0 h0 hd hu with hh | hf
    · exact Or.inl hh
    · exact Or.inr (freshPayload_next wf pcall0 crypto codec st tr qy _ _ hf)

end step

theorem sendFreshTop_init {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) : SendFreshTop st := by
  intro u v pf p _ hs
  have h0 : ((chainSt st).extra.send u).isNone = true := hi.1.2.2.1 u
  rw [hs] at h0
  exact absurd h0 (by simp)

section newsend

variable (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
  (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
  (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
  (qy : Option Query)

theorem newSend_readings
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy)
    {u : View} {val : ViewValue} {pf : ViewProof}
    (h0 : (chainSt st).extra.send u = none)
    (h1 : (chainSt (nextState wf pcall0 crypto codec st tr qy)).extra.send u =
      some (val, some pf)) :
    ∃ d n q trctx l0, HonestNode st.nodes d n ∧ qy = some q ∧
      tr.base = .local_ d trctx l0 ∧ TimelyBase.HonestLed st u ∧
      AbstractChain.QueryValid (chainPC pcall0 codec) (chainSt st) d
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.first.first ∧
      AbstractChainState.QueryValidHelper
        (EnumeratedNetwork.transitionEvent crypto tr.base) q.first.second n.first.second ∧
      u = (HotStuffLogServiceImplementation.readings wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest).pview ∧
      (HotStuffLogServiceImplementation.readings wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q
        trctx.checkRequest).proposal.isSome = true ∧
      ∀ p, HotStuffBlock.decodeProposal pf = some p →
        p.highQC = (HotStuffLogServiceImplementation.readings wf codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q
          trctx.checkRequest).highQC.map Prod.fst := by
  rcases JoinStep.chain_extra_cases wf pcall0 crypto codec st tr qy with e | e
  · rw [chainSt, AbstractProtocol2Sum.state1, AbstractProtocol2Sum.state1] at h1
    change (nextState wf pcall0 crypto codec st tr qy).extra.first.first.send u = _ at h1
    rw [e] at h1
    change (chainSt st).extra.send u = _ at h1
    rw [h0] at h1; cases h1
  · change (nextState wf pcall0 crypto codec st tr qy).extra.first.first.send u = _ at h1
    rw [e] at h1
    unfold AbstractChain.nextBase at h1
    split at h1
    · change (chainSt st).extra.send u = _ at h1
      rw [h0] at h1; cases h1
    · rename_i dest c l hb
      unfold ifHonest at h1
      split at h1
      · have h2 : AbstractChain.nextSend (chainPC pcall0 codec) crypto (chainSt st)
            (JoinStep.chainTr wf crypto codec st tr qy) u = some (val, some pf) := h1
        unfold AbstractChain.nextSend at h2
        rw [h0] at h2
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h2
        rw [hb] at h2
        simp only at h2
        by_cases hhp : AbstractChain.HonestProposal (chainPC pcall0 codec) crypto (chainSt st)
            (JoinStep.chainTr wf crypto codec st tr qy) u
        · rw [if_pos hhp] at h2
          have hhp' := hhp
          unfold AbstractChain.HonestProposal at hhp'
          rw [hb] at hhp'
          obtain ⟨hdest, ⟨m, hm⟩, _, hint⟩ := hhp'
          have hled : TimelyBase.HonestLed st u := by
            rw [TimelyParams.honestLed_iff]; refine ⟨m, ?_⟩; rw [hdest] at hm; exact hm
          obtain ⟨n1, hn1, _⟩ := honest_of_nodes1 hm
          obtain ⟨n, hn, _⟩ := honest_of_nodes1 hn1
          obtain ⟨q, trctx, l0, hq, htb, hc, hch, hcs, _⟩ :=
            JoinStep.chainCtx_at wf pcall0 crypto codec st tr qy hqv hb hn
          have hI : c.interrupt () = HotStuffLogServiceImplementation.chainInterrupt
              (HotStuffLogServiceImplementation.readings wf codec
                (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest) := by
            rw [hc]; rfl
          rw [hI] at h2 hint
          unfold HotStuffLogServiceImplementation.chainInterrupt at h2 hint
          cases hp : (HotStuffLogServiceImplementation.readings wf codec
              (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest).proposal with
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
            obtain ⟨_, hpv, hqc, -⟩ := proposal_some _ _ _ _ _ _ _ _ _ _ hp
            refine ⟨dest, n, q, trctx, l0, hn, hq, htb, hled, hch, hcs, hpv, by rw [hp]; rfl, ?_⟩
            intro p hd
            rw [← h2.2, HotStuffBlock.decodeProposal_encodeProposal] at hd
            cases hd
            exact hqc
        · rw [if_neg hhp] at h2
          split at h2
          · split at h2
            · obtain ⟨_, _, e2⟩ := Option.map_eq_some_iff.1 h2
              cases e2
            · cases h2
          · cases h2
      · change (chainSt st).extra.send u = _ at h1
        rw [h0] at h1; cases h1

end newsend

section reduce

variable (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
  (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
  (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
  (qy : Option Query)

abbrev rd (q : Query) (chk : ReplicatedLogServiceAPI.CheckQ) :
    HotStuffLogServiceImplementation.Readings :=
  HotStuffLogServiceImplementation.readings wf codec
    (EnumeratedNetwork.transitionEvent crypto tr.base) q chk

end reduce

end EntryFresh

end HotStuffLogServiceRestriction
