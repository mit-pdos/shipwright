import Lib4H.HotStuffLogService.PhaseGhostP
import Lib4H.HotStuffLogService.ProposedSends

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace LiveClosedLS

open LiveRef LiveGlue LiveViews LiveTaskLS
open Measure MeasureV2 MeasureV3 MeasureV4 AheadCount LiveCommitSend LiveCommitted LiveCommitHit
open PhaseRunsFetch PhaseRunsFetch2 JoinFacts StoreFacts PhaseViewsX

theorem firstProposable_isSome_of (node : AbstractRClients.Node) (view : View)
    (expected : RClientsAPI.ExpectedQ) (k0 : Key) (j : Nat) (hj : j < node.arrivals.length)
    (hjk : node.arrivals[j] = k0) (hp : Proposable node view expected k0) :
    ∀ n i, j - i = n → i ≤ j →
      (AbstractRClients.firstProposable node view expected i).isSome = true := by
  intro n
  induction n with
  | zero =>
    intro i hn hi
    have : i = j := by omega
    subst this
    rw [fp_pos node view expected i hj (by rw [hjk]; exact hp)]
    rfl
  | succ n ih =>
    intro i hn hi
    by_cases hpi : Proposable node view expected (node.arrivals[i]'(by omega))
    · rw [fp_pos node view expected i (by omega) hpi]
      rfl
    · rw [fp_neg node view expected i (by omega) hpi]
      exact ih (i+1) (by omega) (by omega)

theorem heldRequest_some_of (node : AbstractRClients.Node) (view : View)
    (expected : RClientsAPI.ExpectedQ) (k0 : Key)
    (h : ¬ ProposalFresh.Unproposable node view expected k0) :
    ∃ t, AbstractRClients.firstProposable node view expected 0 = some t := by
  have hmem : k0 ∈ node.arrivals := by
    by_contra hn; exact h (Or.inl hn)
  have hp : Proposable node view expected k0 := by
    by_contra hn; exact h (ProposalFresh.unproposable_of node view expected k0 hn)
  obtain ⟨j, hj, hjk⟩ := List.getElem_of_mem hmem
  have hs := firstProposable_isSome_of node view expected k0 j hj hjk hp (j - 0) 0 rfl
    (Nat.zero_le _)
  exact Option.isSome_iff_exists.mp hs

def EntryKnown (r : HotStuffLogServiceImplementation.Readings) : Prop :=
  r.pentry.isSome = true

def LeadsFresh (cl : RClientsAPI.Query) (r : HotStuffLogServiceImplementation.Readings) : Prop :=
  cl.leads r.pview = true ∧ cl.proposedIn () ≠ some r.pview

def HoldsPick (cl : RClientsAPI.Query) (r : HotStuffLogServiceImplementation.Readings) : Prop :=
  ∃ t, cl.heldRequest r.pview r.expected = some t

def PickGood (wf : Runtime.Message → Bool) (cl : RClientsAPI.Query)
    (r : HotStuffLogServiceImplementation.Readings) : Prop :=
  ∀ val proof key, cl.heldRequest r.pview r.expected = some (val, proof, key) →
    ∃ b, HotStuffLogServiceImplementation.blockOn r.highQC
      (RClientsImplementation.packRequest proof val) = some b ∧
      b.height ≥ HotStuffLogServiceImplementation.frontier wf cl r.run r.decision

theorem driverGuard_of (wf : Runtime.Message → Bool) (cl : RClientsAPI.Query)
    (r : HotStuffLogServiceImplementation.Readings) (u : View) (hpv : r.pview = u)
    (hE : EntryKnown r) (hL : LeadsFresh cl r) (hH : HoldsPick cl r) (hG : PickGood wf cl r) :
    DriverGuard wf cl r u := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hE
  obtain ⟨⟨val, proof, key⟩, hh⟩ := hH
  obtain ⟨b, hb, hf⟩ := hG val proof key hh
  refine ⟨hpv, e, val, proof, key, b, he, ?_, hh, hb, hf⟩
  simp [hL.1, hL.2]

variable {M CS P1 P2 Nonce : Type}

def SrcStepView (p : NodeID) (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) : Prop :=
  match (JoinStep.chainTr wf crypto codec st tr qy).base with
  | .local_ dest ctx _ =>
    dest = p →
    ∀ node, HonestNode (chainSt st).nodes dest node → ∀ u,
      dest = AbstractChain.leader (chainSt st).extra.params (chainSt st).nodes.length u →
      (chainSt st).extra.send u = none →
      (node.views u).entry = none →
      AbstractChain.EntryRisesBy (chainPC pcall0 codec) (chainSt st) node dest
          (EnumeratedNetwork.transitionEvent crypto
            (JoinStep.chainTr wf crypto codec st tr qy).base) ctx u →
      ∃ q trctx, qy = some q ∧ ctx = (HotStuffLogServiceImplementation.context wf codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx).first.first ∧
        (HotStuffLogServiceImplementation.readings wf codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest).pview = u
  | .global _ => True

def SrcStepViewMsg (p : NodeID) (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) : Prop :=
  match (JoinStep.chainTr wf crypto codec st tr qy).base with
  | .local_ dest ctx _ =>
    dest = p →
    ∀ node, HonestNode (chainSt st).nodes dest node → ∀ u,
      dest = AbstractChain.leader (chainSt st).extra.params (chainSt st).nodes.length u →
      (chainSt st).extra.send u = none →
      (node.views u).entry = none →
      (∀ e, ctx.interrupt () ≠ .wake u e) →
      AbstractChain.EntryRisesBy (chainPC pcall0 codec) (chainSt st) node dest
          (EnumeratedNetwork.transitionEvent crypto
            (JoinStep.chainTr wf crypto codec st tr qy).base) ctx u →
      ∃ q trctx, qy = some q ∧ ctx = (HotStuffLogServiceImplementation.context wf codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx).first.first ∧
        (HotStuffLogServiceImplementation.readings wf codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest).pview = u
  | .global _ => True

theorem srcStepView_of (p : NodeID) (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy)
    (hM : SrcStepViewMsg p wf pcall0 crypto codec st tr qy) :
    SrcStepView p wf pcall0 crypto codec st tr qy := by
  unfold SrcStepViewMsg at hM
  unfold SrcStepView
  cases hbase : (JoinStep.chainTr wf crypto codec st tr qy).base with
  | global _ => trivial
  | local_ d c l =>
    rw [hbase] at hM
    intro hdp node hn u hl hs hen0 hes
    by_cases hw : ∃ e, c.interrupt () = .wake u e
    · obtain ⟨e, hwe⟩ := hw
      obtain ⟨N1, hN1, rfl⟩ := honest_of_nodes1 hn
      obtain ⟨N, hN, rfl⟩ := honest_of_nodes1 hN1
      obtain ⟨q, trctx, l0, hqq, -, hc, -⟩ :=
        JoinStep.chainCtx_at wf pcall0 crypto codec st tr qy hqv hbase hN
      refine ⟨q, trctx, hqq, hc, ?_⟩
      subst hc
      have hi : HotStuffLogServiceImplementation.chainInterrupt
          (HotStuffLogServiceImplementation.readings wf codec
            (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest) = .wake u e := hwe
      unfold HotStuffLogServiceImplementation.chainInterrupt at hi
      split at hi
      · cases hi
      · split at hi
        · cases hi; rfl
        · cases hi
    · exact hM hdp node hn u hl hs hen0 (fun e he => hw ⟨e, he⟩) hes

theorem interruptEntry_none_of {ctx : ChainAPI.Context} {w : View}
    (h : AbstractChain.NoInterruptAt ctx w) :
    AbstractChain.interruptEntry (ctx.interrupt ()) w = none := by
  unfold AbstractChain.interruptEntry
  split
  · rename_i w' b qc e hi
    split
    · subst w'; exact absurd hi (h.2 b qc e)
    · rfl
  · rename_i w' e hi
    split
    · subst w'; exact absurd hi (h.1 e)
    · rfl
  · rfl

theorem srcStepViewMsg_holds (p : NodeID) (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy) :
    SrcStepViewMsg p wf pcall0 crypto codec st tr qy := by
  unfold SrcStepViewMsg
  cases hbase : (JoinStep.chainTr wf crypto codec st tr qy).base with
  | global _ => trivial
  | local_ d c l =>
    intro _ node hn u _ _ hen0 hnw hes
    obtain ⟨N1, hN1, rfl⟩ := honest_of_nodes1 hn
    obtain ⟨N, hN, rfl⟩ := honest_of_nodes1 hN1
    obtain ⟨C1, l1, hb1, -, hL1⟩ := InvarChain.transition1_ctx _ _ _ _ hbase (honest_nodes1 hN)
    obtain ⟨C0, l0, hb0, -, hL0⟩ := InvarChain.transition1_ctx _ _ _ _ hb1 hN
    obtain ⟨q', trctx', hq', htb', -⟩ := JoinStep.rTrCtx_at wf pcall0 crypto codec st tr qy hqv hb0 hN
    obtain ⟨q, trctx, l0', rfl, htb, hc, hch, -, -⟩ :=
      JoinStep.chainCtx_at wf pcall0 crypto codec st tr _ hqv hbase hN
    refine ⟨q, trctx, rfl, hc, ?_⟩
    rcases hes with ⟨e, he⟩ | ⟨hcv, hni, harm⟩
    · exact absurd he (hnw e)
    have hmsg : ∃ msg sigs, EnumeratedNetwork.transitionEvent crypto
        (.local_ d c l) = .message msg sigs ∧
        (chainPC pcall0 codec).msgView msg = some u := by
      rcases harm with ⟨-, ha⟩ | hv
      · refine InvarCover.acceptPay_message (chainPC pcall0 codec) (chainSt st).extra.priv
          c.toReads d _ u ?_
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ha
        obtain ⟨y, hy, -⟩ := Option.bind_eq_some_iff.mp hx
        rw [hy]; rfl
      · unfold AbstractChain.EntryVoteStep at hv
        exact TimelyFacts.voteEntry_message (chainPC pcall0 codec) (chainSt st).extra.priv d _ u hv
    obtain ⟨msg, sigs, hev, hmv⟩ := hmsg
    have hev0 : EnumeratedNetwork.transitionEvent crypto tr.base = .message msg sigs := by
      rw [htb']
      exact InvarCover.LStep.event' (hL1.trans hL0) d d c trctx' hev
    rw [hev, ← hev0] at harm
    subst hc
    have hv := hch.1 N.first.first hn
    have hnow : ∃ pu, q.first.first.nowEnterView
        (HotStuffLogServiceImplementation.context wf codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx).first.first.toReads =
        some (u, pu) := by
      have hx := hv.2.2.2.2.2.2.1
        (HotStuffLogServiceImplementation.context wf codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx).first.first.toReads u
      rcases harm with ⟨hacc, ha⟩ | hvote
      · obtain ⟨pu, hpu⟩ := Option.isSome_iff_exists.mp ha
        exact ⟨pu, hx pu hen0 (Or.inl ⟨hacc, hpu⟩)⟩
      · unfold AbstractChain.EntryVoteStep at hvote
        obtain ⟨pu, hpu⟩ := Option.isSome_iff_exists.mp hvote
        by_cases hpa : ((N.first.first.views u).accepted.isNone = true ∧
            ((AbstractChain.acceptPay (chainPC pcall0 codec) (chainSt st).extra.priv
              (HotStuffLogServiceImplementation.context wf codec
                (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx).first.first.toReads
              d (EnumeratedNetwork.transitionEvent crypto tr.base) u).bind
              fun q => (HotStuffBlock.decodeProposal q).map (·.entry)).isSome = true)
        · obtain ⟨pa, hpa'⟩ := Option.isSome_iff_exists.mp hpa.2
          exact ⟨pa, hx pa hen0 (Or.inl ⟨hpa.1, hpa'⟩)⟩
        · exact ⟨pu, hx pu hen0 (Or.inr ⟨hpa, hpu⟩)⟩
    obtain ⟨pu, hnow⟩ := hnow
    have hpv : (HotStuffLogServiceImplementation.readings wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest).pview =
        match (HotStuffLogServiceImplementation.readings wf codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest).entered with
        | some (v, _) => v
        | none => q.first.second.curView () := rfl
    have hcv' : q.first.second.curView () ≤ u := hcv
    cases hent : (HotStuffLogServiceImplementation.readings wf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest).entered with
    | none =>
      rw [hpv, hent]
      refine Nat.le_antisymm hcv' (Nat.not_lt.mp fun hlt => ?_)
      obtain ⟨w', p', h'⟩ := TimelyFacts.entered_of_nowEnter wf codec _ q _ hnow hlt
      rw [hent] at h'
      cases h'
    | some x =>
      obtain ⟨w, pw⟩ := x
      rw [hpv, hent]
      simp only
      have hne : w ≠ u + 1 := by
        intro hw
        have hpe : (HotStuffLogServiceImplementation.readings wf codec
            (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest).pentry.isSome = true := by
          show (match (HotStuffLogServiceImplementation.readings wf codec
            (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest).entered with
            | some (_, p) => some p
            | none => _).isSome = true
          rw [hent]; rfl
        have h1 := LiveGap.interruptEntry_pview wf codec _ q _ hpe
        rw [hpv, hent] at h1
        simp only at h1
        rw [hw] at h1
        have h2 := interruptEntry_none_of hni
        exact absurd h2 (Option.isSome_iff_ne_none.mp h1)
      have hmv0 : AbstractChain.msgViewOf (chainPC pcall0 codec)
          (EnumeratedNetwork.transitionEvent crypto tr.base) = some u := by
        rw [hev0]; exact hmv
      rcases LiveCtxLinks.entered_arms wf codec _ q _ hent with
        ⟨v, cc, val, hy, hw⟩ | ⟨v, vp, pl, hy, hw⟩ | hn'
      · have := ((hv.1 _).2 v cc val hy).1
        rw [hmv0] at this; cases this
        exact absurd hw hne
      · have := ((hv.2.2.2.2.1 _).2 v vp pl hy).1
        rw [hmv0] at this; cases this
        exact absurd hw hne
      · have h3 : (some (w, pw) : Option (View × ViewProof)) = some (u, pu) :=
          hn'.symm.trans hnow
        cases h3; rfl

def SrcGuardRest (p : NodeID) (wf : Runtime.Message → Bool)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query) : Prop :=
  match (JoinStep.chainTr wf crypto codec st tr qy).base with
  | .local_ dest ctx _ =>
    dest = p →
    ∀ node, HonestNode (chainSt st).nodes dest node → ∀ u,
      dest = AbstractChain.leader (chainSt st).extra.params (chainSt st).nodes.length u →
      (chainSt st).extra.send u = none →
      (∀ u', u < u' → ¬ AbstractChain.SomeEntered (chainSt st).nodes u') →
      ∀ q trctx, qy = some q → ctx = (HotStuffLogServiceImplementation.context wf codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx).first.first →
        let r := HotStuffLogServiceImplementation.readings wf codec
          (EnumeratedNetwork.transitionEvent crypto tr.base) q trctx.checkRequest
        r.pview = u →
        EntryKnown r ∧ LeadsFresh q.second r ∧ HoldsPick q.second r ∧ PickGood wf q.second r
  | .global _ => True

theorem proposalGuardAt_of (p : NodeID) (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
    (qy : Option Query)
    (hA : SrcStepView p wf pcall0 crypto codec st tr qy)
    (hR : SrcGuardRest (M := M) (CS := CS) p wf crypto codec st tr qy) :
    ProposalGuardAt p wf pcall0 crypto codec st tr qy := by
  unfold SrcStepView at hA
  unfold SrcGuardRest at hR
  unfold ProposalGuardAt
  split at hA
  · rename_i dest ctx lt hb
    rw [hb] at hR ⊢
    intro hdp node hn u hl hs hen0 htop hes
    obtain ⟨q, trctx, hqq, hc, hpv⟩ := hA hdp node hn u hl hs hen0 (by rw [hb]; exact hes)
    obtain ⟨hE, hL, hH, hG⟩ := hR hdp node hn u hl hs htop q trctx hqq hc hpv
    exact ⟨q, trctx, hc, driverGuard_of wf q.second _ u hpv hE hL hH hG⟩
  · rename_i g hb
    rw [hb]
    trivial

end LiveClosedLS

end HotStuffLogServiceRestriction
