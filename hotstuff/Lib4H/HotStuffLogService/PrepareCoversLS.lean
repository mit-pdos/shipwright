import Lib4H.HotStuffLogService.PrecommitCovers
import Lib4H.HotStuffLogService.EntryFresh2

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace PrepareCoversInv

open LiveClosedLS

variable {M CS P1 P2 Nonce : Type}

def HasCert (nd : AbstractChain.Node) (w : View) : Prop :=
  ((nd.views w).prepared).isSome = true ∨
    ((nd.views w).locked).isSome = true ∨
    ((nd.views w).commit).isSome = true

def PrepareCoversLS (st : State P1 P2) : Prop :=
  ∀ id N, HonestNode st.nodes id N → ∀ w, HasCert N.first.first w →
    EntryFresh.PrepAt w N.first.second

theorem prepareCoversLS_init {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) : PrepareCoversLS st := by
  intro id N hN w hw
  rw [(node_init hi hN).1] at hw
  simp [HasCert, AbstractChain.initNode, AbstractChain.initViewNode] at hw

section step

variable (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
  (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
  (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
  (qy : Option Query)

def NewCertLearned : Prop :=
  ∀ id (N : Node), HonestNode st.nodes id N → ∀ w, ¬ HasCert N.first.first w →
    HasCert (AbstractChain.nextNode (chainPC pcall0 codec) crypto (chainSt st)
      (JoinStep.chainTr wf crypto codec st tr qy) id N.first.first) w →
    EntryFresh.PrepAt w (AbstractChainState.nextNode (csPC pcall0 codec) crypto (csSt st)
      (JoinStep.csTr wf crypto codec st tr qy) id N.first.second)

theorem prepareCoversLS_next (hnew : NewCertLearned wf pcall0 crypto codec st tr qy)
    (h : PrepareCoversLS st) : PrepareCoversLS (nextState wf pcall0 crypto codec st tr qy) := by
  intro id N' hN' w hc
  obtain ⟨N, hN, e1, e2, -⟩ := JoinStep.nextState_honest wf pcall0 crypto codec st tr qy hN'
  rw [e2]
  by_cases hold : HasCert N.first.first w
  · exact EntryFresh.nextNode_pa _ _ _ _ _ _ (h id N hN w hold)
  · rw [e1] at hc
    exact hnew id N hN w hold hc

theorem prepareCovers_ctx (hq : LiveRef.StepQueryValid pcall0 crypto codec st tr qy)
    (hPC : PrepareCoversLS st)
    {d : NodeID} {c : ChainAPI.Context} {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : (JoinStep.chainTr wf crypto codec st tr qy).base = .local_ d c l)
    {nd : AbstractChain.Node} (hn : HonestNode (chainSt st).nodes d nd) :
    AbstractChain.PrepareCovers nd c.toReads := by
  obtain ⟨N1, hN1, rfl⟩ := honest_of_nodes1 hn
  obtain ⟨N, hN, rfl⟩ := honest_of_nodes1 hN1
  obtain ⟨q, trctx, l0, rfl, htb, hc, -, hch, -⟩ :=
    JoinStep.chainCtx_at wf pcall0 crypto codec st tr qy hq.1 hb hN
  subst hc
  intro w hw
  obtain ⟨p, hp, hle⟩ := hPC d N hN w hw
  exact ⟨p, hch.2.2.1.trans hp, hle⟩

theorem prepareCoversStep_of (hq : LiveRef.StepQueryValid pcall0 crypto codec st tr qy)
    (hPC : PrepareCoversLS st) :
    PrecommitCovers.PrepareCoversStep wf crypto codec st tr qy := by
  intro dest ctx l hb nd hn
  exact prepareCovers_ctx wf pcall0 crypto codec st tr qy hq hPC hb hn

theorem nextNodes_eq :
    ProofBuilder.nextNodes (AbstractChain.nextNode (chainPC pcall0 codec) crypto) (chainSt st)
      (JoinStep.chainTr wf crypto codec st tr qy) =
      (chainSt (nextState wf pcall0 crypto codec st tr qy)).nodes := by
  have hlen := EntryFresh.chainLen_next wf pcall0 crypto codec st tr qy
  apply List.ext_getElem?
  intro i
  by_cases hl : i < (chainSt st).nodes.length
  · have hl' : i < (chainSt (nextState wf pcall0 crypto codec st tr qy)).nodes.length := by
      rw [hlen]; exact hl
    simp only [ProofBuilder.nextNodes, Dafny.Seq.gen, List.getElem?_ofFn]
    rw [dif_pos hl, List.getElem?_eq_getElem hl']
    cases hg : (chainSt st).nodes[i] with
    | some x =>
      have hf := VotedStored.honest_chain_fwd wf pcall0 crypto codec st tr qy
        (show HonestNode (chainSt st).nodes i x by
          unfold HonestNode; rw [List.getElem?_eq_getElem hl, hg])
      unfold HonestNode at hf
      rw [List.getElem?_eq_getElem hl'] at hf
      simp only [Option.some.injEq] at hf
      simp [hf]
    | none =>
      cases hg' : (chainSt (nextState wf pcall0 crypto codec st tr qy)).nodes[i] with
      | none => simp
      | some x' =>
        obtain ⟨x, hx, -⟩ := VotedStored.honest_chain_bwd wf pcall0 crypto codec st tr qy
          (show HonestNode _ i x' by unfold HonestNode; rw [List.getElem?_eq_getElem hl', hg'])
        unfold HonestNode at hx
        rw [List.getElem?_eq_getElem hl, hg] at hx; cases hx
  · have hl' : ¬ i < (chainSt (nextState wf pcall0 crypto codec st tr qy)).nodes.length := by
      rw [hlen]; exact hl
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hl')]
    simp only [ProofBuilder.nextNodes, Dafny.Seq.gen, List.getElem?_ofFn]
    rw [dif_neg hl]

theorem newPrecommitVoters_holds :
    PrecommitCovers.NewPrecommitVoters wf pcall0 crypto codec st tr qy := by
  intro w hold hw
  have e : (chainSt (nextState wf pcall0 crypto codec st tr qy)).extra =
      AbstractChain.nextBase (chainPC pcall0 codec) crypto (chainSt st)
        (JoinStep.chainTr wf crypto codec st tr qy) :=
    JoinStep.chain_extra_eq wf pcall0 crypto codec st tr qy
  rw [e] at hw
  rw [← nextNodes_eq wf pcall0 crypto codec st tr qy]
  unfold AbstractChain.nextBase at hw
  split at hw
  · exact absurd hw (by rw [hold]; decide)
  · unfold ifHonest at hw
    split at hw
    · simp only [AbstractChain.nextExtra, hold, Bool.false_or, decide_eq_true_eq] at hw
      exact hw.2.2.2.2
    · exact absurd hw (by rw [hold]; decide)

theorem precommitQ_next' (hq : LiveRef.StepQueryValid pcall0 crypto codec st tr qy)
    (hPC : PrepareCoversLS st) (h : PrecommitCovers.PrecommitQ st) :
    PrecommitCovers.PrecommitQ (nextState wf pcall0 crypto codec st tr qy) :=
  PrecommitCovers.precommitQ_next wf pcall0 crypto codec st tr qy
    (prepareCoversStep_of wf pcall0 crypto codec st tr qy hq hPC)
    (newPrecommitVoters_holds wf pcall0 crypto codec st tr qy) h

theorem pair_next (hq : LiveRef.StepQueryValid pcall0 crypto codec st tr qy)
    (hnew : NewCertLearned wf pcall0 crypto codec st tr qy)
    (h : PrecommitCovers.PrecommitQ st ∧ PrepareCoversLS st) :
    PrecommitCovers.PrecommitQ (nextState wf pcall0 crypto codec st tr qy) ∧
      PrepareCoversLS (nextState wf pcall0 crypto codec st tr qy) :=
  ⟨precommitQ_next' wf pcall0 crypto codec st tr qy hq h.2 h.1,
    prepareCoversLS_next wf pcall0 crypto codec st tr qy hnew h.2⟩

end step

end PrepareCoversInv

end HotStuffLogServiceRestriction
