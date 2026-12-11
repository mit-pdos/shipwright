import Lib4H.HotStuffLogService.MeasureV6

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace PhaseViewsAhead

open LiveRef LiveGlue LiveTaskLS
open Measure MeasureV2 MeasureV3 AheadCount LiveCommitSend LiveCommitted LiveCommitHit
  LiveResolve LiveGap PhaseViews ViewsHyps ViewsResidue JoinFacts StoreFacts MeasureV4 LiveViews
  PhaseViewsX TimelyBase MeasureV5
open PhaseFetchT LearnTargets LagTargets PhaseCover PhaseGhost PhaseGhostP PhaseLearnCover
  PhaseLearnFetch PhaseLearnDecide PhaseViewsP MeasureV6

variable {M CS P1 P2 Nonce : Type}

set_option linter.unusedSimpArgs false

section Lemmas

variable {value : ViewProof → ProtocolDefinitions.Value} {wf : Runtime.Message → Bool}
  {size : NodeID}

theorem lagAt_le_step {st st' : State P1 P2} {k0 : RClientsAPI.Key}
    (hns : NodesStepX st st' k0)
    (hpred : 0 < k0.2 → ExecKey.ExecKey value wf size (Ex st) (predKey k0))
    (hstab : ∀ m b, DecidedBlock (Ex st) m b → DecidedBlock (Ex st') m b)
    (hu : ExecKey.Uniq (Ex st)) (hu' : ExecKey.Uniq (Ex st'))
    (hdown : LiveClosedLS.DecidedDownClosed (Ex st))
    (hledger : ∀ id n n', nodeAt st id = some n → nodeAt st' id = some n' →
      n.second.ledger.exec ≤ n'.second.ledger.exec) (id : NodeID) :
    lagAt value wf size st' k0 id ≤ lagAt value wf size st k0 id := by
  unfold lagAt
  cases hn' : nodeAt st' id with
  | none => exact Nat.zero_le _
  | some n' =>
    obtain ⟨n, hn, -⟩ := hns.2 id n' hn'
    rw [hn]
    dsimp only
    by_cases hc : 0 < k0.2 ∧ n'.second.ledger.exec ≤ execHeight value wf size (Ex st') (predKey k0)
    · obtain ⟨hpos, hle⟩ := hc
      have hp := hpred hpos
      have he := execHeight_stable hstab hu hu' hdown hp
      have hm := hledger id n n' hn hn'
      have hle2 : n.second.ledger.exec ≤ execHeight value wf size (Ex st) (predKey k0) :=
        Nat.le_trans hm (he ▸ hle)
      rw [if_pos ⟨hpos, hle⟩, if_pos ⟨hpos, hle2⟩]
    · rw [if_neg hc]
      exact Nat.zero_le _

theorem lag_le_step {st st' : State P1 P2} {k0 : RClientsAPI.Key}
    (hns : NodesStepX st st' k0)
    (hpred : 0 < k0.2 → ExecKey.ExecKey value wf size (Ex st) (predKey k0))
    (hstab : ∀ m b, DecidedBlock (Ex st) m b → DecidedBlock (Ex st') m b)
    (hu : ExecKey.Uniq (Ex st)) (hu' : ExecKey.Uniq (Ex st'))
    (hdown : LiveClosedLS.DecidedDownClosed (Ex st))
    (hledger : ∀ id n n', nodeAt st id = some n → nodeAt st' id = some n' →
      n.second.ledger.exec ≤ n'.second.ledger.exec) :
    lag value wf size st' k0 ≤ lag value wf size st k0 := by
  unfold lag
  rw [hns.1]
  exact sum_le_pw _ _ _ (fun i _ => lagAt_le_step hns hpred hstab hu hu' hdown hledger i)

def TargetsAboveExec (value : ViewProof → ProtocolDefinitions.Value) (wf : Runtime.Message → Bool)
    (size : NodeID) (st : State P1 P2) (k0 : RClientsAPI.Key) : Prop :=
  ∀ id n, nodeAt st id = some n → ∀ h ∈ targets value wf size (Ex st) n.second k0,
    n.second.ledger.exec ≤ h

theorem tStar_mem {st : State P1 P2} {k0 : RClientsAPI.Key}
    (hp : 0 < pend value wf size st k0) :
    ∃ n, nodeAt st (nStar value wf size st k0) = some n ∧
      tStar value wf size st k0 ∈ targets value wf size (Ex st) n.second k0 := by
  have hex : ∃ id, 0 < nodePend value wf size st k0 id := by
    refine Classical.byContradiction fun hne => ?_
    have h0 : nodePend value wf size st k0 = fun _ => 0 :=
      funext fun i => Nat.eq_zero_of_not_pos fun h => hne ⟨i, h⟩
    unfold pend at hp
    rw [h0] at hp
    simp at hp
  have hs : nStar value wf size st k0 = Nat.find hex := by unfold nStar; rw [dif_pos hex]
  have hpos := Nat.find_spec hex
  rw [← hs] at hpos
  unfold nodePend at hpos
  cases hn : nodeAt st (nStar value wf size st k0) with
  | none => rw [hn] at hpos; exact absurd hpos (Nat.lt_irrefl 0)
  | some n =>
    rw [hn] at hpos
    dsimp only at hpos
    refine ⟨n, rfl, ?_⟩
    unfold tStar
    rw [hn]
    dsimp only
    unfold pendCount at hpos
    cases hm : (targets value wf size (Ex st) n.second k0).min? with
    | none =>
      rw [List.min?_eq_none_iff] at hm
      rw [hm] at hpos; exact absurd hpos (Nat.lt_irrefl 0)
    | some m => exact List.min?_mem hm

theorem pend_lt_of_done {st st' : State P1 P2} {k0 : RClientsAPI.Key}
    (hF : FreezeHyps value wf size st st' k0) (hp : 0 < pend value wf size st k0)
    (hT : TargetsAboveExec value wf size st' k0)
    (hd : DoneAt st' (nStar value wf size st k0) (tStar value wf size st k0)) :
    pend value wf size st' k0 < pend value wf size st k0 := by
  have hle := pend_le_of_step hF
  refine Nat.lt_of_le_of_ne hle fun ep => ?_
  have hx := nStar_eq_of_pend_eq hF ep
  have ht := tStar_eq_of_pend_eq hF ep
  obtain ⟨n', hn', hmem⟩ := tStar_mem (value := value) (wf := wf) (size := size) (st := st')
    (k0 := k0) (by rw [ep]; exact hp)
  have hle2 := hT _ n' hn' _ hmem
  obtain ⟨node, hnode, hlt⟩ := hd
  rw [hx] at hn'
  have e : node = n' := Option.some.inj ((nodeAt_iff.mpr hnode).symm.trans hn')
  subst e
  rw [ht] at hle2
  exact absurd hlt (Nat.not_lt.mpr hle2)

end Lemmas

section Steps

variable (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
  (params : List (Option ImplParameters)) (crypto : Cryptosystem Nonce)
  (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
  (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
  (qy : Option Query)
  (holderOf : State P1 P2 → NodeID → View → NodeID) (idle : ProofBuilder.AbstractTask Task)
  (hr : State P1 P2 → NodeID → View → Nat × Nat)

theorem ledgerMono_next : ∀ id n n', nodeAt st id = some n →
    nodeAt (nextState wf pcall0 crypto codec st tr qy) id = some n' →
    n.second.ledger.exec ≤ n'.second.ledger.exec := by
  intro id n n' hn hn'
  obtain ⟨m, hm, -, -, e3⟩ :=
    JoinStep.nextState_honest wf pcall0 crypto codec st tr qy (nodeAt_iff.mp hn')
  have e : m = n := Option.some.inj ((nodeAt_iff.mpr hm).symm.trans hn)
  subst e
  rw [e3]
  exact DecidedSome.clients_exec_le _ _ _ _ _ _

theorem coverHolds_ex_kept (hI : InvarLive wf pcall0 crypto codec st)
    (hq : StepQueryValid pcall0 crypto codec st tr qy) (t : Nat)
    (h : ∃ n, CoverHolds st t n) :
    ∃ n, CoverHolds (nextState wf pcall0 crypto codec st tr qy) t n := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, CoverFacts.coverKept_next wf pcall0 crypto codec st tr qy hI hq t n hn⟩

structure AheadStageOpen (h src x : NodeID) (t : Nat) : Prop where
  commitBound : CoverFacts.CommitBound st
  accInv : CoverFacts4.AccInv (chainPC pcall0 codec) st
  pendingAcc : PendingKept.PendingAcc pcall0 codec st x
  fetchOpen : ∀ node node', HonestNode st.nodes x node →
    HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes x node' →
    FetchOpenL wf pcall0 crypto codec st tr qy holderOf hr x node node'
  decideOpen : FetchedAt st x t → ∀ node, HonestNode st.nodes x node →
    DecideOpenL wf crypto codec st tr qy x t node
  ledgerCovers : LedgerCover.LedgerCovers st
  execGeFrontier : DecidedSome.ExecGeFrontier st
  ghostOpen : (¬ ∃ n, CoverHolds st t n) → GhostOpenP wf pcall0 crypto codec st tr qy (hK t) h src

theorem ahead_slots_step (h src : NodeID) (cnt : ProtocolDefinitions.Counter) (x : NodeID)
    (t : Nat) (hcnt : Task.frontierOf st h src ≤ cnt)
    (hinv : InvarLive wf pcall0 crypto codec st)
    (hinv' : InvarLive wf pcall0 crypto codec (nextState wf pcall0 crypto codec st tr qy))
    (hqv : StepQueryValid pcall0 crypto codec st tr qy) (hs : st.stable = true)
    (hxH : ∃ n, HonestNode st.nodes x n)
    (ho : AheadStageOpen wf pcall0 crypto codec st tr qy holderOf hr h src x t) :
    AbsFair wf pcall0 params crypto codec (.advanceF h src) st tr qy ∨
    Task.aComp (nextState wf pcall0 crypto codec st tr qy) h src cnt < Task.aComp st h src cnt ∨
    DoneAt (nextState wf pcall0 crypto codec st tr qy) x t ∨
    Lt4 (aheadSlots pcall0 codec hr (nextState wf pcall0 crypto codec st tr qy) x t)
      (aheadSlots pcall0 codec hr st x t) ∨
    (aheadSlots pcall0 codec hr (nextState wf pcall0 crypto codec st tr qy) x t =
        aheadSlots pcall0 codec hr st x t ∧
      aheadTask pcall0 codec holderOf idle (nextState wf pcall0 crypto codec st tr qy) h x t =
        aheadTask pcall0 codec holderOf idle st h x t ∧
      ¬ ChildFair wf pcall0 crypto codec st tr qy
        (aheadTask pcall0 codec holderOf idle st h x t)) := by
  by_cases hf : FetchedAt st x t
  ·
    have hf' := fetchedAt_kept wf pcall0 crypto codec st tr qy x t hinv hinv' hf
    obtain ⟨node, hn, -⟩ := id hf
    obtain ⟨node', hn', -⟩ := id hf'
    rcases decide_core_done wf pcall0 crypto codec st tr qy x t hinv hqv ho.ledgerCovers
        ho.execGeFrontier hs hn hn' hf (ho.decideOpen hf node hn) with h | h | ⟨e1, e2, e3⟩
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (aheadSlots_lt_decide hf hf' h))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ?_, ?_⟩)))
      · rw [decideKey_eq, decideKey_eq] at e1
        simp only [Prod.mk.injEq] at e1
        obtain ⟨a1, a2, a3⟩ := e1
        unfold aheadSlots; rw [if_pos hf, if_pos hf', a1, a2, a3]
      · unfold aheadTask; rw [if_pos hf, if_pos hf', e2]
      · unfold aheadTask; rw [if_pos hf]; exact e3
  by_cases hc : CoveredAt (hK t) st x x
  ·
    have hc' := coveredAt_kept wf pcall0 crypto codec st tr qy x t hinv hqv hc
    by_cases hf' : FetchedAt (nextState wf pcall0 crypto codec st tr qy) x t
    · exact Or.inr (Or.inr (Or.inr (Or.inl (aheadSlots_lt_fetch hf hc hc' (Or.inl hf')))))
    obtain ⟨node, hn, -⟩ := id hc
    obtain ⟨node', hn', -⟩ := id hc'
    rcases fetch_core wf pcall0 crypto codec st tr qy holderOf idle hr x t hinv hinv' hqv hs hn hn'
        hc hf (ho.fetchOpen node node' hn hn') with h | h | ⟨e1, e2, e3⟩
    · exact absurd h hf'
    · exact Or.inr (Or.inr (Or.inr (Or.inl (aheadSlots_lt_fetch hf hc hc' (Or.inr h)))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ?_, ?_⟩)))
      · rw [fetchKey_eq, fetchKey_eq] at e1
        simp only [Prod.mk.injEq] at e1
        obtain ⟨a1, a2, a3, a4⟩ := e1
        unfold aheadSlots; rw [if_neg hf, if_pos hc, if_neg hf', if_pos hc', a1, a2, a3, a4]
      · unfold aheadTask; rw [if_neg hf, if_pos hc, if_neg hf', if_pos hc', e2]
      · unfold aheadTask; rw [if_neg hf, if_pos hc]; exact e3
  by_cases hg : ∃ n, CoverHolds st t n
  ·
    have hg' := coverHolds_ex_kept wf pcall0 crypto codec st tr qy hinv hqv t hg
    by_cases hX : FetchedAt (nextState wf pcall0 crypto codec st tr qy) x t ∨
        CoveredAt (hK t) (nextState wf pcall0 crypto codec st tr qy) x x
    · exact Or.inr (Or.inr (Or.inr (Or.inl (aheadSlots_lt_cover hf hc hg hg'
        (hX.elim Or.inl (fun h => Or.inr (Or.inl h)))))))
    have hf' : ¬ FetchedAt (nextState wf pcall0 crypto codec st tr qy) x t := fun h => hX (Or.inl h)
    have hc' : ¬ CoveredAt (hK t) (nextState wf pcall0 crypto codec st tr qy) x x :=
      fun h => hX (Or.inr h)
    rcases cover_core wf pcall0 crypto codec st tr qy x t hinv hqv hs ho.commitBound ho.accInv
        ho.pendingAcc hxH hg hc with h | h | ⟨e1, e2, e3⟩
    · exact absurd h hc'
    · exact Or.inr (Or.inr (Or.inr (Or.inl (aheadSlots_lt_cover hf hc hg hg'
        (Or.inr (Or.inr h))))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ?_, ?_⟩)))
      · unfold aheadSlots; rw [if_neg hf, if_neg hc, if_pos hg, if_neg hf', if_neg hc', if_pos hg', e1]
      · unfold aheadTask; rw [if_neg hf, if_neg hc, if_pos hg, if_neg hf', if_neg hc', if_pos hg', e2]
      · unfold aheadTask; rw [if_neg hf, if_neg hc, if_pos hg]; exact e3
  by_cases hX : FetchedAt (nextState wf pcall0 crypto codec st tr qy) x t ∨
      CoveredAt (hK t) (nextState wf pcall0 crypto codec st tr qy) x x ∨
      ∃ n, CoverHolds (nextState wf pcall0 crypto codec st tr qy) t n
  · exact Or.inr (Or.inr (Or.inr (Or.inl (aheadSlots_lt_ghost hf hc hg
      (hX.elim Or.inl (fun h => Or.inr (h.elim Or.inl (fun h => Or.inr (Or.inl h)))))))))
  have hf' : ¬ FetchedAt (nextState wf pcall0 crypto codec st tr qy) x t := fun h => hX (Or.inl h)
  have hc' : ¬ CoveredAt (hK t) (nextState wf pcall0 crypto codec st tr qy) x x :=
    fun h => hX (Or.inr (Or.inl h))
  have hg' : ¬ ∃ n, CoverHolds (nextState wf pcall0 crypto codec st tr qy) t n :=
    fun h => hX (Or.inr (Or.inr h))
  rcases step_ghostP wf pcall0 params crypto codec st tr qy (hK t) h src cnt hcnt hinv hqv
      (ho.ghostOpen hg) with h | h | ⟨-, -, h⟩ | h | ⟨e1, e2, e3⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact absurd h hg'
  · unfold keyGhostP at h
    rw [lsLess_iff'] at h
    simp only [mk8, pA, pPhase, pC1, pC2, pC3, pC4, pC5, pC6, hK] at h
    rcases h with h | ⟨-, h⟩
    · exact Or.inr (Or.inl h)
    refine Or.inr (Or.inr (Or.inr (Or.inl (aheadSlots_lt_ghost hf hc hg
      (Or.inr (Or.inr (Or.inr ?_)))))))
    simp only [Lt3]
    omega
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ?_, ?_⟩)))
    · unfold keyGhostP at e1
      simp only [mk8, Prod.mk.injEq, hK] at e1
      obtain ⟨-, -, a1, a2, a3, -⟩ := e1
      unfold aheadSlots; rw [if_neg hf, if_neg hc, if_neg hg, if_neg hf', if_neg hc', if_neg hg', a1, a2, a3]
    · unfold aheadTask; rw [if_neg hf, if_neg hc, if_neg hg, if_neg hf', if_neg hc', if_neg hg', e2]
    · unfold aheadTask; rw [if_neg hf, if_neg hc, if_neg hg]; exact e3

structure AheadOpen (size h src : NodeID) : Prop where
  newDecided : ∀ id n n', nodeAt st id = some n →
    nodeAt (nextState wf pcall0 crypto codec st tr qy) id = some n' →
    NewDecidedExec reqValue wf size
      (Ex (nextState wf pcall0 crypto codec st tr qy)) n.second n'.second (nextKey st h src)
  targetsAbove : TargetsAboveExec reqValue wf size
    (nextState wf pcall0 crypto codec st tr qy) (nextKey st h src)
  srcHonest : ∃ ns, HonestNode st.nodes h ns
  stage : AheadStageOpen wf pcall0 crypto codec st tr qy holderOf hr h src
    (nStar reqValue wf size st (nextKey st h src))
    (tStar reqValue wf size st (nextKey st h src))

theorem step_viewsL_ahead (size : NodeID) (h src : NodeID) (cnt : ProtocolDefinitions.Counter)
    (hcnt : Task.frontierOf st h src ≤ cnt)
    (hinv : InvarLive wf pcall0 crypto codec st)
    (hqv : StepQueryValid pcall0 crypto codec st tr qy)
    (hsize : (clSt st).extra.params.issuers = size)
    (hall : AllHold st (nextKey st h src))
    (hcan : ExecKey.ExpectedCanon reqValue wf size st)
    (hl : lag reqValue wf size st (nextKey st h src) = 0)
    (ha : IsAhead reqValue wf size st (nextKey st h src))
    (hk0 : ¬ ExecKey.ExecKey reqValue wf size (Ex st) (nextKey st h src))
    (ho : AheadOpen wf pcall0 crypto codec st tr qy holderOf hr size h src) :
    AbsFair wf pcall0 params crypto codec (.advanceF h src) st tr qy ∨
    Task.aComp (nextState wf pcall0 crypto codec st tr qy) h src cnt < Task.aComp st h src cnt ∨
    (Task.aComp (nextState wf pcall0 crypto codec st tr qy) h src cnt = Task.aComp st h src cnt ∧
      nextKey (nextState wf pcall0 crypto codec st tr qy) h src = nextKey st h src ∧
      ExecKey.ExecKey reqValue wf size
        (Ex (nextState wf pcall0 crypto codec st tr qy)) (nextKey st h src)) ∨
    lsLess (keyViewsL reqValue wf size pcall0 codec hr
        (nextState wf pcall0 crypto codec st tr qy) h src cnt)
      (keyViewsL reqValue wf size pcall0 codec hr st h src cnt) ∨
    (keyViewsL reqValue wf size pcall0 codec hr
        (nextState wf pcall0 crypto codec st tr qy) h src cnt =
        keyViewsL reqValue wf size pcall0 codec hr st h src cnt ∧
      ctaskViewsL reqValue wf size pcall0 codec holderOf idle
        (nextState wf pcall0 crypto codec st tr qy) h src =
        ctaskViewsL reqValue wf size pcall0 codec holderOf idle st h src ∧
      ¬ ChildFair wf pcall0 crypto codec st tr qy
        (ctaskViewsL reqValue wf size pcall0 codec holderOf idle st h src)) := by
  by_cases hs : st.stable = false
  · exact Or.inl (absFair_of_not_stable wf pcall0 params crypto codec _ st tr qy hs)
  have hs' : st.stable = true := by simpa using hs
  by_cases hA : Task.aComp st h src cnt = 0
  · exact Or.inl (absFair_of_aComp_zero wf pcall0 params crypto codec h src cnt st tr qy
      hcnt hA)
  by_cases hK : nextKey (nextState wf pcall0 crypto codec st tr qy) h src = nextKey st h src
  swap
  · exact Or.inr (Or.inl (aComp_lt_of_nextKey_change wf pcall0 crypto codec st tr qy h src cnt
      (Nat.pos_of_ne_zero hA) hK))
  have hAe := aComp_eq_of_key wf pcall0 crypto codec st tr qy h src cnt (Nat.pos_of_ne_zero hA) hK
  by_cases hD : ExecKey.ExecKey reqValue wf size
      (Ex (nextState wf pcall0 crypto codec st tr qy)) (nextKey st h src)
  · exact Or.inr (Or.inr (Or.inl ⟨hAe, hK, hD⟩))
  have hinv' := invarLive_next wf pcall0 crypto codec st tr qy hinv hqv
  have harr : AllArrived st (nextKey st h src) :=
    allArrived_of hinv.2.2.2.2.2.1 (fun id n hn => hall id n hn)
  have hlen := nodesLen_next wf pcall0 crypto codec st tr qy
  have hrelH := noReleaseK0X_edge wf pcall0 crypto codec st tr qy size hinv.1.1 hqv hsize hcan hk0
  have hns := nodesStepX_next wf pcall0 crypto codec st tr qy (nextKey st h src) hinv.2.2.1 hrelH
    harr hlen
  have hdown : LiveClosedLS.DecidedDownClosed (Ex st) := LiveClosedLS.decidedDownClosed_of hinv
  have hdk : ExecKeptX reqValue wf size (Ex st)
      (Ex (nextState wf pcall0 crypto codec st tr qy)) :=
    execKept_next wf pcall0 crypto codec st tr qy hinv.1.1 hdown
  obtain ⟨ns, hsrc⟩ := ho.srcHonest
  have hledger := ledgerMono_next wf pcall0 crypto codec st tr qy
  have hl' : lag reqValue wf size (nextState wf pcall0 crypto codec st tr qy)
      (nextKey st h src) = 0 := by
    have := lag_le_step (value := reqValue) (wf := wf) (size := size) hns
      (fun hpos => pred_execKey_src hcan hsrc hpos)
      (LiveClosedLS.decided_stab wf pcall0 crypto codec st tr qy)
      (LogFacts.decided_unique hinv.1.1.1)
      (InvarAuthStep.decidedUnique_next wf pcall0 crypto codec st tr qy hinv.1.1).2 hdown hledger
    omega
  have hAle := aheadSumX_le (value := reqValue) (wf := wf) (size := size) hdk hns
  rcases Nat.lt_or_ge (aheadSumX reqValue wf size
      (nextState wf pcall0 crypto codec st tr qy) (nextKey st h src))
      (aheadSumX reqValue wf size st (nextKey st h src)) with h1 | h1
  · exact Or.inr (Or.inr (Or.inr (Or.inl (keyViewsL_lt_of_aheadSum hAe hK hl ha hl' h1))))
  have heq : aheadSumX reqValue wf size (nextState wf pcall0 crypto codec st tr qy)
      (nextKey st h src) = aheadSumX reqValue wf size st (nextKey st h src) :=
    Nat.le_antisymm hAle h1
  have hF := freezeHyps_of (value := reqValue) (wf := wf) (size := size)
    wf pcall0 crypto codec st tr qy hinv.1.1 hdown hsrc hcan hns heq hD hledger ho.newDecided
  have hpe := pend_le_of_step hF
  rcases Nat.lt_or_ge (pend reqValue wf size
      (nextState wf pcall0 crypto codec st tr qy) (nextKey st h src))
      (pend reqValue wf size st (nextKey st h src)) with h2 | h2
  · exact Or.inr (Or.inr (Or.inr (Or.inl (keyViewsL_lt_of_pend hAe hK hl ha hl' heq h2))))
  have ep : pend reqValue wf size (nextState wf pcall0 crypto codec st tr qy)
      (nextKey st h src) = pend reqValue wf size st (nextKey st h src) :=
    Nat.le_antisymm hpe h2
  have hx := nStar_eq_of_pend_eq hF ep
  have ht := tStar_eq_of_pend_eq hF ep
  obtain ⟨nx, hnx, -⟩ := tStar_mem ha
  rcases ahead_slots_step wf pcall0 params crypto codec st tr qy holderOf idle hr h src cnt _ _ hcnt
      hinv hinv' hqv hs' ⟨nx, nodeAt_iff.mp hnx⟩ ho.stage with r | r | r | r | ⟨e1, e2, e3⟩
  · exact Or.inl r
  · omega
  · have := pend_lt_of_done hF ha ho.targetsAbove r
    omega
  · exact Or.inr (Or.inr (Or.inr (Or.inl (keyViewsL_lt_ahead hAe hK hl ha hl' heq ep hx ht r))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨keyViewsL_eq_ahead hAe hK hl ha hl' heq ep hx ht e1,
      ctaskViewsL_eq_ahead hK hl ha hl' ep hx ht e2, ?_⟩)))
    rw [ctaskViewsL_ahead hl ha]
    exact e3

end Steps

end PhaseViewsAhead

end HotStuffLogServiceRestriction
