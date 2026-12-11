import Lib4H.HotStuffLogService.PhaseFetchT
import Lib4H.HotStuffLogService.PhaseLearnCover

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace PhaseLearnFetch

open LiveRef LiveGlue LiveTaskLS
open Measure PhaseRunsFetch PhaseRunsFetch2 JoinFacts StoreFacts PhaseFetchT PhaseLearnCover

variable {M CS P1 P2 Nonce : Type}

def Lt4 (a b : Nat × Nat × Nat × Nat) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2.1 < b.2.1) ∨
  (a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.1 < b.2.2.1) ∨
  (a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.1 = b.2.2.1 ∧ a.2.2.2 < b.2.2.2)

theorem lt4_1 {a b c d a' b' c' d' : Nat} (h : a' < a) : Lt4 (a', b', c', d') (a, b, c, d) :=
  Or.inl h
theorem lt4_2 {a b c d b' c' d' : Nat} (h : b' < b) : Lt4 (a, b', c', d') (a, b, c, d) :=
  Or.inr (Or.inl ⟨rfl, h⟩)
theorem lt4_3 {a b c d c' d' : Nat} (h : c' < c) : Lt4 (a, b, c', d') (a, b, c, d) :=
  Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h⟩))
theorem lt4_4 {a b c d d' : Nat} (h : d' < d) : Lt4 (a, b, c, d') (a, b, c, d) :=
  Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, h⟩))

noncomputable def fetchKeyAt (hr : State P1 P2 → NodeID → View → Nat × Nat)
    (st : State P1 P2) (x : NodeID) (t : Nat) (node : Node) : Nat × Nat × Nat × Nat :=
  (c2T t node.first.second,
   gapCountV st.extra.first.first node.first.second (targetH node.first.second),
   (hrT hr st x node.first.second).1, (hrT hr st x node.first.second).2)

noncomputable def fetchKey (hr : State P1 P2 → NodeID → View → Nat × Nat)
    (st : State P1 P2) (x : NodeID) (t : Nat) : Nat × Nat × Nat × Nat :=
  match st.nodes[x]? with
  | some (some node) => fetchKeyAt hr st x t node
  | _ => (0, 0, 0, 0)

noncomputable def fM1 (hr : State P1 P2 → NodeID → View → Nat × Nat) (st : State P1 P2)
    (x : NodeID) (t : Nat) : Nat := (fetchKey hr st x t).1
noncomputable def fM2 (hr : State P1 P2 → NodeID → View → Nat × Nat) (st : State P1 P2)
    (x : NodeID) (t : Nat) : Nat := (fetchKey hr st x t).2.1
noncomputable def fM3 (hr : State P1 P2 → NodeID → View → Nat × Nat) (st : State P1 P2)
    (x : NodeID) (t : Nat) : Nat := (fetchKey hr st x t).2.2.1
noncomputable def fM4 (hr : State P1 P2 → NodeID → View → Nat × Nat) (st : State P1 P2)
    (x : NodeID) (t : Nat) : Nat := (fetchKey hr st x t).2.2.2

theorem fetchKey_eq (hr : State P1 P2 → NodeID → View → Nat × Nat) (st : State P1 P2)
    (x : NodeID) (t : Nat) :
    fetchKey hr st x t = (fM1 hr st x t, fM2 hr st x t, fM3 hr st x t, fM4 hr st x t) := rfl

theorem fetchKey_of {hr : State P1 P2 → NodeID → View → Nat × Nat} {st : State P1 P2}
    {x : NodeID} {node : Node} (hn : HonestNode st.nodes x node) (t : Nat) :
    fetchKey hr st x t = fetchKeyAt hr st x t node := by
  have h : st.nodes[x]? = some (some node) := hn
  simp only [fetchKey, h]

noncomputable abbrev fetchTaskL (holderOf : State P1 P2 → NodeID → View → NodeID)
    (idle : ProofBuilder.AbstractTask Task) (st : State P1 P2) (x : NodeID) :
    ProofBuilder.AbstractTask Task :=
  ctaskFetchT holderOf idle st x

def FetchedAt (st : State P1 P2) (x : NodeID) (t : Nat) : Prop :=
  ∃ node, HonestNode st.nodes x node ∧ DecidedCovers node.first.second t

section Steps

variable (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
  (crypto : Cryptosystem Nonce)
  (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
  (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
  (qy : Option Query)
  (holderOf : State P1 P2 → NodeID → View → NodeID)
  (idle : ProofBuilder.AbstractTask Task)
  (hr : State P1 P2 → NodeID → View → Nat × Nat)

theorem coveredAt_kept (x : NodeID) (t : Nat)
    (hI : InvarLive wf pcall0 crypto codec st) (hq : StepQueryValid pcall0 crypto codec st tr qy)
    (hc : CoveredAt (hK t) st x x) :
    CoveredAt (hK t) (nextState wf pcall0 crypto codec st tr qy) x x := by
  obtain ⟨node, hn, hcov⟩ := hc
  exact IndepFacts.commitKept_of wf pcall0 crypto codec st tr qy x hI hq node t hn hcov

structure FetchOpenL (x : NodeID) (node node' : Node) : Prop where
  viewUnique : DecidedViewUnique st.extra.first.first
  fetchEnabled : ∀ v, AbstractChainState.missing node.first.second = some v →
    st.stable = true →
    AbstractChainState.FetchEnabled (csSt st) (JoinStep.csTr wf crypto codec st tr qy)
      x (holderOf st x v) v
  retargetOk : AbstractChainState.RetargetOk node.first.second
  missingMoved : ∀ v, AbstractChainState.missing node.first.second = some v →
    node'.first.second.target = node.first.second.target →
    AbstractChainState.missing node'.first.second ≠ some v →
    (node'.first.second.store.get? v).isSome = true ∨
    gapCountV (nextState wf pcall0 crypto codec st tr qy).extra.first.first
        node'.first.second (targetH node.first.second) <
      gapCountV st.extra.first.first node.first.second (targetH node.first.second)
  holderStable : ∀ v, AbstractChainState.missing node.first.second = some v →
    AbstractChainState.missing node'.first.second = some v →
    (hr (nextState wf pcall0 crypto codec st tr qy) x v).1 < (hr st x v).1 ∨
    ((hr (nextState wf pcall0 crypto codec st tr qy) x v).1 = (hr st x v).1 ∧
      (hr (nextState wf pcall0 crypto codec st tr qy) x v).2 < (hr st x v).2) ∨
    (hr (nextState wf pcall0 crypto codec st tr qy) x v = hr st x v ∧
      holderOf (nextState wf pcall0 crypto codec st tr qy) x v = holderOf st x v)

theorem fetch_coreN (x : NodeID) (t : Nat) {node node' : Node}
    (hI : InvarLive wf pcall0 crypto codec st)
    (hI' : InvarLive wf pcall0 crypto codec (nextState wf pcall0 crypto codec st tr qy))
    (hq : StepQueryValid pcall0 crypto codec st tr qy) (hs' : st.stable = true)
    (hn : HonestNode st.nodes x node)
    (hn' : HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes x node')
    (hcov : Covered node.first.second t)
    (hnd : ¬ DecidedCovers node.first.second t)
    (ho : FetchOpenL wf pcall0 crypto codec st tr qy holderOf hr x node node') :
    DecidedCovers node'.first.second t ∨
    Lt4 (fetchKeyAt hr (nextState wf pcall0 crypto codec st tr qy) x t node')
      (fetchKeyAt hr st x t node) ∨
    (fetchKeyAt hr (nextState wf pcall0 crypto codec st tr qy) x t node' =
        fetchKeyAt hr st x t node ∧
      ctaskAtT holderOf idle (nextState wf pcall0 crypto codec st tr qy) x node' =
        ctaskAtT holderOf idle st x node ∧
      ¬ ChildFair wf pcall0 crypto codec st tr qy (ctaskAtT holderOf idle st x node)) := by
  obtain ⟨v, hv⟩ := missing_some_of_phase wf pcall0 crypto codec st hI hn hcov hnd ho.retargetOk
  have hj := (node_join wf pcall0 crypto codec st tr qy hn hn').1
  have hInv := (hI.1.1.2.2.2 x node hn).1
  have hL := hInv.2
  have hL' := (hI'.1.1.2.2.2 x node' hn').1.2
  have hg := InvarChain.chainGrows_next wf pcall0 crypto codec st tr qy
  obtain ⟨t0, b, ht, hb⟩ : ∃ t0 b, node.first.second.target = some t0 ∧
      HotStuffBlock.blockOfValue t0.2 = some b := by
    cases ht : node.first.second.target with
    | none => simp [AbstractChainState.missing, ht] at hv
    | some t0 =>
      obtain ⟨c, val⟩ := t0
      cases hb : HotStuffBlock.blockOfValue val with
      | none => simp [AbstractChainState.missing, ht, hb] at hv
      | some b => exact ⟨(c, val), b, rfl, hb⟩
  have hth := targetH_of ht hb
  unfold fetchKeyAt
  by_cases htc : node'.first.second.target = node.first.second.target
  ·
    have hth' : targetH node'.first.second = targetH node.first.second := by
      unfold targetH; rw [htc]
    have hc2 : c2T t node'.first.second = c2T t node.first.second := by
      unfold c2T; rw [hth']
    rw [hth', hc2]
    have hle := gapT_le wf pcall0 crypto codec st tr qy hI.1.1 hn hn' (targetH node.first.second)
    by_cases hsv : (node'.first.second.store.get? v).isSome = true
    · right; left
      exact lt4_2
        (gapT_lt_of_stored wf pcall0 crypto codec st tr qy hI.1.1 hn hn' ho.viewUnique hv hsv)
    · by_cases hv' : AbstractChainState.missing node'.first.second = some v
      swap
      · rcases ho.missingMoved v hv htc hv' with h | hlt
        · exact absurd h hsv
        · right; left
          exact lt4_2 hlt
      rcases Nat.lt_or_ge (gapCountV (nextState wf pcall0 crypto codec st tr qy).extra.first.first
          node'.first.second (targetH node.first.second))
          (gapCountV st.extra.first.first node.first.second (targetH node.first.second)) with
        hlt | hge
      · right; left
        exact lt4_2 hlt
      · have hc3 := Nat.le_antisymm hle hge
        rw [hc3]
        have e1 : hrT hr (nextState wf pcall0 crypto codec st tr qy) x node'.first.second =
            hr (nextState wf pcall0 crypto codec st tr qy) x v := by simp only [hrT, hv']
        have e0 : hrT hr st x node.first.second = hr st x v := by simp only [hrT, hv]
        rw [e1, e0]
        rcases ho.holderStable v hv hv' with hr1 | ⟨hr1e, hr1⟩ | ⟨hr1, hr2⟩
        · right; left
          exact lt4_3 hr1
        · right; left
          rw [hr1e]
          exact lt4_4 hr1
        right; right
        refine ⟨?_, ?_, ?_⟩
        · rw [hr1]
        · simp only [ctaskAtT, hv, hv', hr2]
        · simp only [ctaskAtT, hv]
          intro hf
          exact hsv (stored_of_fair wf pcall0 crypto codec st tr qy hn hn'
            (ho.fetchEnabled v hv hs') hf)
  ·
    obtain ⟨hdle, hcle⟩ := nextNode_moved (csPC pcall0 codec) crypto (csSt st)
      (JoinStep.csTr wf crypto codec st tr qy) x node.first.second hInv
      (by rw [← hj]; exact htc)
    rw [← hj] at hdle hcle
    obtain ⟨d, hd, hvd⟩ := hdle t0 ht
    have hPt := hL.decided.1 t0 ht
    have hPd := hL'.decided.2.1 d hd
    obtain ⟨bd, hbd, hhd⟩ := hmono hI'.1.1.1 (InvarChain.certP_mono hg hPt.1)
      (InvarChain.certPC_mono hg hPt.2.2) hPd.1 hvd hb
    by_cases hlt : targetH node.first.second < t
    ·
      right; left
      obtain ⟨node'', hn'', hcov''⟩ := IndepFacts.commitKept_of wf pcall0 crypto codec st tr qy
        x hI hq node t hn hcov
      have e := HonestNode.unique hn'' hn'
      rw [e] at hcov''
      obtain ⟨cv, bc, hc, hbc, hle⟩ := covered_cert hcov''
      obtain ⟨y, hy, hvy⟩ := hcle cv hc
      obtain ⟨hPc, -, hPCc⟩ := hL'.commitQC cv hc
      obtain ⟨by', hby, hhy⟩ := hmono hI'.1.1.1 hPc hPCc (hL'.decided.1 y hy).1 hvy hbc
      have hth2 := targetH_of hy hby
      have hc2lt : c2T t node'.first.second < c2T t node.first.second := by
        unfold c2T
        rw [hth2, if_pos hlt, if_neg (by omega)]
        omega
      exact lt4_1 hc2lt
    ·
      left
      exact decidedCovers_of hd hbd (by omega)

theorem fetch_core (x : NodeID) (t : Nat) {node node' : Node}
    (hI : InvarLive wf pcall0 crypto codec st)
    (hI' : InvarLive wf pcall0 crypto codec (nextState wf pcall0 crypto codec st tr qy))
    (hq : StepQueryValid pcall0 crypto codec st tr qy) (hs : st.stable = true)
    (hn : HonestNode st.nodes x node)
    (hn' : HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes x node')
    (hcov : CoveredAt (hK t) st x x) (hnf : ¬ FetchedAt st x t)
    (ho : FetchOpenL wf pcall0 crypto codec st tr qy holderOf hr x node node') :
    FetchedAt (nextState wf pcall0 crypto codec st tr qy) x t ∨
    Lt4 (fetchKey hr (nextState wf pcall0 crypto codec st tr qy) x t) (fetchKey hr st x t) ∨
    (fetchKey hr (nextState wf pcall0 crypto codec st tr qy) x t = fetchKey hr st x t ∧
      fetchTaskL holderOf idle (nextState wf pcall0 crypto codec st tr qy) x =
        fetchTaskL holderOf idle st x ∧
      ¬ ChildFair wf pcall0 crypto codec st tr qy (fetchTaskL holderOf idle st x)) := by
  obtain ⟨n0, hn0, hc0⟩ := hcov
  have e := HonestNode.unique hn0 hn
  rw [e] at hc0
  have hnd : ¬ DecidedCovers node.first.second t := fun h => hnf ⟨node, hn, h⟩
  unfold fetchTaskL
  rw [fetchKey_of hn, fetchKey_of hn', ctaskFetchT_of hn, ctaskFetchT_of hn']
  rcases fetch_coreN wf pcall0 crypto codec st tr qy holderOf idle hr x t hI hI' hq hs hn hn'
      hc0 hnd ho with h | h | h
  · exact Or.inl ⟨node', hn', h⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

end Steps

end PhaseLearnFetch

end HotStuffLogServiceRestriction
