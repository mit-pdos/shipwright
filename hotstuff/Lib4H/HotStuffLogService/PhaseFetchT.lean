import Lib4H.HotStuffLogService.LiveGlue
import Lib4H.HotStuffLogService.IndepFacts3
import Lib4H.HotStuffLogService.CoverFacts
import Lib4H.HotStuffLogService.InvarChain
import Lib4H.ChainState.Retarget

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace PhaseFetchT

open LiveRef LiveGlue
open Measure PhaseRunsFetch PhaseRunsFetch2 JoinFacts StoreFacts

variable {M CS P1 P2 Nonce : Type}

theorem retargetOnce_commitQC (n : AbstractChainState.Node) :
    (AbstractChainState.retargetOnce n).commitQC = n.commitQC := by
  unfold AbstractChainState.retargetOnce; split <;> rfl

theorem retarget_moved_commit (n : AbstractChainState.Node)
    (hm : (AbstractChainState.retarget n).target ≠ n.target) :
    AbstractChainState.QCLe (AbstractChainState.retarget n).commitQC
      (AbstractChainState.retarget n).target := by
  unfold AbstractChainState.retarget at *
  by_cases h1 : AbstractChainState.missing n = none
  · have ht : (AbstractChainState.retargetOnce n).target =
        AbstractChainState.higherQC n.target n.commitQC := by
      unfold AbstractChainState.retargetOnce; rw [h1]
    rw [retargetOnce_commitQC, retargetOnce_commitQC]
    have h2 := AbstractChainState.higherQC_ge_new n.target n.commitQC
    rw [← ht] at h2
    exact h2.trans (AbstractChainState.retargetOnce_target_le _)
  · rw [AbstractChainState.retargetOnce_some h1, AbstractChainState.retargetOnce_some h1] at hm
    exact absurd rfl hm

theorem nextNodeLocal_moved_commit {Private : Type} (pcall : AbstractChainState.PrivateCall)
    (crypto : Cryptosystem Nonce) (st : AbstractChainState.State Private)
    (tr : AbstractChainState.Transition Private Nonce) (node : AbstractChainState.Node)
    (hm : (AbstractChainState.nextNodeLocal pcall crypto st tr node).target ≠ node.target) :
    AbstractChainState.QCLe (AbstractChainState.nextNodeLocal pcall crypto st tr node).commitQC
      (AbstractChainState.nextNodeLocal pcall crypto st tr node).target := by
  rcases AbstractChainState.nextNodeLocal_shape pcall crypto st tr node with
    e | ⟨X, ⟨ht, _⟩, hs, -⟩
  · rw [e] at hm; exact absurd rfl hm
  · rw [hs.commitQC, hs.target]
    rw [hs.target, ← ht] at hm
    exact retarget_moved_commit X hm

theorem nextNode_moved {Private : Type} {P PL PC : AbstractChainState.QC → Prop}
    (pcall : AbstractChainState.PrivateCall)
    (crypto : Cryptosystem Nonce) (st : AbstractChainState.State Private)
    (tr : AbstractChainState.Transition Private Nonce) (id : NodeID)
    (node : AbstractChainState.Node) (hn : AbstractChainState.Inv P PL PC node) :
    (AbstractChainState.nextNode pcall crypto st tr id node).target ≠ node.target →
    AbstractChainState.QCLe node.target
        (AbstractChainState.nextNode pcall crypto st tr id node).decidedQC ∧
      AbstractChainState.QCLe (AbstractChainState.nextNode pcall crypto st tr id node).commitQC
        (AbstractChainState.nextNode pcall crypto st tr id node).target := by
  unfold AbstractChainState.nextNode
  split
  · split
    · intro hm
      exact ⟨AbstractChainState.nextNodeLocal_target_moved pcall crypto st tr node hn hm,
        nextNodeLocal_moved_commit pcall crypto st tr node hm⟩
    · intro hm; exact absurd rfl hm
  · intro hm; exact absurd rfl hm

theorem hmono {pc : AbstractChain.PrivateCall P1} {ex : AbstractChain.ExtraState P1}
    (hs : ChainSafe ex) {cv cv' : AbstractChainState.QC} (hP : CertP pc ex cv)
    (hPC : CertPC ex cv) (hP' : CertP pc ex cv') (hle : cv.1.view ≤ cv'.1.view)
    {b : HotStuffBlock.Block} (hb : HotStuffBlock.blockOfValue cv.2 = some b) :
    ∃ b', HotStuffBlock.blockOfValue cv'.2 = some b' ∧ b.height ≤ b'.height := by
  obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 hP'.2.1
  exact ⟨b', hb', CoverFacts.commitHeight_mono_at hs hPC (hP.2.2.trans hb)
    (hP'.2.2.trans hb') hle⟩

def decidedH (cs : CsNode) : Option Nat :=
  cs.decidedQC.bind fun q => (HotStuffBlock.blockOfValue q.2).map (·.height)

def DecidedCovers (cs : CsNode) (h : Nat) : Prop :=
  ∃ dh, decidedH cs = some dh ∧ h ≤ dh

theorem decidedCovers_of {cs : CsNode} {y : AbstractChainState.QC} {b : HotStuffBlock.Block}
    {h : Nat} (hy : cs.decidedQC = some y) (hb : HotStuffBlock.blockOfValue y.2 = some b)
    (hle : h ≤ b.height) : DecidedCovers cs h :=
  ⟨b.height, by simp [decidedH, hy, hb], hle⟩

theorem covered_cert {cs : CsNode} {h : Nat} (hc : Covered cs h) :
    ∃ cv b, cs.commitQC = some cv ∧ HotStuffBlock.blockOfValue cv.2 = some b ∧
      h ≤ b.height := by
  obtain ⟨ch, hch, hle⟩ := hc
  unfold commitHeight at hch
  cases hq : cs.commitQC with
  | none => rw [hq] at hch; simp at hch
  | some cv =>
    cases hb : HotStuffBlock.blockOfValue cv.2 with
    | none => rw [hq] at hch; simp [hb] at hch
    | some b =>
      rw [hq] at hch; simp [hb] at hch
      exact ⟨cv, b, rfl, hb, hch ▸ hle⟩

theorem targetH_of {cs : CsNode} {y : AbstractChainState.QC} {b : HotStuffBlock.Block}
    (hy : cs.target = some y) (hb : HotStuffBlock.blockOfValue y.2 = some b) :
    targetH cs = b.height := by
  simp [targetH, hy, hb]

noncomputable def c2T (h : Nat) (cs : CsNode) : Nat := if targetH cs < h then 1 else 0

noncomputable def hrT (hr : State P1 P2 → NodeID → View → Nat × Nat) (st : State P1 P2)
    (h : NodeID) (cs : CsNode) : Nat × Nat :=
  match AbstractChainState.missing cs with
  | none => (0, 0)
  | some v => hr st h v

noncomputable def keyAtT (h0 : State P1 P2 → NodeID → NodeID → Nat)
    (hr : State P1 P2 → NodeID → View → Nat × Nat) (st : State P1 P2)
    (h src : NodeID) (cnt : ProtocolDefinitions.Counter) (node : Node) : LsPrefix :=
  mk8 (Task.aComp st h src cnt) 1 (c2T (h0 st h src) node.first.second)
    (gapCountV st.extra.first.first node.first.second (targetH node.first.second))
    (hrT hr st h node.first.second).1 (hrT hr st h node.first.second).2 0 0

noncomputable def ctaskAtT (holderOf : State P1 P2 → NodeID → View → NodeID)
    (idle : ProofBuilder.AbstractTask Task) (st : State P1 P2) (h : NodeID)
    (node : Node) : ProofBuilder.AbstractTask Task :=
  match AbstractChainState.missing node.first.second with
  | none => idle
  | some v => .extraF (.first (.second
      (AbstractChainState.Task.fetchF h (holderOf st h v) v)))

noncomputable def keyFetchT (h0 : State P1 P2 → NodeID → NodeID → Nat)
    (hr : State P1 P2 → NodeID → View → Nat × Nat) (st : State P1 P2)
    (h src : NodeID) (cnt : ProtocolDefinitions.Counter) : LsPrefix :=
  match st.nodes[h]? with
  | some (some node) => keyAtT h0 hr st h src cnt node
  | _ => mk8 0 0 0 0 0 0 0 0

noncomputable def ctaskFetchT (holderOf : State P1 P2 → NodeID → View → NodeID)
    (idle : ProofBuilder.AbstractTask Task) (st : State P1 P2) (h : NodeID) :
    ProofBuilder.AbstractTask Task :=
  match st.nodes[h]? with
  | some (some node) => ctaskAtT holderOf idle st h node
  | _ => idle

theorem keyFetchT_of {h0 : State P1 P2 → NodeID → NodeID → Nat}
    {hr : State P1 P2 → NodeID → View → Nat × Nat} {st : State P1 P2} {h : NodeID}
    {node : Node} (hn : HonestNode st.nodes h node) (src : NodeID) (cnt : ProtocolDefinitions.Counter) :
    keyFetchT h0 hr st h src cnt = keyAtT h0 hr st h src cnt node := by
  have e : st.nodes[h]? = some (some node) := hn
  simp only [keyFetchT, e]

theorem ctaskFetchT_of {holderOf : State P1 P2 → NodeID → View → NodeID}
    {idle : ProofBuilder.AbstractTask Task} {st : State P1 P2} {h : NodeID}
    {node : Node} (hn : HonestNode st.nodes h node) :
    ctaskFetchT holderOf idle st h = ctaskAtT holderOf idle st h node := by
  have e : st.nodes[h]? = some (some node) := hn
  simp only [ctaskFetchT, e]

section Steps

variable (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
  (params : List (Option ImplParameters)) (crypto : Cryptosystem Nonce)
  (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
  (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
  (qy : Option Query)
  (h0 : State P1 P2 → NodeID → NodeID → Nat)
  (holderOf : State P1 P2 → NodeID → View → NodeID)
  (idle : ProofBuilder.AbstractTask Task)
  (hr : State P1 P2 → NodeID → View → Nat × Nat)

theorem missing_some_of_phase (hI : InvarLive wf pcall0 crypto codec st) {src : NodeID}
    {node : Node} (hn : HonestNode st.nodes src node) {h : Nat}
    (hcov : Covered node.first.second h) (hnd : ¬ DecidedCovers node.first.second h)
    (hro : AbstractChainState.RetargetOk node.first.second) :
    ∃ v, AbstractChainState.missing node.first.second = some v := by
  cases hm : AbstractChainState.missing node.first.second with
  | some v => exact ⟨v, rfl⟩
  | none =>
    exfalso; apply hnd
    obtain ⟨hdt, hct⟩ := hro hm
    obtain ⟨cv, b, hc, hb, hle⟩ := covered_cert hcov
    have hL := (hI.1.1.2.2.2 src node hn).1.2
    obtain ⟨hP, -, hPC⟩ := hL.commitQC cv hc
    obtain ⟨y, hy, hvle⟩ := hct cv hc
    obtain ⟨hP', -, -⟩ := hL.decided.1 y hy
    obtain ⟨b', hb', hhb⟩ := hmono hI.1.1.1 hP hPC hP' hvle hb
    exact decidedCovers_of (hdt.trans hy) hb' (Nat.le_trans hle hhb)

theorem gapT_le (hinv : Invar wf pcall0 crypto codec st)
    {src : NodeID} {node node' : Node} (hn : HonestNode st.nodes src node)
    (hn' : HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes src node') (h : Nat) :
    gapCountV (nextState wf pcall0 crypto codec st tr qy).extra.first.first
        node'.first.second h ≤ gapCountV st.extra.first.first node.first.second h := by
  have hfm : node.first.second.frontier ≤ node'.first.second.frontier := by
    rw [(node_join wf pcall0 crypto codec st tr qy hn hn').1]
    exact (nextNode_frontier _ crypto _ _ _ _).1
  unfold gapCountV
  exact PhaseViews.countP_le_of_imp _ _ _ (gapPV_imp hfm
    (storeKeptV_next wf pcall0 crypto codec st tr qy hinv hn hn')
    (decidedView_next wf pcall0 crypto codec st tr qy))

theorem gapT_lt_of_stored (hinv : Invar wf pcall0 crypto codec st)
    {src : NodeID} {node node' : Node} (hn : HonestNode st.nodes src node)
    (hn' : HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes src node')
    (hu : DecidedViewUnique st.extra.first.first) {v : View}
    (hv : AbstractChainState.missing node.first.second = some v)
    (hsv : (node'.first.second.store.get? v).isSome = true) :
    gapCountV (nextState wf pcall0 crypto codec st tr qy).extra.first.first
        node'.first.second (targetH node.first.second) <
      gapCountV st.extra.first.first node.first.second (targetH node.first.second) := by
  have hfm : node.first.second.frontier ≤ node'.first.second.frontier := by
    rw [(node_join wf pcall0 crypto codec st tr qy hn hn').1]
    exact (nextNode_frontier _ crypto _ _ _ _).1
  have hdv := decidedView_next wf pcall0 crypto codec st tr qy
  obtain ⟨n, hn1, hfn, hdn, hnone⟩ := fetchedDecidedView_of hinv hn v hv
  unfold gapCountV
  refine PhaseViews.countP_lt_of_imp _ _ _ (gapPV_imp hfm
    (storeKeptV_next wf pcall0 crypto codec st tr qy hinv hn hn') hdv)
    (x := n) (List.mem_range.mpr (Nat.lt_succ_of_le hn1)) ?_ ?_
  · unfold gapPV
    simp only [decide_eq_true_eq]
    refine ⟨hfn, fun ⟨u, hu1, hu2⟩ => ?_⟩
    rw [hu _ _ _ hu1 hdn, hnone] at hu2
    simp at hu2
  · unfold gapPV
    simp only [decide_eq_false_iff_not, not_and, not_not]
    intro _
    exact ⟨v, hdv _ _ hdn, hsv⟩

theorem stored_of_fair {src holder : NodeID} {v : View} {node node' : Node}
    (hn : HonestNode st.nodes src node)
    (hn' : HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes src node')
    (hen : AbstractChainState.FetchEnabled (csSt st)
      (JoinStep.csTr wf crypto codec st tr qy) src holder v)
    (hfair : AbstractChainState.Fair (csPC pcall0 codec) crypto (.fetchF src holder v)
      (csSt st) (JoinStep.csTr wf crypto codec st tr qy)) :
    (node'.first.second.store.get? v).isSome = true := by
  have hcs := (node_join wf pcall0 crypto codec st tr qy hn hn').1
  rw [nextNode_fetch _ crypto hen hfair] at hcs
  rw [hcs]; exact fetch_stores_view _ crypto hen hfair _

structure FetchTOpen (h src : NodeID) (node node' : Node) : Prop where
  h0Kept : Measure.expectedAt (nextState wf pcall0 crypto codec st tr qy) h src =
      Measure.expectedAt st h src →
    h0 (nextState wf pcall0 crypto codec st tr qy) h src = h0 st h src
  viewUnique : DecidedViewUnique st.extra.first.first
  fetchEnabled : ∀ v, AbstractChainState.missing node.first.second = some v →
    st.stable = true →
    AbstractChainState.FetchEnabled (csSt st) (JoinStep.csTr wf crypto codec st tr qy)
      h (holderOf st h v) v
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
    (hr (nextState wf pcall0 crypto codec st tr qy) h v).1 < (hr st h v).1 ∨
    ((hr (nextState wf pcall0 crypto codec st tr qy) h v).1 = (hr st h v).1 ∧
      (hr (nextState wf pcall0 crypto codec st tr qy) h v).2 < (hr st h v).2) ∨
    (hr (nextState wf pcall0 crypto codec st tr qy) h v = hr st h v ∧
      holderOf (nextState wf pcall0 crypto codec st tr qy) h v = holderOf st h v)

theorem step_fetchT (h src : NodeID) (cnt : ProtocolDefinitions.Counter)
    (hcnt : Task.frontierOf st h src ≤ cnt) {node node' : Node}
    (hI : InvarLive wf pcall0 crypto codec st)
    (hI' : InvarLive wf pcall0 crypto codec (nextState wf pcall0 crypto codec st tr qy))
    (hq : StepQueryValid pcall0 crypto codec st tr qy)
    (hn : HonestNode st.nodes h node)
    (hn' : HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes h node')
    (hcov : Covered node.first.second (h0 st h src))
    (hnd : ¬ DecidedCovers node.first.second (h0 st h src))
    (ho : FetchTOpen wf pcall0 crypto codec st tr qy h0 holderOf hr h src node node') :
    AbsFair wf pcall0 params crypto codec (.advanceF h src) st tr qy ∨
    DecidedCovers node'.first.second (h0 (nextState wf pcall0 crypto codec st tr qy) h src) ∨
    lsLess (keyFetchT h0 hr (nextState wf pcall0 crypto codec st tr qy) h src cnt)
      (keyFetchT h0 hr st h src cnt) ∨
    (keyFetchT h0 hr (nextState wf pcall0 crypto codec st tr qy) h src cnt =
        keyFetchT h0 hr st h src cnt ∧
      ctaskFetchT holderOf idle (nextState wf pcall0 crypto codec st tr qy) h =
        ctaskFetchT holderOf idle st h ∧
      ¬ ChildFair wf pcall0 crypto codec st tr qy (ctaskFetchT holderOf idle st h)) := by
  obtain ⟨v, hv⟩ := missing_some_of_phase wf pcall0 crypto codec st hI hn hcov hnd ho.retargetOk
  by_cases hs : st.stable = false
  · exact Or.inl (absFair_of_not_stable wf pcall0 params crypto codec _ st tr qy hs)
  have hs' : st.stable = true := by simpa using hs
  by_cases hA : Task.aComp st h src cnt = 0
  · exact Or.inl (absFair_of_aComp_zero wf pcall0 params crypto codec h src cnt st tr qy
      hcnt hA)
  right
  rw [keyFetchT_of hn src, keyFetchT_of hn' src, ctaskFetchT_of hn, ctaskFetchT_of hn']
  have hm := expectedAt_mono wf pcall0 crypto codec st tr qy h src
  have hA1 := aComp_honest hn src cnt
  have hA2 := aComp_honest hn' src cnt
  by_cases hE : Measure.expectedAt (nextState wf pcall0 crypto codec st tr qy) h src =
      Measure.expectedAt st h src
  swap
  · right; left
    apply lex_lt_at0
    show Task.aComp (nextState wf pcall0 crypto codec st tr qy) h src cnt < Task.aComp st h src cnt
    omega
  have hAe : Task.aComp (nextState wf pcall0 crypto codec st tr qy) h src cnt =
      Task.aComp st h src cnt := by rw [hA1, hA2, hE]
  have hh := ho.h0Kept hE
  have hj := (node_join wf pcall0 crypto codec st tr qy hn hn').1
  have hInv := (hI.1.1.2.2.2 h node hn).1
  have hL := hInv.2
  have hL' := (hI'.1.1.2.2.2 h node' hn').1.2
  have hg := InvarChain.chainGrows_next wf pcall0 crypto codec st tr qy
  obtain ⟨t, b, ht, hb⟩ : ∃ t b, node.first.second.target = some t ∧
      HotStuffBlock.blockOfValue t.2 = some b := by
    cases ht : node.first.second.target with
    | none => simp [AbstractChainState.missing, ht] at hv
    | some t =>
      obtain ⟨c, val⟩ := t
      cases hb : HotStuffBlock.blockOfValue val with
      | none => simp [AbstractChainState.missing, ht, hb] at hv
      | some b => exact ⟨(c, val), b, rfl, hb⟩
  have hth := targetH_of ht hb
  unfold keyAtT
  by_cases htc : node'.first.second.target = node.first.second.target
  ·
    have hth' : targetH node'.first.second = targetH node.first.second := by
      unfold targetH; rw [htc]
    have hc2 : c2T (h0 (nextState wf pcall0 crypto codec st tr qy) h src) node'.first.second =
        c2T (h0 st h src) node.first.second := by unfold c2T; rw [hh, hth']
    rw [hth', hc2]
    have hle := gapT_le wf pcall0 crypto codec st tr qy hI.1.1 hn hn' (targetH node.first.second)
    by_cases hsv : (node'.first.second.store.get? v).isSome = true
    · right; left
      exact lex_lt_at3 hAe rfl rfl
        (gapT_lt_of_stored wf pcall0 crypto codec st tr qy hI.1.1 hn hn' ho.viewUnique hv hsv)
    · by_cases hv' : AbstractChainState.missing node'.first.second = some v
      swap
      · rcases ho.missingMoved v hv htc hv' with hst | hlt
        · exact absurd hst hsv
        · right; left
          exact lex_lt_at3 hAe rfl rfl hlt
      rcases Nat.lt_or_ge (gapCountV (nextState wf pcall0 crypto codec st tr qy).extra.first.first
          node'.first.second (targetH node.first.second))
          (gapCountV st.extra.first.first node.first.second (targetH node.first.second)) with
        hlt | hge
      · right; left
        exact lex_lt_at3 hAe rfl rfl hlt
      · have hc3 := Nat.le_antisymm hle hge
        have e1 : hrT hr (nextState wf pcall0 crypto codec st tr qy) h node'.first.second =
            hr (nextState wf pcall0 crypto codec st tr qy) h v := by simp only [hrT, hv']
        have e0 : hrT hr st h node.first.second = hr st h v := by simp only [hrT, hv]
        rcases ho.holderStable v hv hv' with hr1 | ⟨hr1e, hr1⟩ | ⟨hr1, hr2⟩
        · right; left
          have h4 : (hrT hr (nextState wf pcall0 crypto codec st tr qy) h node'.first.second).1 <
              (hrT hr st h node.first.second).1 := by rw [e1, e0]; exact hr1
          exact lex_lt_at4 hAe rfl rfl hc3 h4
        · right; left
          have h4 : (hrT hr (nextState wf pcall0 crypto codec st tr qy) h node'.first.second).1 =
              (hrT hr st h node.first.second).1 := by rw [e1, e0]; exact hr1e
          have h5 : (hrT hr (nextState wf pcall0 crypto codec st tr qy) h node'.first.second).2 <
              (hrT hr st h node.first.second).2 := by rw [e1, e0]; exact hr1
          exact lex_lt_at5 hAe rfl rfl hc3 h4 h5
        right; right
        refine ⟨?_, ?_, ?_⟩
        · simp only [hrT, hv, hv', hr1, hAe, hc3]
        · simp only [ctaskAtT, hv, hv', hr2]
        · simp only [ctaskAtT, hv]
          intro hf
          exact hsv (stored_of_fair wf pcall0 crypto codec st tr qy hn hn'
            (ho.fetchEnabled v hv hs') hf)
  ·
    obtain ⟨hdle, hcle⟩ := nextNode_moved (csPC pcall0 codec) crypto (csSt st)
      (JoinStep.csTr wf crypto codec st tr qy) h node.first.second hInv
      (by rw [← hj]; exact htc)
    rw [← hj] at hdle hcle
    obtain ⟨d, hd, hvd⟩ := hdle t ht
    have hPt := hL.decided.1 t ht
    have hPd := hL'.decided.2.1 d hd
    obtain ⟨bd, hbd, hhd⟩ := hmono hI'.1.1.1 (InvarChain.certP_mono hg hPt.1)
      (InvarChain.certPC_mono hg hPt.2.2) hPd.1 hvd hb
    by_cases hlt : targetH node.first.second < h0 st h src
    ·
      right; left
      obtain ⟨node'', hn'', hcov''⟩ := IndepFacts.commitKept_of wf pcall0 crypto codec st tr qy
        h hI hq node (h0 st h src) hn hcov
      have e := HonestNode.unique hn'' hn'
      rw [e] at hcov''
      obtain ⟨cv, bc, hc, hbc, hle⟩ := covered_cert hcov''
      obtain ⟨y, hy, hvy⟩ := hcle cv hc
      obtain ⟨hPc, -, hPCc⟩ := hL'.commitQC cv hc
      obtain ⟨by', hby, hhy⟩ := hmono hI'.1.1.1 hPc hPCc (hL'.decided.1 y hy).1 hvy hbc
      have hth2 := targetH_of hy hby
      have hc2lt : c2T (h0 (nextState wf pcall0 crypto codec st tr qy) h src) node'.first.second <
          c2T (h0 st h src) node.first.second := by
        unfold c2T
        rw [hh, hth2, if_pos hlt, if_neg (by omega)]
        omega
      exact lex_lt_at2 hAe rfl hc2lt
    ·
      left
      rw [hh]
      exact decidedCovers_of hd hbd (by omega)

end Steps

end PhaseFetchT

end HotStuffLogServiceRestriction
