import Lib4H.HotStuffLogService.PhaseFetchT
import Lib4H.HotStuffLogService.PendingKept
import Lib4H.HotStuffLogService.RunExec

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace PhaseDecide

open LiveRef LiveGlue
open Measure PhaseRunsFetch PhaseRunsFetch2 JoinFacts StoreFacts PhaseFetchT PhaseCover

variable {M CS P1 P2 Nonce : Type}

def InDecide (h0 : State P1 P2 → NodeID → NodeID → Nat) (st : State P1 P2) (h src : NodeID) :
    Prop :=
  ∃ node, HonestNode st.nodes h node ∧ DecidedCovers node.first.second (h0 st h src)

def PendingSelf (st : State P1 P2) (h : NodeID) (t : Nat) : Prop :=
  ∃ c, (csSt st).extra.commitreach (h, c) = some t

noncomputable def selfC3 (st : State P1 P2) (h : NodeID) : Nat :=
  if ∃ t, PendingSelf st h t then 0 else 1

noncomputable def selfC4 (st : State P1 P2) (h : NodeID) : Nat :=
  if hx : ∃ t, PendingSelf st h t then Nat.find hx + 1 - timeN st else 0

noncomputable def keyAtD (h0 : State P1 P2 → NodeID → NodeID → Nat) (st : State P1 P2)
    (h src : NodeID) (cnt : ProtocolDefinitions.Counter) (node : Node) : LsPrefix :=
  mk8 (Task.aComp st h src cnt) 0 (h0 st h src + 1 - node.first.second.frontier)
    (selfC3 st h) (selfC4 st h) 0 0 0

noncomputable def keyDecide (h0 : State P1 P2 → NodeID → NodeID → Nat) (st : State P1 P2)
    (h src : NodeID) (cnt : ProtocolDefinitions.Counter) : LsPrefix :=
  match st.nodes[h]? with
  | some (some node) => keyAtD h0 st h src cnt node
  | _ => mk8 0 0 0 0 0 0 0 0

noncomputable def ctaskDecide (st : State P1 P2) (h : NodeID) :
    ProofBuilder.AbstractTask Task :=
  if ∃ t, PendingSelf st h t then .tickF
  else .extraF (.first (.second (AbstractChainState.Task.learnF h h)))

theorem keyDecide_of {h0 : State P1 P2 → NodeID → NodeID → Nat} {st : State P1 P2}
    {h : NodeID} {node : Node} (hn : HonestNode st.nodes h node) (src : NodeID)
    (cnt : ProtocolDefinitions.Counter) :
    keyDecide h0 st h src cnt = keyAtD h0 st h src cnt node := by
  have h : st.nodes[h]? = some (some node) := hn
  simp only [keyDecide, h]

variable (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
  (params : List (Option ImplParameters)) (crypto : Cryptosystem Nonce)
  (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
  (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce (ExtraTransition P1 P2))
  (qy : Option Query) (h0 : State P1 P2 → NodeID → NodeID → Nat)

theorem selfTick (h : NodeID) (t : Nat) (hp : PendingSelf st h t)
    (hf : ChildFair wf pcall0 crypto codec st tr qy .tickF) (hs : st.stable = true) :
    timeN (nextState wf pcall0 crypto codec st tr qy) = timeN st + 1 ∧ timeN st ≤ t ∧
      PendingSelf (nextState wf pcall0 crypto codec st tr qy) h t := by
  have hT := CoverFacts3.tick_time wf pcall0 crypto codec st tr qy hf
  have hR := CoverFacts3.global_commitreach wf pcall0 crypto codec st tr qy _
    (CoverFacts3.tick_base wf pcall0 crypto codec st tr qy hf)
  have hok := CoverFacts2.csTickOk_of_fair wf pcall0 crypto codec st tr qy hf
  obtain ⟨c, hc⟩ := hp
  exact ⟨hT, (hok hs).2.2.2 _ _ hc, c, by rw [hR]; exact hc⟩

theorem selfKept (h : NodeID) {node : Node} (hn : HonestNode st.nodes h node) (t : Nat)
    (hp : PendingSelf st h t) :
    (∃ t', t' ≤ t ∧ PendingSelf (nextState wf pcall0 crypto codec st tr qy) h t') ∨
      EdgeMsgAt tr.base h := by
  obtain ⟨c, hr⟩ := hp
  rcases PendingKept.reach_step (csPC pcall0 codec) crypto (csSt st)
      (JoinStep.csTr wf crypto codec st tr qy) h c ⟨_, CoverFacts.honest_cs_fwd hn⟩ hr with
    ⟨t', hle, hr'⟩ | ⟨ctx, l, msg, x, hb, he, -⟩
  · refine Or.inl ⟨t', hle, c, ?_⟩
    rw [LearnArms.cs_extra_eq wf pcall0 crypto codec st tr qy]; exact hr'
  · right
    apply edgeMsg_of_messageAt_cs wf crypto codec st tr qy
    rw [hb] at he
    cases l with
    | message cr s m o => exact ⟨ctx, cr, s, m, o, hb⟩
    | _ => simp [EnumeratedNetwork.transitionEvent] at he

theorem selfArms (h : NodeID) {node : Node} (hn : HonestNode st.nodes h node)
    {cv : AbstractChainState.QC} (hcv : node.first.second.commitQC = some cv)
    (hs : st.stable = true)
    (hf : ChildFair wf pcall0 crypto codec st tr qy (.extraF (.first (.second
      (AbstractChainState.Task.learnF h h))))) :
    ∃ t, PendingSelf (nextState wf pcall0 crypto codec st tr qy) h t := by
  have hn' := CoverFacts.honest_cs_fwd hn
  have hLE : AbstractChainState.LearnEnabled (csSt st) (JoinStep.csTr wf crypto codec st tr qy)
      h h cv := ⟨node.first.second, node.first.second, hn', hn', hcv, hs⟩
  obtain ⟨c, hsc, -⟩ := ((childFair_cs wf pcall0 crypto codec st tr qy _).1 hf) cv hLE
  obtain ⟨t, ht⟩ := LearnArms.arms_of_sends (csPC pcall0 codec) crypto (csSt st) _ h c
    ⟨_, hn'⟩ (LearnArms2.sendsHonest_of wf crypto codec st tr qy _ hsc) hs hsc
  exact ⟨t, c, by rw [LearnArms.cs_extra_eq]; exact ht⟩

theorem msg_frontier (h : NodeID) {node node' : Node} (hn : HonestNode st.nodes h node)
    (hn' : HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes h node')
    (hm : EdgeMsgAt tr.base h)
    (hrun : NotRunNotMsg (JoinStep.csTr wf crypto codec st tr qy) tr.base h)
    (hdec : ∀ ctx l, (JoinStep.csTr wf crypto codec st tr qy).base = .local_ h ctx l →
      (∀ t, l ≠ .timeout t) → ctx.runs () = true →
      (AbstractChainState.nowDecided node.first.second
        (EnumeratedNetwork.transitionEvent crypto (JoinStep.csTr wf crypto codec st tr qy).base)
        (ctx.committed ())).isSome = true) :
    node'.first.second.frontier = node.first.second.frontier + 1 := by
  obtain ⟨ctx, l, hb, hl⟩ := actsAt_cs_of_edgeMsg wf crypto codec st tr qy hm
  have hr : ctx.runs () = true := by
    by_contra h; exact hrun ctx l hb h hm
  have hq := hdec ctx l hb hl hr
  rw [(node_join wf pcall0 crypto codec st tr qy hn hn').1]
  unfold AbstractChainState.nextNode
  rw [hb]; simp only [ite_true]
  rw [AbstractChainState.nextNodeLocal_frontier (csPC pcall0 codec) crypto (csSt st)
    (JoinStep.csTr wf crypto codec st tr qy) node.first.second h ctx l hb]
  simp [hr, hq]

theorem pastKey_of (value : ViewProof → ProtocolDefinitions.Value) (size : NodeID)
    (hinv : Invar wf pcall0 crypto codec st) (hqv : LogFacts.QV pcall0 crypto codec st tr qy)
    (hcov : LedgerCover.LedgerCovers st)
    (hc' : ExecKey.ExpectedCanon value wf size (nextState wf pcall0 crypto codec st tr qy))
    {h src : NodeID} {node node' : Node} (hn : HonestNode st.nodes h node)
    (hn' : HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes h node')
    (hx' : ExecKey.ExecAt wf size
      (ExecKey.decLog value (MeasureV3.Ex (nextState wf pcall0 crypto codec st tr qy)))
      (h0 (nextState wf pcall0 crypto codec st tr qy) h src)
      (Measure.nextKey (nextState wf pcall0 crypto codec st tr qy) h src))
    (hm : EdgeMsgAt tr.base h) :
    node'.first.second.frontier ≤ h0 (nextState wf pcall0 crypto codec st tr qy) h src := by
  by_contra hlt
  exact RunExec.msg_past_key_false wf pcall0 crypto codec st tr qy value size hinv hqv hcov hc'
    hn hn' hm hx' (by omega)

theorem commitSome_of (hI : InvarLive wf pcall0 crypto codec st) {h : NodeID} {node : Node}
    (hn : HonestNode st.nodes h node) {ht : Nat} (hdc : DecidedCovers node.first.second ht) :
    node.first.second.commitQC.isSome = true := by
  have hL := (hI.1.1.2.2.2 h node hn).1.2
  obtain ⟨dh, hd, -⟩ := hdc
  obtain ⟨y, hy⟩ : ∃ y, node.first.second.decidedQC = some y := by
    unfold decidedH at hd
    cases h' : node.first.second.decidedQC with
    | none => rw [h'] at hd; simp at hd
    | some y => exact ⟨y, rfl⟩
  obtain ⟨t, ht, -⟩ := hL.decided.2.2.1 y hy
  obtain ⟨c, hc, -⟩ := hL.decided.2.2.2 t ht
  simp [hc]

theorem decidedSome_of {cs : CsNode} {ht : Nat} (hdc : DecidedCovers cs ht) (hfh : cs.frontier ≤ ht)
    {T : AbstractChainState.Transition P1 Nonce} {h : NodeID} {ctx : ChainStateAPI.Context}
    {l : _} (hb : T.base = .local_ h ctx l) (hl : ∀ t, l ≠ .timeout t)
    (hW : AbstractChainState.DecidedComplete
        (AbstractChainState.applyOpt AbstractChainState.applyCommitted cs (ctx.committed ())) ∧
      AbstractChainState.StoreOk
        (AbstractChainState.applyOpt AbstractChainState.applyCommitted cs (ctx.committed ())).store ∧
      ∀ y cb, cs.decidedQC = some y → HotStuffBlock.blockOfValue y.2 = some cb →
        AbstractChainState.BlockOk (AbstractChainState.applyOpt AbstractChainState.applyCommitted
          cs (ctx.committed ())).store cb) :
    (AbstractChainState.nowDecided cs (EnumeratedNetwork.transitionEvent crypto T.base)
      (ctx.committed ())).isSome = true := by
  have key : AbstractChainState.nowDecided cs (EnumeratedNetwork.transitionEvent crypto T.base)
      (ctx.committed ()) = AbstractChainState.decidedAt
        (AbstractChainState.applyOpt AbstractChainState.applyCommitted cs (ctx.committed ())) := by
    rw [hb]
    cases l with
    | timeout t => exact absurd rfl (hl t)
    | _ => rfl
  rw [key]
  obtain ⟨dh, hd, hle⟩ := hdc
  obtain ⟨hdc', hso, hbo⟩ := hW
  unfold decidedH at hd
  cases hy : cs.decidedQC with
  | none => rw [hy] at hd; simp at hd
  | some y =>
    rcases y with ⟨c, val⟩
    cases hcb : HotStuffBlock.blockOfValue val with
    | none => rw [hy] at hd; simp [hcb] at hd
    | some cb =>
      rw [hy] at hd; simp [hcb] at hd
      have htd := AbstractChainState.applyOpt_td AbstractChainState.applyCommitted_td cs
        (ctx.committed ())
      refine AbstractChainState.decidedAt_some hdc' hso (htd.2.trans hy) hcb
        (hbo (c, val) cb hy hcb) ?_
      rw [AbstractChainState.applyCommitted_frontier]; omega

structure DecideOpen (h src : NodeID) (node node' : Node) : Prop where
  h0Kept : Measure.expectedAt (nextState wf pcall0 crypto codec st tr qy) h src =
      Measure.expectedAt st h src →
    h0 (nextState wf pcall0 crypto codec st tr qy) h src = h0 st h src
  pastKey : EdgeMsgAt tr.base h →
    Measure.expectedAt (nextState wf pcall0 crypto codec st tr qy) h src =
      Measure.expectedAt st h src →
    node'.first.second.frontier ≤ h0 (nextState wf pcall0 crypto codec st tr qy) h src
  msgRuns : NotRunNotMsg (JoinStep.csTr wf crypto codec st tr qy) tr.base h
  decidedSome : ∀ ctx l, (JoinStep.csTr wf crypto codec st tr qy).base = .local_ h ctx l →
    (∀ t, l ≠ .timeout t) → ctx.runs () = true →
    (AbstractChainState.nowDecided node.first.second
      (EnumeratedNetwork.transitionEvent crypto (JoinStep.csTr wf crypto codec st tr qy).base)
      (ctx.committed ())).isSome = true

theorem step_decide (h src : NodeID) (cnt : ProtocolDefinitions.Counter)
    (hcnt : Task.frontierOf st h src ≤ cnt) {node node' : Node}
    (hn : HonestNode st.nodes h node)
    (hn' : HonestNode (nextState wf pcall0 crypto codec st tr qy).nodes h node')
    (hI : InvarLive wf pcall0 crypto codec st)
    (hdc : DecidedCovers node.first.second (h0 st h src))
    (ho : DecideOpen wf pcall0 crypto codec st tr qy h0 h src node node') :
    AbsFair wf pcall0 params crypto codec (.advanceF h src) st tr qy ∨
    lsLess (keyDecide h0 (nextState wf pcall0 crypto codec st tr qy) h src cnt)
      (keyDecide h0 st h src cnt) ∨
    (keyDecide h0 (nextState wf pcall0 crypto codec st tr qy) h src cnt =
        keyDecide h0 st h src cnt ∧
      ctaskDecide (nextState wf pcall0 crypto codec st tr qy) h = ctaskDecide st h ∧
      ¬ ChildFair wf pcall0 crypto codec st tr qy (ctaskDecide st h)) := by
  by_cases hs : st.stable = false
  · exact Or.inl (absFair_of_not_stable wf pcall0 params crypto codec _ st tr qy hs)
  have hs' : st.stable = true := by simpa using hs
  by_cases hA : Task.aComp st h src cnt = 0
  · exact Or.inl (absFair_of_aComp_zero wf pcall0 params crypto codec h src cnt st tr qy
      hcnt hA)
  right
  rw [keyDecide_of hn src, keyDecide_of hn' src]
  have hm := expectedAt_mono wf pcall0 crypto codec st tr qy h src
  have hA1 := aComp_honest hn src cnt
  have hA2 := aComp_honest hn' src cnt
  by_cases hE : Measure.expectedAt (nextState wf pcall0 crypto codec st tr qy) h src =
      Measure.expectedAt st h src
  swap
  · left
    apply lex_lt_at0
    show Task.aComp (nextState wf pcall0 crypto codec st tr qy) h src cnt < Task.aComp st h src cnt
    omega
  have hAe : Task.aComp (nextState wf pcall0 crypto codec st tr qy) h src cnt =
      Task.aComp st h src cnt := by rw [hA1, hA2, hE]
  have hh := ho.h0Kept hE
  have hfm : node.first.second.frontier ≤ node'.first.second.frontier := by
    rw [(node_join wf pcall0 crypto codec st tr qy hn hn').1]
    exact (nextNode_frontier _ crypto _ _ _ _).1
  have hTm : timeN st ≤ timeN (nextState wf pcall0 crypto codec st tr qy) :=
    (CoverFacts.delayKept_next wf pcall0 crypto codec st tr qy).2
  by_cases hM : EdgeMsgAt tr.base h
  · left
    have hf1 := msg_frontier wf pcall0 crypto codec st tr qy h hn hn' hM ho.msgRuns
      ho.decidedSome
    have hpk := ho.pastKey hM hE
    rw [hh] at hpk
    unfold keyAtD; rw [lsLess_mk8, hAe, hh]; omega
  by_cases hp : ∃ t, PendingSelf st h t
  · obtain ⟨t', ht'le, hp'⟩ : ∃ t', t' ≤ Nat.find hp ∧
        PendingSelf (nextState wf pcall0 crypto codec st tr qy) h t' := by
      rcases selfKept wf pcall0 crypto codec st tr qy h hn _ (Nat.find_spec hp) with h | h
      · exact h
      · exact absurd h hM
    have hp2 : ∃ t, PendingSelf (nextState wf pcall0 crypto codec st tr qy) h t := ⟨t', hp'⟩
    have hle : Nat.find hp2 ≤ t' := Nat.find_min' hp2 hp'
    have e3 : selfC3 st h = 0 := by unfold selfC3; exact if_pos hp
    have e3' : selfC3 (nextState wf pcall0 crypto codec st tr qy) h = 0 := by
      unfold selfC3; exact if_pos hp2
    have e4 : selfC4 st h = Nat.find hp + 1 - timeN st := by unfold selfC4; rw [dif_pos hp]
    have e4' : selfC4 (nextState wf pcall0 crypto codec st tr qy) h =
        Nat.find hp2 + 1 - timeN (nextState wf pcall0 crypto codec st tr qy) := by
      unfold selfC4; rw [dif_pos hp2]
    have eT : ctaskDecide st h = .tickF := by unfold ctaskDecide; exact if_pos hp
    have eT' : ctaskDecide (nextState wf pcall0 crypto codec st tr qy) h = .tickF := by
      unfold ctaskDecide; exact if_pos hp2
    by_cases hlt : h0 st h src + 1 - node'.first.second.frontier <
        h0 st h src + 1 - node.first.second.frontier ∨
      Nat.find hp2 + 1 - timeN (nextState wf pcall0 crypto codec st tr qy) <
        Nat.find hp + 1 - timeN st
    · left; unfold keyAtD; rw [lsLess_mk8, e3, e3', e4, e4', hAe, hh]; omega
    · right
      have x2 : h0 st h src + 1 - node'.first.second.frontier =
          h0 st h src + 1 - node.first.second.frontier := by omega
      have x4 : Nat.find hp2 + 1 - timeN (nextState wf pcall0 crypto codec st tr qy) =
          Nat.find hp + 1 - timeN st := by omega
      refine ⟨?_, by rw [eT, eT'], ?_⟩
      · unfold keyAtD; rw [e3, e3', e4, e4', hAe, hh, x2, x4]
      · rw [eT]; intro hf
        obtain ⟨hT1, hle1, hp3⟩ := selfTick wf pcall0 crypto codec st tr qy h _
          (Nat.find_spec hp) hf hs'
        have := Nat.find_min' hp2 hp3
        omega
  · have e3 : selfC3 st h = 1 := by unfold selfC3; exact if_neg hp
    have e4 : selfC4 st h = 0 := by unfold selfC4; rw [dif_neg hp]
    have eT : ctaskDecide st h =
        .extraF (.first (.second (AbstractChainState.Task.learnF h h))) := by
      unfold ctaskDecide; exact if_neg hp
    by_cases hp2 : ∃ t, PendingSelf (nextState wf pcall0 crypto codec st tr qy) h t
    · left
      have e3' : selfC3 (nextState wf pcall0 crypto codec st tr qy) h = 0 := by
        unfold selfC3; exact if_pos hp2
      unfold keyAtD; rw [lsLess_mk8, e3, e3', hAe, hh]; omega
    have e3' : selfC3 (nextState wf pcall0 crypto codec st tr qy) h = 1 := by
      unfold selfC3; exact if_neg hp2
    have e4' : selfC4 (nextState wf pcall0 crypto codec st tr qy) h = 0 := by
      unfold selfC4; rw [dif_neg hp2]
    have eT' : ctaskDecide (nextState wf pcall0 crypto codec st tr qy) h =
        .extraF (.first (.second (AbstractChainState.Task.learnF h h))) := by
      unfold ctaskDecide; exact if_neg hp2
    by_cases hlt : h0 st h src + 1 - node'.first.second.frontier <
        h0 st h src + 1 - node.first.second.frontier
    · left; unfold keyAtD; rw [lsLess_mk8, e3, e3', e4, e4', hAe, hh]; omega
    · right
      have x2 : h0 st h src + 1 - node'.first.second.frontier =
          h0 st h src + 1 - node.first.second.frontier := by omega
      refine ⟨?_, by rw [eT, eT'], ?_⟩
      · unfold keyAtD; rw [e3, e3', e4, e4', hAe, hh, x2]
      · rw [eT]; intro hf
        obtain ⟨cv, hcv⟩ := Option.isSome_iff_exists.1
          (commitSome_of wf pcall0 crypto codec st hI hn hdc)
        exact hp2 (selfArms wf pcall0 crypto codec st tr qy h hn hcv hs' hf)

end PhaseDecide

end HotStuffLogServiceRestriction
