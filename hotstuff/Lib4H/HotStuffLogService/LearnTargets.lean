import Lib4H.HotStuffLogService.PhaseViewsX

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace LearnTargets

open LiveRef LiveGlue
open Measure MeasureV2 MeasureV3 AheadCount LiveCommitSend LiveCommitted LiveCommitHit
  LiveResolve LiveGap PhaseViews ViewsHyps ViewsResidue JoinFacts StoreFacts MeasureV4 LiveViews

variable {M CS P1 P2 Nonce : Type}

theorem sum_le_pw {α : Type} (f' f : α → Nat) :
    ∀ l : List α, (∀ i ∈ l, f' i ≤ f i) → (l.map f').sum ≤ (l.map f).sum
  | [], _ => by simp
  | a :: l, hle => by
    simp only [List.map_cons, List.sum_cons]
    have h1 := hle a (by simp)
    have h2 := sum_le_pw f' f l (fun i hi => hle i (by simp [hi]))
    omega

theorem sum_eq_pw {α : Type} (f' f : α → Nat) :
    ∀ l : List α, (∀ i ∈ l, f' i ≤ f i) → (l.map f').sum = (l.map f).sum →
      ∀ i ∈ l, f' i = f i
  | [], _, _, i, hi => by simp at hi
  | a :: l, hle, hs, i, hi => by
    simp only [List.map_cons, List.sum_cons] at hs
    have h1 := hle a (by simp)
    have h2 := sum_le_pw f' f l (fun i hi => hle i (by simp [hi]))
    rcases List.mem_cons.mp hi with rfl | hi
    · omega
    · exact sum_eq_pw f' f l (fun i hi => hle i (by simp [hi])) (by omega) i hi

theorem le_sum_of_mem' : ∀ {l : List Nat} {x : Nat}, x ∈ l → x ≤ l.sum
  | [], _, h => by simp at h
  | a :: l, x, h => by
    simp only [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (le_sum_of_mem' h) (Nat.le_add_left _ _)

section Defs

variable (value : ViewProof → ProtocolDefinitions.Value) (wf : Runtime.Message → Bool)
  (size : NodeID)

noncomputable def execHeight (ex : AbstractChain.ExtraState P1) (x : RClientsAPI.Key) : Nat :=
  if h : ExecKey.ExecKey value wf size ex x then Nat.find h else 0

def predKey (k0 : RClientsAPI.Key) : RClientsAPI.Key := (k0.1, k0.2 - 1)

noncomputable def PendI (ex : AbstractChain.ExtraState P1) (c : AbstractRClients.Node)
    (k0 : RClientsAPI.Key) : List Nat :=
  ((aheadOf c k0).filter fun x => decide (ExecKey.ExecKey value wf size ex x)).map
    (execHeight value wf size ex)

noncomputable def PendII (ex : AbstractChain.ExtraState P1) (c : AbstractRClients.Node)
    (k0 : RClientsAPI.Key) : List Nat :=
  if 0 < k0.2 ∧ ExecKey.ExecKey value wf size ex (predKey k0) ∧
      c.ledger.exec ≤ execHeight value wf size ex (predKey k0)
  then [execHeight value wf size ex (predKey k0)] else []

noncomputable def PendIII (ex : AbstractChain.ExtraState P1) (c : AbstractRClients.Node)
    (k0 : RClientsAPI.Key) : List Nat :=
  match c.decided.get? k0 with
  | some s =>
    if k0.2 = 0 ∨ ¬ ExecKey.ExecKey value wf size ex (predKey k0) ∨
        execHeight value wf size ex (predKey k0) < s
    then [s] else []
  | none => []

noncomputable def targets (ex : AbstractChain.ExtraState P1) (c : AbstractRClients.Node)
    (k0 : RClientsAPI.Key) : List Nat :=
  PendI value wf size ex c k0 ++ PendII value wf size ex c k0 ++ PendIII value wf size ex c k0

noncomputable def pendCount (ex : AbstractChain.ExtraState P1) (c : AbstractRClients.Node)
    (k0 : RClientsAPI.Key) : Nat :=
  (targets value wf size ex c k0).length

noncomputable def nodePend (st : State P1 P2) (k0 : RClientsAPI.Key) (id : NodeID) : Nat :=
  match nodeAt st id with
  | some n => pendCount value wf size (Ex st) n.second k0
  | none => 0

noncomputable def pend (st : State P1 P2) (k0 : RClientsAPI.Key) : Nat :=
  ((List.range st.nodes.length).map (nodePend value wf size st k0)).sum

noncomputable def nStar (st : State P1 P2) (k0 : RClientsAPI.Key) : NodeID :=
  if h : ∃ id, 0 < nodePend value wf size st k0 id then Nat.find h else 0

noncomputable def tStar (st : State P1 P2) (k0 : RClientsAPI.Key) : Nat :=
  match nodeAt st (nStar value wf size st k0) with
  | some n => ((targets value wf size (Ex st) n.second k0).min?).getD 0
  | none => 0

def NewDecidedExec (ex' : AbstractChain.ExtraState P1) (c c' : AbstractRClients.Node)
    (k0 : RClientsAPI.Key) : Prop :=
  ∀ s, c'.decided.get? k0 = some s → c.decided.get? k0 ≠ some s →
    ExecKey.canonExpected value wf size ex' s k0.1 = k0.2 → ExecKey.ExecKey value wf size ex' k0

structure FreezeHyps (st st' : State P1 P2) (k0 : RClientsAPI.Key) : Prop where
  execKept : ExecKeptX value wf size (Ex st) (Ex st')
  nodesStep : NodesStepX st st' k0
  sumEq : aheadSumX value wf size st' k0 = aheadSumX value wf size st k0
  notExec' : ¬ ExecKey.ExecKey value wf size (Ex st') k0
  predExec : 0 < k0.2 → ExecKey.ExecKey value wf size (Ex st) (predKey k0)
  stab : ∀ m b, DecidedBlock (Ex st) m b → DecidedBlock (Ex st') m b
  uniq : ExecKey.Uniq (Ex st)
  uniq' : ExecKey.Uniq (Ex st')
  down : LiveClosedLS.DecidedDownClosed (Ex st)
  ledgerMono : ∀ id n n', nodeAt st id = some n → nodeAt st' id = some n' →
    n.second.ledger.exec ≤ n'.second.ledger.exec
  newDecided : ∀ id n n', nodeAt st id = some n → nodeAt st' id = some n' →
    NewDecidedExec value wf size (Ex st') n.second n'.second k0

end Defs

section Lemmas

variable {value : ViewProof → ProtocolDefinitions.Value} {wf : Runtime.Message → Bool}
  {size : NodeID}

theorem execHeight_stable {ex ex' : AbstractChain.ExtraState P1}
    (hstab : ∀ m b, DecidedBlock ex m b → DecidedBlock ex' m b) (hu : ExecKey.Uniq ex)
    (hu' : ExecKey.Uniq ex') (hdown : LiveClosedLS.DecidedDownClosed ex) {x : RClientsAPI.Key}
    (hx : ExecKey.ExecKey value wf size ex x) :
    execHeight value wf size ex' x = execHeight value wf size ex x := by
  have hx' := ExecKey.execKey_mono value wf size hstab hu hu' hdown hx
  unfold execHeight
  rw [dif_pos hx', dif_pos hx]
  have key : ∀ j, j ≤ Nat.find hx → (ExecKey.ExecAt wf size (ExecKey.decLog value ex') j x ↔
      ExecKey.ExecAt wf size (ExecKey.decLog value ex) j x) := by
    intro j hj
    obtain ⟨w, hw, -⟩ := ExecKey.execAt_some wf size (Nat.find_spec hx)
    obtain ⟨b, hb, -⟩ := ExecKey.decLog_decided value hw
    have hL : ∀ k, k ≤ j → ExecKey.decLog value ex k = ExecKey.decLog value ex' k :=
      fun k hk => by
        obtain ⟨b', hb'⟩ := hdown _ b k hb (Nat.le_trans hk hj)
        exact ExecKey.decLog_stable value hstab hu hu' hb'
    exact ⟨ExecKey.execAt_congr wf size (fun k hk => (hL k hk).symm),
      ExecKey.execAt_congr wf size hL⟩
  apply Nat.le_antisymm
  · exact Nat.find_min' hx' ((key _ (Nat.le_refl _)).mpr (Nat.find_spec hx))
  · apply Nat.le_of_not_lt
    intro hlt
    exact Nat.find_min hx hlt ((key _ (Nat.le_of_lt hlt)).mp (Nat.find_spec hx'))

theorem pred_execKey {ex : AbstractChain.ExtraState P1} {k0 : RClientsAPI.Key} {e : Nat}
    (he : ExecKey.canonExpected value wf size ex e k0.1 = k0.2) (hpos : 0 < k0.2) :
    ExecKey.ExecKey value wf size ex (predKey k0) := by
  have h3 : k0.2 - 1 < ExecKey.canonRun wf size (ExecKey.decLog value ex) e k0.1 := by
    unfold ExecKey.canonExpected at he; rw [he]; exact Nat.sub_lt hpos Nat.one_pos
  obtain ⟨j, -, -, hj⟩ := MeasureV4.canon_passes wf size (ExecKey.decLog value ex) k0.1
    (k0.2 - 1) 0 e (Nat.zero_le _) (by simp only [ExecKey.canonRun]; exact Nat.zero_le _) h3
  exact ⟨j, hj⟩

theorem pred_execKey_src {st : State P1 P2} (hc : ExecKey.ExpectedCanon value wf size st)
    {m src : NodeID} {n : Node} (hn : HonestNode st.nodes m n)
    (hpos : 0 < (nextKey st m src).2) :
    ExecKey.ExecKey value wf size (Ex st) (predKey (nextKey st m src)) :=
  pred_execKey (e := n.second.ledger.exec)
    (ExecKey.expected_eq_canon value wf size hc (src := src) hn).symm hpos

theorem lt_length_of_nodeAt {st : State P1 P2} {id : NodeID} {n : Node}
    (hn : nodeAt st id = some n) : id < st.nodes.length := by
  apply Nat.lt_of_not_le
  intro hle
  have : st.nodes[id]? = none := List.getElem?_eq_none hle
  unfold nodeAt at hn
  rw [this] at hn
  cases hn

theorem frozen_node {st st' : State P1 P2} {k0 : RClientsAPI.Key}
    (hd : ExecKeptX value wf size (Ex st) (Ex st')) (hns : NodesStepX st st' k0)
    (heq : aheadSumX value wf size st' k0 = aheadSumX value wf size st k0)
    {id : NodeID} {n n' : Node} (hn : nodeAt st id = some n) (hn' : nodeAt st' id = some n') :
    aheadOf n'.second k0 = aheadOf n.second k0 ∧ ∀ x ∈ aheadOf n.second k0,
      (ExecKey.ExecKey value wf size (Ex st') x ↔ ExecKey.ExecKey value wf size (Ex st) x) := by
  have hid := lt_length_of_nodeAt hn
  have hsum : idSumX value wf size st' k0 id = idSumX value wf size st k0 id := by
    unfold aheadSumX at heq
    rw [hns.1] at heq
    exact sum_eq_pw _ _ _ (fun i _ => idSumX_le hd hns i) heq id (List.mem_range.mpr hid)
  obtain ⟨m, hm, hs⟩ := hns.2 id n' hn'
  rw [hn] at hm
  cases hm
  unfold idSumX at hsum
  simp only [hn, hn'] at hsum
  have hlen : (aheadOf n'.second k0).length = (aheadOf n.second k0).length := by
    apply Nat.le_antisymm hs.length_le
    apply Nat.le_of_not_lt
    intro hlt
    have := sum_map_lt_of_sublist_len hs (weightX value wf size (Ex st'))
      (weightX value wf size (Ex st)) (weightX_le hd) (weightX_pos (Ex st)) hlt
    unfold nodeSumX at hsum
    omega
  refine ⟨hs.eq_of_length hlen, fun x hx => ⟨fun hy => ?_, hd x⟩⟩
  apply Classical.byContradiction
  intro hnx
  have := nodeSumX_lt hd hs hx (Or.inl ⟨hnx, hy⟩)
  omega

theorem pendI_eq {st st' : State P1 P2} {k0 : RClientsAPI.Key}
    (h : FreezeHyps value wf size st st' k0)
    {id : NodeID} {n n' : Node} (hn : nodeAt st id = some n) (hn' : nodeAt st' id = some n') :
    PendI value wf size (Ex st') n'.second k0 = PendI value wf size (Ex st) n.second k0 := by
  obtain ⟨hl, hiff⟩ := frozen_node h.execKept h.nodesStep h.sumEq hn hn'
  unfold PendI
  rw [hl]
  have hf : (aheadOf n.second k0).filter (fun x => decide (ExecKey.ExecKey value wf size (Ex st') x))
      = (aheadOf n.second k0).filter
        (fun x => decide (ExecKey.ExecKey value wf size (Ex st) x)) :=
    List.filter_congr (fun x hx => by simp only [hiff x hx])
  rw [hf]
  apply List.map_congr_left
  intro x hx
  have hx' : ExecKey.ExecKey value wf size (Ex st) x := by
    simpa using (List.mem_filter.mp hx).2
  exact execHeight_stable h.stab h.uniq h.uniq' h.down hx'

theorem pendII_le {st st' : State P1 P2} {k0 : RClientsAPI.Key}
    (h : FreezeHyps value wf size st st' k0)
    {id : NodeID} {n n' : Node} (hn : nodeAt st id = some n) (hn' : nodeAt st' id = some n') :
    (PendII value wf size (Ex st') n'.second k0).length ≤
      (PendII value wf size (Ex st) n.second k0).length := by
  unfold PendII
  by_cases hc : 0 < k0.2 ∧ ExecKey.ExecKey value wf size (Ex st') (predKey k0) ∧
      n'.second.ledger.exec ≤ execHeight value wf size (Ex st') (predKey k0)
  · obtain ⟨hpos, -, hle⟩ := hc
    have hp := h.predExec hpos
    have he := execHeight_stable h.stab h.uniq h.uniq' h.down hp
    have hm := h.ledgerMono id n n' hn hn'
    have hle2 : n.second.ledger.exec ≤ execHeight value wf size (Ex st) (predKey k0) :=
      Nat.le_trans hm (he ▸ hle)
    rw [if_pos ⟨hpos, h.execKept _ hp, hle⟩, if_pos ⟨hpos, hp, hle2⟩]
    simp
  · rw [if_neg hc]
    simp

theorem newDecided_below {ex' : AbstractChain.ExtraState P1} {k0 : RClientsAPI.Key} {s : Nat}
    (hnot : ¬ ExecKey.ExecKey value wf size ex' k0)
    (hpred : 0 < k0.2 → ExecKey.ExecKey value wf size ex' (predKey k0))
    (hnew : ExecKey.canonExpected value wf size ex' s k0.1 = k0.2 →
      ExecKey.ExecKey value wf size ex' k0) :
    0 < k0.2 ∧ s ≤ execHeight value wf size ex' (predKey k0) := by
  have hne : ExecKey.canonRun wf size (ExecKey.decLog value ex') s k0.1 ≠ k0.2 :=
    fun he => hnot (hnew he)
  have hlt : ExecKey.canonRun wf size (ExecKey.decLog value ex') s k0.1 < k0.2 := by
    apply Nat.lt_of_not_le
    intro hge
    have h3 : k0.2 < ExecKey.canonRun wf size (ExecKey.decLog value ex') s k0.1 :=
      Nat.lt_of_le_of_ne hge (Ne.symm hne)
    obtain ⟨j, -, -, hj⟩ := MeasureV4.canon_passes wf size (ExecKey.decLog value ex') k0.1
      k0.2 0 s (Nat.zero_le _) (by simp only [ExecKey.canonRun]; exact Nat.zero_le _) h3
    exact hnot ⟨j, hj⟩
  have hpos : 0 < k0.2 := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
  refine ⟨hpos, ?_⟩
  have hp := hpred hpos
  unfold execHeight
  rw [dif_pos hp]
  have hc := (ExecKey.execAt_counter wf size (Nat.find_spec hp)).2
  apply Nat.le_of_not_lt
  intro hgt
  have hm := ExecKey.canonRun_mono wf size (ExecKey.decLog value ex') k0.1
    (h := Nat.find hp + 1) (h' := s) hgt
  simp only [predKey] at hc
  have h1 := Nat.lt_of_lt_of_le hc hm
  have h2 : k0.2 ≤ ExecKey.canonRun wf size (ExecKey.decLog value ex') s k0.1 :=
    Nat.le_of_pred_lt h1
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt h2 hlt)

theorem pendIII_le {st st' : State P1 P2} {k0 : RClientsAPI.Key}
    (h : FreezeHyps value wf size st st' k0)
    {id : NodeID} {n n' : Node} (hn : nodeAt st id = some n) (hn' : nodeAt st' id = some n') :
    (PendIII value wf size (Ex st') n'.second k0).length ≤
      (PendIII value wf size (Ex st) n.second k0).length := by
  have hmono : 0 < k0.2 → ExecKey.ExecKey value wf size (Ex st') (predKey k0) :=
    fun hpos => h.execKept _ (h.predExec hpos)
  unfold PendIII
  cases h' : n'.second.decided.get? k0 with
  | none => simp
  | some s' =>
    by_cases hold : n.second.decided.get? k0 = some s'
    · rw [hold]
      by_cases hz : k0.2 = 0
      · simp [hz]
      · have hp := h.predExec (Nat.pos_of_ne_zero hz)
        have he := execHeight_stable h.stab h.uniq h.uniq' h.down hp
        simp [hz, hp, hmono (Nat.pos_of_ne_zero hz), he]
    · obtain ⟨hpos, hle⟩ := newDecided_below h.notExec' hmono
        (h.newDecided id n n' hn hn' s' h' hold)
      have hz : ¬ k0.2 = 0 := Nat.pos_iff_ne_zero.mp hpos
      have hnl : ¬ execHeight value wf size (Ex st') (predKey k0) < s' := Nat.not_lt.mpr hle
      simp [hz, hmono hpos, hnl]

theorem nodePend_le {st st' : State P1 P2} {k0 : RClientsAPI.Key}
    (h : FreezeHyps value wf size st st' k0) (id : NodeID) :
    nodePend value wf size st' k0 id ≤ nodePend value wf size st k0 id := by
  unfold nodePend
  cases hn' : nodeAt st' id with
  | none => exact Nat.zero_le _
  | some n' =>
    obtain ⟨n, hn, -⟩ := h.nodesStep.2 id n' hn'
    rw [hn]
    unfold pendCount targets
    simp only [List.length_append]
    have h1 := pendI_eq h hn hn'
    have h2 := pendII_le h hn hn'
    have h3 := pendIII_le h hn hn'
    rw [h1]
    omega

theorem pend_le_of_step {st st' : State P1 P2} {k0 : RClientsAPI.Key}
    (h : FreezeHyps value wf size st st' k0) :
    pend value wf size st' k0 ≤ pend value wf size st k0 := by
  unfold pend
  rw [h.nodesStep.1]
  exact sum_le_pw _ _ _ (fun i _ => nodePend_le h i)

theorem nodePend_out {st : State P1 P2} {k0 : RClientsAPI.Key} {id : NodeID}
    (hid : st.nodes.length ≤ id) : nodePend value wf size st k0 id = 0 := by
  unfold nodePend
  cases hn : nodeAt st id with
  | none => rfl
  | some n => exact absurd (lt_length_of_nodeAt hn) (Nat.not_lt.mpr hid)

theorem nodePend_eq_of_pend_eq {st st' : State P1 P2} {k0 : RClientsAPI.Key}
    (h : FreezeHyps value wf size st st' k0)
    (hp : pend value wf size st' k0 = pend value wf size st k0) (id : NodeID) :
    nodePend value wf size st' k0 id = nodePend value wf size st k0 id := by
  by_cases hid : id < st.nodes.length
  · unfold pend at hp
    rw [h.nodesStep.1] at hp
    exact sum_eq_pw _ _ _ (fun i _ => nodePend_le h i) hp id (List.mem_range.mpr hid)
  · have hid' : st'.nodes.length ≤ id := by rw [h.nodesStep.1]; exact Nat.le_of_not_lt hid
    rw [nodePend_out (Nat.le_of_not_lt hid), nodePend_out hid']

theorem nStar_eq_of_pend_eq {st st' : State P1 P2} {k0 : RClientsAPI.Key}
    (h : FreezeHyps value wf size st st' k0)
    (hp : pend value wf size st' k0 = pend value wf size st k0) :
    nStar value wf size st' k0 = nStar value wf size st k0 := by
  have hf : nodePend value wf size st' k0 = nodePend value wf size st k0 :=
    funext (nodePend_eq_of_pend_eq h hp)
  unfold nStar
  rw [hf]

theorem pendII_eq {st st' : State P1 P2} {k0 : RClientsAPI.Key}
    (h : FreezeHyps value wf size st st' k0)
    {n n' : Node}
    (hl : (PendII value wf size (Ex st') n'.second k0).length =
      (PendII value wf size (Ex st) n.second k0).length) :
    PendII value wf size (Ex st') n'.second k0 = PendII value wf size (Ex st) n.second k0 := by
  unfold PendII at hl ⊢
  split_ifs at hl ⊢ with h1
  all_goals first
    | rfl
    | (simp at hl; done)
    | rw [execHeight_stable h.stab h.uniq h.uniq' h.down (h.predExec h1.1)]

theorem pendIII_eq {st st' : State P1 P2} {k0 : RClientsAPI.Key}
    (h : FreezeHyps value wf size st st' k0)
    {id : NodeID} {n n' : Node} (hn : nodeAt st id = some n) (hn' : nodeAt st' id = some n')
    (hl : (PendIII value wf size (Ex st') n'.second k0).length =
      (PendIII value wf size (Ex st) n.second k0).length) :
    PendIII value wf size (Ex st') n'.second k0 = PendIII value wf size (Ex st) n.second k0 := by
  have hmono : 0 < k0.2 → ExecKey.ExecKey value wf size (Ex st') (predKey k0) :=
    fun hpos => h.execKept _ (h.predExec hpos)
  unfold PendIII at hl ⊢
  cases h' : n'.second.decided.get? k0 with
  | none =>
    simp only [h', List.length_nil] at hl ⊢
    exact (List.eq_nil_of_length_eq_zero hl.symm).symm
  | some s' =>
    simp only [h'] at hl ⊢
    by_cases hold : n.second.decided.get? k0 = some s'
    · simp only [hold]
      by_cases hz : k0.2 = 0
      · simp [hz]
      · have hp := h.predExec (Nat.pos_of_ne_zero hz)
        have he := execHeight_stable h.stab h.uniq h.uniq' h.down hp
        simp [hz, hp, hmono (Nat.pos_of_ne_zero hz), he]
    · obtain ⟨hpos, hle⟩ := newDecided_below h.notExec' hmono
        (h.newDecided id n n' hn hn' s' h' hold)
      have hz : ¬ k0.2 = 0 := Nat.pos_iff_ne_zero.mp hpos
      have hnl : ¬ execHeight value wf size (Ex st') (predKey k0) < s' := Nat.not_lt.mpr hle
      simp only [hz, hmono hpos, hnl, not_true, false_or, or_false, if_false,
        List.length_nil] at hl ⊢
      exact (List.eq_nil_of_length_eq_zero hl.symm).symm

theorem targets_eq {st st' : State P1 P2} {k0 : RClientsAPI.Key}
    (h : FreezeHyps value wf size st st' k0)
    {id : NodeID} {n n' : Node} (hn : nodeAt st id = some n) (hn' : nodeAt st' id = some n')
    (hcnt : pendCount value wf size (Ex st') n'.second k0 =
      pendCount value wf size (Ex st) n.second k0) :
    targets value wf size (Ex st') n'.second k0 = targets value wf size (Ex st) n.second k0 := by
  have h1 := pendI_eq h hn hn'
  have h2 := pendII_le h hn hn'
  have h3 := pendIII_le h hn hn'
  unfold pendCount targets at hcnt
  simp only [List.length_append] at hcnt
  rw [h1] at hcnt
  have e2 : (PendII value wf size (Ex st') n'.second k0).length =
      (PendII value wf size (Ex st) n.second k0).length := by omega
  have e3 : (PendIII value wf size (Ex st') n'.second k0).length =
      (PendIII value wf size (Ex st) n.second k0).length := by omega
  unfold targets
  rw [h1, pendII_eq h e2, pendIII_eq h hn hn' e3]

theorem tStar_eq_of_pend_eq {st st' : State P1 P2} {k0 : RClientsAPI.Key}
    (h : FreezeHyps value wf size st st' k0)
    (hp : pend value wf size st' k0 = pend value wf size st k0) :
    tStar value wf size st' k0 = tStar value wf size st k0 := by
  have hs := nStar_eq_of_pend_eq h hp
  have hq := nodePend_eq_of_pend_eq h hp (nStar value wf size st k0)
  unfold tStar
  rw [hs]
  unfold nodePend at hq
  cases hn' : nodeAt st' (nStar value wf size st k0) with
  | some n' =>
    obtain ⟨n, hn, -⟩ := h.nodesStep.2 _ n' hn'
    simp only [hn, hn'] at hq ⊢
    rw [targets_eq h hn hn' hq]
  | none =>
    simp only [hn'] at hq ⊢
    cases hn : nodeAt st (nStar value wf size st k0) with
    | none => rfl
    | some n =>
      simp only [hn] at hq ⊢
      unfold pendCount at hq
      rw [List.eq_nil_of_length_eq_zero hq.symm]
      rfl

theorem pend_zero_noExec {st : State P1 P2} {k0 : RClientsAPI.Key}
    (h0 : pend value wf size st k0 = 0) :
    ∀ id n, HonestNode st.nodes id n → ∀ x, x ∈ aheadOf n.second k0 →
      ¬ ExecKey.ExecKey value wf size (Ex st) x := by
  intro id n hn x hx hex
  have hn' := nodeAt_iff.mpr hn
  have hid := lt_length_of_nodeAt hn'
  have hz : nodePend value wf size st k0 id = 0 := by
    unfold pend at h0
    have := le_sum_of_mem' (List.mem_map_of_mem (f := nodePend value wf size st k0)
      (List.mem_range.mpr hid))
    omega
  unfold nodePend at hz
  rw [hn'] at hz
  unfold pendCount targets PendI at hz
  simp only [List.length_append, List.length_map] at hz
  have hmem : x ∈ (aheadOf n.second k0).filter
      (fun x => decide (ExecKey.ExecKey value wf size (Ex st) x)) :=
    List.mem_filter.mpr ⟨hx, by simpa using hex⟩
  have := List.length_pos_of_mem hmem
  omega

theorem freezeHyps_of (wf' : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinv : Invar wf' pcall0 crypto codec st)
    (hdown : LiveClosedLS.DecidedDownClosed (Ex st))
    {h src : NodeID} {ns : Node} (hsrc : HonestNode st.nodes h ns)
    (hc : ExecKey.ExpectedCanon value wf size st)
    (hns : NodesStepX st (nextState wf' pcall0 crypto codec st tr qy) (nextKey st h src))
    (heq : aheadSumX value wf size (nextState wf' pcall0 crypto codec st tr qy) (nextKey st h src) =
      aheadSumX value wf size st (nextKey st h src))
    (hnot : ¬ ExecKey.ExecKey value wf size (Ex (nextState wf' pcall0 crypto codec st tr qy))
      (nextKey st h src))
    (hledger : ∀ id n n', nodeAt st id = some n →
      nodeAt (nextState wf' pcall0 crypto codec st tr qy) id = some n' →
      n.second.ledger.exec ≤ n'.second.ledger.exec)
    (hnew : ∀ id n n', nodeAt st id = some n →
      nodeAt (nextState wf' pcall0 crypto codec st tr qy) id = some n' →
      NewDecidedExec value wf size (Ex (nextState wf' pcall0 crypto codec st tr qy)) n.second
        n'.second (nextKey st h src)) :
    FreezeHyps value wf size st (nextState wf' pcall0 crypto codec st tr qy) (nextKey st h src) where
  execKept := execKept_next (value := value) (wf := wf) (size := size) wf' pcall0 crypto codec st
    tr qy hinv hdown
  nodesStep := hns
  sumEq := heq
  notExec' := hnot
  predExec := pred_execKey_src hc hsrc
  stab := LiveClosedLS.decided_stab wf' pcall0 crypto codec st tr qy
  uniq := LogFacts.decided_unique hinv.1
  uniq' := (InvarAuthStep.decidedUnique_next wf' pcall0 crypto codec st tr qy hinv).2
  down := hdown
  ledgerMono := hledger
  newDecided := hnew

end Lemmas

end LearnTargets

end HotStuffLogServiceRestriction
