import Lib4.Replica.View
import Lib4.Replica.Step

open Runtime (NodeID Event)
open EnumeratedNetwork (Cryptosystem)
open ProtocolDefinitions (SeqNum ViewValue Counter)
open Classical
open ReplicationServiceRestriction (ite_of_pos ite_of_neg)

namespace AbstractReplica

variable {P1 P3 LM Nonce : Type}

theorem stepNode_timeout {Machine Result : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (MessageL LM)) (pcall : PrivateCall P1)
    (crypto : Cryptosystem Nonce) (st : State P1 P3 Machine Result) (d : NodeID)
    (c : ReplicaAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (a : ExtraTransition P1 P3) (n : Node)
    (h : match l with | .timeout _ => True | _ => False) :
    stepNode wf codec pcall crypto st { base := .local_ d c l, abs := a } n = n := by
  cases l with
  | timeout t => rfl
  | _ => exact h.elim

theorem stepNode_local {Machine Result : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (MessageL LM)) (pcall : PrivateCall P1)
    (crypto : Cryptosystem Nonce) (st : State P1 P3 Machine Result) (d : NodeID)
    (c : ReplicaAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (a : ExtraTransition P1 P3) (n : Node)
    (h : ¬ (match l with | .timeout _ => True | _ => False)) :
    let adv := advancedAt codec pcall st d
      (EnumeratedNetwork.transitionEvent crypto (.local_ d c l)) c.checkRequest n
    stepNode wf codec pcall crypto st { base := .local_ d c l, abs := a } n =
      nodeAfter wf st c.incoming c.checkRequest (lsLabel codec l) a.first.relayed n
        (steppedOf adv n) (reachOf adv n) := by
  cases l with
  | timeout t => exact absurd trivial h
  | interrupt => rfl
  | message cr sm m p =>
    simp only [stepNode, lsLabel]
    rcases codec.dec m with _ | (_ | _) <;> rfl

open ReplicationServiceRestriction in
theorem nextExtra_local (A : ReplicationServiceAPI.App) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 A.Machine A.Result) (d : NodeID) (c : ReplicaAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (w : ExtraTransition P1 P3)
    (h1 : st.extra.first.logReqs ⊆ w.first.logReqs)
    (h2 : w.first.logReqs ⊆ st.extra.first.logReqs ∪
      nextVouchedReqs codec st ⟨.local_ d c l, w⟩)
    (h3 : ∀ cv ∈ w.first.ops, cv ∈ w.first.logReqs) :
    let lg' := w.first.ops.foldl (ReplicaAPI.applyCV A
      st.extra.second.params.dir.dir st.extra.first.params.issuers) st.extra.first.logged
    nextExtra A codec st ⟨.local_ d c l, w⟩ =
      { first :=
          { params := st.extra.first.params, priv := w.first.priv, mach := lg'.mach,
            done := lg'.done, logReqs := w.first.logReqs,
            vouched := AbstractReplicatedLogService.nextVouched (lsState st)
              (lsTr codec ⟨.local_ d c l, w⟩),
            vouchedReqs := nextVouchedReqs codec st ⟨.local_ d c l, w⟩ },
        second := { st.extra.second with priv := w.second.priv } } := by
  intro lg'
  have hr : (if (True ∧ st.extra.first.logReqs ⊆ w.first.logReqs ∧
      w.first.logReqs ⊆ st.extra.first.logReqs ∪
        nextVouchedReqs codec st ⟨.local_ d c l, w⟩) then w.first.logReqs
      else st.extra.first.logReqs) = w.first.logReqs :=
    ite_of_pos ⟨trivial, h1, h2⟩ _ _
  have ho : (if (True ∧ ∀ cv ∈ w.first.ops, cv ∈ w.first.logReqs) then lg'
      else st.extra.first.logged) = lg' := ite_of_pos ⟨trivial, h3⟩ _ _
  simp only [nextExtra]
  rw [hr, ho, AbstractReplica.nextVouched_eq codec]

theorem nextExtra_global (A : ReplicationServiceAPI.App) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 A.Machine A.Result) (g : EnumeratedNetwork.GlobalTransition)
    (w : ExtraTransition P1 P3) :
    nextExtra A codec st (⟨.global g, w⟩ : Transition P1 P3 Nonce) =
      { first :=
          { params := st.extra.first.params, priv := w.first.priv,
            mach := st.extra.first.mach, done := st.extra.first.done,
            logReqs := st.extra.first.logReqs,
            vouched := AbstractReplicatedLogService.nextVouched (lsState st)
              (lsTr codec (⟨.global g, w⟩ : Transition P1 P3 Nonce)),
            vouchedReqs := nextVouchedReqs codec st
              (⟨.global g, w⟩ : Transition P1 P3 Nonce) },
        second := { st.extra.second with priv := w.second.priv } } := by
  have hr : (if (False ∧ st.extra.first.logReqs ⊆ w.first.logReqs ∧
      w.first.logReqs ⊆ st.extra.first.logReqs ∪
        nextVouchedReqs codec st (⟨.global g, w⟩ : Transition P1 P3 Nonce)) then
          w.first.logReqs
      else st.extra.first.logReqs) = st.extra.first.logReqs :=
    ite_of_neg (fun h => h.1) _ _
  simp only [nextExtra]
  rw [hr]
  have ho : (if (False ∧ ∀ cv ∈ w.first.ops, cv ∈ st.extra.first.logReqs) then
      w.first.ops.foldl (ReplicaAPI.applyCV A
        st.extra.second.params.dir.dir st.extra.first.params.issuers) st.extra.first.logged
      else st.extra.first.logged) = st.extra.first.logged := ite_of_neg (fun h => h.1) _ _
  rw [ho, AbstractReplica.nextVouched_eq codec]
  rfl

theorem logMessage_lsLabel {C : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (MessageL LM)) (d : NodeID) (c : C)
    (l : EnumeratedNetwork.LocalTransition Nonce) :
    ReplicaAPI.logMessage codec
        (EnumeratedNetwork.transitionEvent crypto
          (EnumeratedNetwork.Transition.local_ d c l)) =
      (match lsLabel codec l with | .message _ _ _ _ => true | _ => false) := by
  cases l with
  | message created src msg presigs =>
    simp only [EnumeratedNetwork.transitionEvent, ReplicaAPI.logMessage,
      lsLabel]
    rcases codec.dec msg with _ | (_ | _) <;> rfl
  | interrupt => rfl
  | timeout t => rfl

theorem advancedAt_none {Machine Result : Type} (codec : Codec.Bytes (MessageL LM))
    (pcall : PrivateCall P1) (st : State P1 P3 Machine Result) (id : NodeID)
    (evt : Event) (chk : ReplicatedLogServiceAPI.CheckQ) (n : Node)
    (h : ReplicaAPI.logMessage codec evt = false) :
    advancedAt codec pcall st id evt chk n = none := by
  simp [advancedAt, h]

theorem ite_foldl {α β : Type} (f : β → α → β) (l : β) (w : List α) (R : Set α)
    (c : Prop) {_ : Decidable (c ∧ ∀ x ∈ w, x ∈ R)} :
    ∃ ops : List α, (∀ x ∈ ops, x ∈ R) ∧
      (if c ∧ ∀ x ∈ w, x ∈ R then w.foldl f l else l) = ops.foldl f l := by
  split_ifs with h
  · exact ⟨w, h.2, rfl⟩
  · exact ⟨[], fun _ h => (List.not_mem_nil h).elim, rfl⟩

theorem nextVouchedReqs_sub {Machine Result : Type} (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 Machine Result) (tr : Transition P1 P3 Nonce)
    (cv : ClientValueCodec.ClientValue) (h : cv ∈ nextVouchedReqs codec st tr) :
    cv ∈ st.extra.first.vouchedReqs ∨ cv ∈ checkedReqsAt (lsState st) (lsTr codec tr) := by
  unfold nextVouchedReqs at h
  split at h
  · next hs => rw [AbstractReplica.checkedReqsOf_eq codec] at hs; exact hs h
  · exact Or.inl h

theorem nextExtra_facts (A : ReplicationServiceAPI.App) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 A.Machine A.Result) (tr : Transition P1 P3 Nonce) :
    let e' := (nextExtra A codec st tr).first
    let e := st.extra.first
    e'.params = e.params ∧
    (nextExtra A codec st tr).second.params = st.extra.second.params ∧
    e.logReqs ⊆ e'.logReqs ∧
    e'.logReqs ⊆ e.logReqs ∪ e'.vouchedReqs ∧
    (∃ ops : List ClientValueCodec.ClientValue, (∀ cv ∈ ops, cv ∈ e'.logReqs) ∧
      LogState.logged (T := A.toServiceType) e' =
        ops.foldl (ReplicaAPI.applyCV A
          st.extra.second.params.dir.dir e.params.issuers)
          (LogState.logged (T := A.toServiceType) e)) ∧
    e'.vouchedReqs ⊆ e.vouchedReqs ∪ checkedReqsAt (lsState st) (lsTr codec tr) := by
  intro e' e
  refine ⟨rfl, rfl, ?_, ?_, ?_, fun cv hcv => nextVouchedReqs_sub codec st tr cv hcv⟩
  · simp only [e', nextExtra]
    split_ifs with h
    · exact h.2.1
    · exact subset_refl _
  · simp only [e', nextExtra]
    split_ifs with h
    · exact h.2.2
    · exact Set.subset_union_left
  · exact ite_foldl _ _ _ _ _

theorem lsLabel_event {C C' : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (MessageL LM)) (d : NodeID) (c : C) (c' : C')
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : (match lsLabel codec l with | .message _ _ _ _ => true | _ => false) =
      true) :
    EnumeratedNetwork.transitionEvent crypto
        (EnumeratedNetwork.Transition.local_ d c (lsLabel codec l)) =
      EnumeratedNetwork.transitionEvent crypto
        (EnumeratedNetwork.Transition.local_ d c' l) := by
  cases l with
  | message created src msg presigs =>
    revert h
    simp only [lsLabel]
    rcases codec.dec msg with _ | (_ | _) <;> intro h <;> first | rfl | cases h
  | interrupt => cases h
  | timeout t => cases h

theorem stepNode_lsTr {Machine Result : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (MessageL LM)) (pcall : PrivateCall P1)
    (crypto : Cryptosystem Nonce) (st : State P1 P3 Machine Result)
    (tr : Transition P1 P3 Nonce) (n : Node) (d : NodeID) (c : ReplicaAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (h : tr.base = .local_ d c l) :
    stepNode wf codec pcall crypto st tr n =
      match (lsTr codec tr).base with
      | .local_ _ lctx ll =>
        match ll with
        | .timeout _ => n
        | _ =>
          let a := advancedAt codec pcall st d
            (EnumeratedNetwork.transitionEvent crypto (.local_ d c l))
            lctx.checkRequest n
          nodeAfter wf st lctx.incoming lctx.checkRequest ll tr.abs.first.relayed n
            (steppedOf a n) (reachOf a n)
      | .global _ => n := by
  obtain ⟨b, w⟩ := tr
  simp only at h
  subst h
  cases l with
  | timeout t => rfl
  | interrupt => rfl
  | message cr sm m p =>
    simp only [stepNode, lsTr, lsBase, lsLabel]
    rcases codec.dec m with _ | (_ | _) <;> rfl

theorem advancedAt_ok {Machine Result : Type} (codec : Codec.Bytes (MessageL LM))
    (pcall : PrivateCall P1) (st : State P1 P3 Machine Result) (id : NodeID)
    (evt : Event) (chk : ReplicatedLogServiceAPI.CheckQ) (n : Node) (a : Advance)
    (h : advancedAt codec pcall st id evt chk n = some a) : AdvanceOk st n a := by
  unfold advancedAt at h
  split at h
  · split at h
    · split at h
      · cases h; assumption
      · cases h
    · cases h
  · cases h

theorem reachOf_le {Machine Result : Type} (codec : Codec.Bytes (MessageL LM))
    (pcall : PrivateCall P1) (st : State P1 P3 Machine Result) (id : NodeID)
    (evt : Event) (chk : ReplicatedLogServiceAPI.CheckQ) (n : Node) (i : NodeID)
    (hi : i < st.extra.first.params.issuers)
    (hn : n.frontier i ≤ (st.extra.first.done[i]!).length) :
    reachOf (advancedAt codec pcall st id evt chk n) n i ≤
      (st.extra.first.done[i]!).length := by
  rcases ha : advancedAt codec pcall st id evt chk n with _ | a
  · exact hn
  · exact (advancedAt_ok codec pcall st id evt chk n a ha i hi).2.2

theorem frontier_le_reachOf {Machine Result : Type} (codec : Codec.Bytes (MessageL LM))
    (pcall : PrivateCall P1) (st : State P1 P3 Machine Result) (id : NodeID)
    (evt : Event) (chk : ReplicatedLogServiceAPI.CheckQ) (n : Node) (i : NodeID)
    (hi : i < st.extra.first.params.issuers) :
    n.frontier i ≤ reachOf (advancedAt codec pcall st id evt chk n) n i ∧
    n.frontier i ≤ steppedOf (advancedAt codec pcall st id evt chk n) n i ∧
    steppedOf (advancedAt codec pcall st id evt chk n) n i ≤
      reachOf (advancedAt codec pcall st id evt chk n) n i := by
  rcases ha : advancedAt codec pcall st id evt chk n with _ | a
  · exact ⟨le_refl _, le_refl _, le_refl _⟩
  · obtain ⟨h1, h2, -⟩ := advancedAt_ok codec pcall st id evt chk n a ha i hi
    exact ⟨h1.trans h2, h1, h2⟩

theorem nextExtra_logged (A : ReplicationServiceAPI.App) (codec : Codec.Bytes (MessageL LM))
    (st : State P1 P3 A.Machine A.Result) (tr : Transition P1 P3 Nonce) :
    LogState.logged (T := A.toServiceType) (nextExtra A codec st tr).first =
      if (match tr.base with | .local_ _ _ _ => True | .global _ => False) ∧
          ∀ cv ∈ tr.abs.first.ops, cv ∈ (nextExtra A codec st tr).first.logReqs then
        tr.abs.first.ops.foldl (ReplicaAPI.applyCV A
          st.extra.second.params.dir.dir st.extra.first.params.issuers)
          (LogState.logged (T := A.toServiceType) st.extra.first)
      else LogState.logged (T := A.toServiceType) st.extra.first := rfl

end AbstractReplica
