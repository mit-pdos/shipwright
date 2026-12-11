import Lib4.ReplicatedLogService.GoodStepLeader
import Lib4.ReplicatedLogService.WinVhStep

open Runtime (NodeID Time Event)
open ProtocolDefinitions (SeqNum ViewProof Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical
open CoreStep

namespace ReplicatedLogServiceRestriction

private theorem gl_repro_list (log : LogAPI.Query)
    (merged : SummaryCodec.Merged) (limit : SeqNum) (woken : SeqNum → Bool)
    (epoch : Nat) (cert : ViewProof) (num : SeqNum) :
    (∀ x ∈ ReplicatedLogServiceImplementation.reproposals log merged num limit
      woken epoch cert, x.1 ≥ num) ∧
    (ReplicatedLogServiceImplementation.reproposals log merged num limit woken
      epoch cert).Pairwise (fun a b => a.1 < b.1) := by
  rw [ReplicatedLogServiceImplementation.reproposals]
  by_cases hn : num ≥ merged.hi ∨ num ≥ limit
  · simp only [hn, ↓reduceDIte]; simp
  simp only [hn, ↓reduceDIte]
  obtain ⟨ih1, ih2⟩ := gl_repro_list log merged limit woken epoch cert (num + 1)
  generalize ReplicatedLogServiceImplementation.reproposals log merged
    (num + 1) limit woken epoch cert = rest at ih1 ih2
  have hhere : ∀ here : List LogAPI.Proposal, (∀ x ∈ here, x.1 = num) →
      here.length ≤ 1 → (∀ x ∈ here ++ rest, x.1 ≥ num) ∧
        (here ++ rest).Pairwise (fun a b => a.1 < b.1) := by
    intro here h1 h2
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · rw [h1 x hx]
      · have := ih1 x hx; unfold SeqNum at *; omega
    · rw [List.pairwise_append]
      refine ⟨?_, ih2, ?_⟩
      · match here, h2 with
        | [], _ => simp
        | [_], _ => simp
      · intro a ha b hb; rw [h1 a ha]; have := ih1 b hb; unfold SeqNum at *
        omega
  apply hhere
  · intro x hx
    split at hx
    · split at hx
      · rw [List.mem_singleton] at hx; rw [hx]
      · simp at hx
    · simp at hx
  · split
    · split <;> simp
    · simp
termination_by merged.hi - num
decreasing_by unfold SeqNum at *; omega

theorem good_repro_slots (log : LogAPI.Query) (merged : SummaryCodec.Merged)
    (num : SeqNum) (limit : SeqNum) (woken : SeqNum → Bool) (epoch : Nat)
    (cert : ViewProof) :
    (∀ i : Nat, 0 ≤ i ∧
        i < (ReplicatedLogServiceImplementation.reproposals log merged num
          limit woken epoch cert).length →
      ((ReplicatedLogServiceImplementation.reproposals log merged num
        limit woken epoch cert)[i]!).1 ≥ num) ∧ (∀ i j : Nat, 0 ≤ i ∧ i < j ∧
        j < (ReplicatedLogServiceImplementation.reproposals log merged num
          limit woken epoch cert).length →
      ((ReplicatedLogServiceImplementation.reproposals log merged num
        limit woken epoch cert)[i]!).1 <
      ((ReplicatedLogServiceImplementation.reproposals log merged num
        limit woken epoch cert)[j]!).1) := by
  obtain ⟨h1, h2⟩ := gl_repro_list log merged limit woken epoch cert num
  refine ⟨fun i hi => ?_, fun i j hij => ?_⟩
  · rw [getElem!_pos _ i hi.2]; exact h1 _ (List.getElem_mem _)
  · rw [getElem!_pos _ i (by omega), getElem!_pos _ j hij.2.2]
    exact List.pairwise_iff_getElem.1 h2 i j (by omega) hij.2.2 hij.2.1

theorem gl_markSlots_nil : markSlots [] = ∅ := by
  rw [markSlots]; simp

theorem gl_markSlots_cons (x : SeqNum × Option CoreAPI.Key) (l) :
    markSlots (x :: l) = {x.1} ∪ markSlots l := by
  rw [markSlots]; simp

theorem good_markSlots_cat (a b : List (SeqNum × Option CoreAPI.Key)) :
    markSlots (a ++ b) = markSlots a ∪ markSlots b := by
  induction a with
  | nil => simp [gl_markSlots_nil]
  | cons x a ih => simp [gl_markSlots_cons, ih]

theorem gl_marks_nil (addressed reqat) :
    ReplicatedLogServiceImplementation.marks [] addressed reqat = [] := by
  rw [ReplicatedLogServiceImplementation.marks]; simp

theorem gl_marks_cons (p : LogAPI.Proposal) (props addressed reqat) :
    ReplicatedLogServiceImplementation.marks (p :: props) addressed reqat =
      (if some p.1 = addressed then [] else
        [(p.1, if reqat.isSome && reqat.get!.1 ==
                                     p.1 then some reqat.get!.2 else none)]) ++
      ReplicatedLogServiceImplementation.marks props addressed reqat := by
  rw [ReplicatedLogServiceImplementation.marks]; simp

theorem good_markSlots_is (props : List LogAPI.Proposal)
    (addressed : Option SeqNum) (reqat : Option (SeqNum × CoreAPI.Key)) :
    ∀ n, n ∈ markSlots
      (ReplicatedLogServiceImplementation.marks props addressed reqat) ↔
      (n ∈ AbstractLog.slotsOf props ∧ addressed ≠ some n) := by
  induction props with
  | nil => intro n; simp [gl_marks_nil, gl_markSlots_nil, AbstractLog.slotsOf]
  | cons p props ih =>
    intro n
    have hs : n ∈ AbstractLog.slotsOf (p :: props) ↔ n = p.1 ∨
        n ∈ AbstractLog.slotsOf props := by
      simp only [AbstractLog.slotsOf, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨i, hi, he⟩
        cases i with
        | zero => left; simp at he; exact he.symm
        | succ i => right; exact ⟨i, by simp at hi; omega, by simpa using he⟩
      · rintro (h | ⟨i, hi, he⟩)
        · exact ⟨0, by simp, by simp [h]⟩
        · exact ⟨i+1, by simp; omega, by simpa using he⟩
    rw [gl_marks_cons, good_markSlots_cat, Finset.mem_union, ih, hs]
    by_cases ha : some p.1 = addressed
    · simp only [ha, ↓reduceIte, gl_markSlots_nil,
          Finset.notMem_empty, false_or]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd (h1 ▸ ha.symm) h2
        · exact ⟨h1, h2⟩
    · simp only [ha, ↓reduceIte, gl_markSlots_cons, gl_markSlots_nil,
        Finset.union_empty, Finset.mem_singleton]
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · subst h; exact ⟨Or.inl rfl, fun h => ha h.symm⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨h1 | h1, h2⟩
        · left; exact h1
        · right; exact ⟨h1, h2⟩

theorem good_marks_key (props : List LogAPI.Proposal)
    (addressed : Option SeqNum)
    (reqat : Option (SeqNum × CoreAPI.Key)) (i : Nat)
    (h1 : i <
        (ReplicatedLogServiceImplementation.marks props addressed reqat).length)
    (h2 : ((ReplicatedLogServiceImplementation.marks props addressed
        reqat)[i]!).2.isSome = true) : reqat = some
      (((ReplicatedLogServiceImplementation.marks props addressed reqat)[i]!).1,
      ((ReplicatedLogServiceImplementation.marks props addressed
          reqat)[i]!).2.get!) := by
  induction props generalizing i with
  | nil =>
    rw [ReplicatedLogServiceImplementation.marks] at h1; simp at h1
  | cons p props ih =>
    rw [gl_marks_cons] at h1 h2 ⊢
    by_cases ha : some p.1 = addressed
    · simp only [ha, ↓reduceIte, List.nil_append] at h1 h2 ⊢
      exact ih i h1 h2
    · simp only [ha, ↓reduceIte, List.cons_append, List.nil_append] at h1 h2 ⊢
      cases i with
      | zero =>
        simp only [List.getElem!_cons_zero] at h2 ⊢
        by_cases hc : (reqat.isSome && reqat.get!.1 == p.1) = true
        · simp only [hc, ↓reduceIte, Option.get!_some]
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨hs, he⟩ := hc
          cases reqat with
          | none => simp at hs
          | some r => simp at he ⊢; rw [← he]
        · simp [hc] at h2
      | succ i =>
        simp only [List.getElem!_cons_succ, List.length_cons] at h1 h2 ⊢
        exact ih i (by omega) h2

theorem mem_markSlots (m : List (SeqNum × Option CoreAPI.Key))
    (n : SeqNum) : n ∈ markSlots m ↔ ∃ x ∈ m, x.1 = n := by
  induction m with
  | nil => simp [gl_markSlots_nil]
  | cons x m ih =>
    rw [gl_markSlots_cons, Finset.mem_union, ih]
    simp only [Finset.mem_singleton, List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h

theorem extraMarks_mem (a : Option SeqNum)
    (reqat : Option (SeqNum × CoreAPI.Key))
    (keys : List CoreAPI.Key) (x : SeqNum × Option CoreAPI.Key)
    (h : x ∈ ReplicatedLogServiceImplementation.extraMarks a reqat keys) :
    ∃ r, reqat = some r ∧ a ≠ some r.1 ∧ x.1 = r.1 ∧
      ∃ k ∈ keys, x.2 = some k := by
  unfold ReplicatedLogServiceImplementation.extraMarks at h
  cases reqat with
  | none => simp at h
  | some r =>
    dsimp only at h
    by_cases ha : (some r.1 == a) = true
    · simp [ha] at h
    · rw [ite_eq_right ha] at h
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h
      refine ⟨r, rfl, fun e => ha (by simp [e]), rfl, k, hk, rfl⟩

theorem markSlots_extra (props : List LogAPI.Proposal) (a : Option SeqNum)
    (reqat : Option (SeqNum × CoreAPI.Key))
    (keys : List CoreAPI.Key)
    (h : ∀ r, reqat = some r → r.1 ∈ AbstractLog.slotsOf props) :
    ∀ n, n ∈ markSlots
        (ReplicatedLogServiceImplementation.marks props a reqat ++
        ReplicatedLogServiceImplementation.extraMarks a reqat keys) ↔
      n ∈ markSlots
        (ReplicatedLogServiceImplementation.marks props a reqat) := by
  intro n
  rw [good_markSlots_cat, Finset.mem_union]
  constructor
  · rintro (h1 | h1)
    · exact h1
    · rw [mem_markSlots] at h1
      obtain ⟨x, hx, rfl⟩ := h1
      obtain ⟨r, hr, ha, hxr, -⟩ := extraMarks_mem a reqat keys x hx
      rw [good_markSlots_is, hxr]
      exact ⟨h r hr, ha⟩
  · exact Or.inl

theorem stepReqat_slot {M : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (Message M)) (evt : Event) (q : Query)
    (ctx : ReplicatedLogServiceAPI.Context) :
    ∀ r, stepReqat wf codec evt q ctx = some r →
      r.1 ∈ AbstractLog.slotsOf (stepRepro codec evt q ++
        stepFresh wf codec evt q ctx) := by
  intro r hr
  unfold stepReqat at hr
  dsimp only at hr
  split at hr
  · next hc =>
    simp only [Option.some.injEq] at hr
    subst hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hf : ((stepFresh wf codec evt q ctx)[0]!).1 = stepFslot codec evt q := by
      have hlen := hc.1
      revert hlen
      simp only [stepFresh]
      split
      · simp only [ReplicatedLogServiceImplementation.freshProposal]
        split
        · simp
        · split <;> simp
      · simp
    refine ⟨(stepRepro codec evt q).length, by simp; omega, ?_⟩
    rw [getElem!_pos (stepRepro codec evt q ++ stepFresh wf codec evt q ctx) _
      (by simp; omega), List.getElem_append_right (by simp)]
    simp only [Nat.sub_self]
    rw [← getElem!_pos (stepFresh wf codec evt q ctx) 0 hc.1]
    exact hf
  · simp at hr

theorem cCtx_markSlots {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (tr : Transition P1 P2 P4 Nonce) (qy : Query)
    (h1 : match tr.base with | .local_ _ _ _ => True | .global _ => False) :
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    let c := cCtx wf crypto codec tr qy
    ∀ n, n ∈ markSlots (c.first.second.proposed) ↔
      n ∈ markSlots (ReplicatedLogServiceImplementation.marks
        (c.first.first.proposals ())
        (ReplicatedLogServiceImplementation.slotOf codec evt)
          (stepReqat wf codec evt qy (stepCtx (M := M) tr))) := by
  intro evt c
  rw [cCtx_marks wf crypto codec tr qy h1]
  apply markSlots_extra
  intro r hr
  rw [(proposals_shape wf crypto codec tr qy h1).2]
  exact stepReqat_slot wf codec evt qy (stepCtx (M := M) tr) r hr

theorem allMarks_key (props : List LogAPI.Proposal) (addressed : Option SeqNum)
    (reqat : Option (SeqNum × CoreAPI.Key))
    (keys : List CoreAPI.Key) (i : Nat)
    (h1 : i < (ReplicatedLogServiceImplementation.marks props addressed reqat ++
      ReplicatedLogServiceImplementation.extraMarks addressed
        reqat keys).length)
    (h2 : ((ReplicatedLogServiceImplementation.marks props addressed reqat ++
      ReplicatedLogServiceImplementation.extraMarks addressed reqat
        keys)[i]!).2.isSome = true) :
    let m := (ReplicatedLogServiceImplementation.marks props addressed reqat ++
      ReplicatedLogServiceImplementation.extraMarks addressed reqat keys)[i]!
    ∃ r, reqat = some r ∧ m.1 = r.1 ∧ (m.2.get! = r.2 ∨ m.2.get! ∈ keys) := by
  intro m
  change m.2.isSome = true at h2
  by_cases hi : i < (ReplicatedLogServiceImplementation.marks props addressed
      reqat).length
  · have he : m = (ReplicatedLogServiceImplementation.marks props addressed
        reqat)[i]! := by
      simp only [m]
      rw [getElem!_pos _ i h1, getElem!_pos _ i hi, List.getElem_append_left hi]
    rw [he] at h2 ⊢
    have := good_marks_key props addressed reqat i hi h2
    exact ⟨_, this, rfl, Or.inl rfl⟩
  · have hmem :
        m ∈ ReplicatedLogServiceImplementation.extraMarks addressed reqat
        keys := by
      simp only [m]
      rw [getElem!_pos _ i h1, List.getElem_append_right (by omega)]
      exact List.getElem_mem _
    obtain ⟨r, hr, -, hs, k, hk, hk2⟩ := extraMarks_mem _ _ _ m hmem
    refine ⟨r, hr, hs, Or.inr ?_⟩
    rw [hk2]; exact hk

theorem gl_proposed_int {Private Nonce : Type}
    (pcall : AbstractLog.PrivateCall Private)
    (d : Nat) (C : LogAPI.Context) (abs : AbstractLog.ExtraTransition Private)
        (n : SeqNum) (h : AbstractLog.DistinctSlots (C.proposals ())) :
    n ∈ AbstractLog.proposed pcall
        ({ base := .local_ d C .interrupt, abs := abs } : AbstractLog.Transition
            Private Nonce) ↔
      n ∈ AbstractLog.slotsOf (C.proposals ()) := by
  unfold AbstractLog.proposed
  simp only [false_or, h, not_true_eq_false, ↓reduceIte,
      Set.mem_ofPred_eq, and_true]

theorem gl_proposed_msg {Private Nonce : Type}
    (pcall : AbstractLog.PrivateCall Private)
    (d : Nat) (C : LogAPI.Context) (abs : AbstractLog.ExtraTransition Private)
        (n : SeqNum) (created src msg presigs)
    (h : AbstractLog.DistinctSlots (C.proposals ())) :
    n ∈ AbstractLog.proposed pcall
        ({ base := .local_ d C (.message created src msg presigs), abs :=
            abs } :
          AbstractLog.Transition Private Nonce) ↔
      n ∈ AbstractLog.slotsOf (C.proposals ()) ∧ pcall.slotx msg ≠ some n := by
  unfold AbstractLog.proposed
  simp only [false_or, h, not_true_eq_false, ↓reduceIte, Set.mem_ofPred_eq]

theorem gl_relabel_msg {Nonce : Type} (created src msg)
    (presigs : List (EnumeratedNetwork.Message × Nonce))
    (k : Prop) : relabel (.message created src msg presigs) k =
      if k then .message created src msg presigs else .interrupt := by
  unfold relabel; by_cases hk : k <;> simp [hk]

theorem gl_relabel_int {Nonce : Type} (k : Prop) :
    relabel (Nonce := Nonce) .interrupt k = .interrupt := by
  unfold relabel; simp

theorem good_marks_proposed {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true)
    (h3 : match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False)
    (h4 : InvarHelper wf pcall0 codec st)
    (h5 : match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False)
    (h6 : match qy with
      | some q => AbstractLog.DistinctSlots
          ((cCtx wf crypto codec tr q).first.first.proposals ())
      | none => False) :
    match qy with
    | some q =>
      let ltr := lTr wf pcall0 cparams crypto codec st tr qy
      let lpcall := pcall0.first.first (logCodec codec)
      let marks := (cCtx wf crypto codec tr q).first.second.proposed
      (match ltr.base with
       | .local_ _ lctx _ => lctx = (cCtx wf crypto codec tr q).first.first
       | .global _ => False) ∧
      ∀ n, n ∈ AbstractLog.proposed lpcall ltr ↔ n ∈ markSlots marks
    | none => True := by
  rcases tr with ⟨base, abs⟩
  cases base with
  | global g => exact h1.elim
  | local_ d ctx l =>
  cases qy with
  | none => simp at h2
  | some q =>
  have hCL :=
    child_labels_le wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, abs⟩
    (some q) trivial h1 rfl
  obtain ⟨hL, -⟩ := hCL
  have hM := cCtx_markSlots wf crypto codec ⟨.local_ d ctx l, abs⟩ q trivial
  have hLN := logNode_clauses wf pcall0 cparams crypto codec st d _ q h3 h1
  dsimp only at hL hM h5 h6 ⊢
  rw [hL]
  refine ⟨rfl, fun n => ?_⟩
  rw [hM, good_markSlots_is]
  have hslotx := hLN.2.2
  generalize (cCtx wf crypto codec
    { base := EnumeratedNetwork.Transition.local_ d ctx l, abs := abs } q).first.first
    = C at h6 ⊢
  cases l with
  | timeout t => exact absurd trivial h5
  | interrupt =>
    simp only [gl_relabel_int, gl_proposed_int _ _ _ _ _ h6,
      EnumeratedNetwork.transitionEvent, ReplicatedLogServiceImplementation.slotOf]
    simp
  | message created src msg presigs =>
    simp only [gl_relabel_msg]
    by_cases hk : IsLogMsg codec msg
    · have hks := logKey_is_slotOf codec
        (EnumeratedNetwork.transitionEvent crypto (EnumeratedNetwork.Transition.local_ d ctx
          (EnumeratedNetwork.LocalTransition.message created src msg presigs)))
              (by simp [EnumeratedNetwork.transitionEvent])
      simp only [EnumeratedNetwork.transitionEvent] at hks ⊢
      simp only [hk, ↓reduceIte, gl_proposed_msg _ _ _ _ _ _ _ _ _ h6, hslotx,
          hks]
    · simp only [hk, ↓reduceIte, gl_proposed_int _ _ _ _ _ h6,
        EnumeratedNetwork.transitionEvent, ReplicatedLogServiceImplementation.slotOf]
      unfold IsLogMsg at hk
      split
      · next h => simp only [h] at hk; exact absurd trivial hk
      · simp

theorem good_freshFrom_range (w : SeqNum → Bool) (num : SeqNum) (budget : Nat) :
    LogImplementation.freshFromHelper w num budget ≥ num ∧
    (∀ m, num ≤ m ∧ m < LogImplementation.freshFromHelper w num budget →
        w m = true) := by
  induction budget generalizing num with
  | zero => rw [LogImplementation.freshFromHelper]; simp
  | succ b ih =>
    rw [LogImplementation.freshFromHelper]
    simp only [Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
    by_cases hw : w num = true
    · simp only [hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨a, b⟩ := ih (num + 1)
      unfold SeqNum at *
      refine ⟨by omega, fun m hm => ?_⟩
      by_cases hm' : m = num
      · subst hm'; exact hw
      · exact b m ⟨by omega, hm.2⟩
    · simp only [hw, Bool.not_false, ↓reduceIte]
      simp at hw
      unfold SeqNum at *
      refine ⟨le_refl _, fun m hm => by omega⟩

theorem good_fresh_slot_w {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (id : NodeID) (evt : Event) (qy : Query)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h3 : (stepOm codec evt qy).isSome = true → (stepOm codec evt qy).get!.low ≤
        st.nodes[id]!.get!.first.second.first.ledger.exec)
    (hci : CoreInvar codec st := by core_invar) :
    let om := stepOm codec evt qy
    let fslot := stepFslot codec evt qy
    let mn := st.nodes[id]!.get!.first.second
    let xn := st.nodes[id]!.get!.first.second.first.ledger
    stepStart codec evt qy = xn.exec ∧
    fslot ≥ xn.exec ∧
    fslot ∉ mn.proposed ∧ fslot ∉ xn.log ∧
      ¬ (om.isSome = true ∧ fslot ∈ om.get!.m) ∧
    (∀ m, xn.exec ≤ m ∧ m < fslot →
      m ∈ mn.proposed ∨ m ∈ xn.log ∨ (om.isSome = true ∧ m ∈ om.get!.m)) := by
  dsimp only
  obtain ⟨-, ⟨-, -, -, -, -, qvh, lqv, -⟩⟩ :=
      query_parts wf pcall0 cparams crypto codec st id evt qy h1 h2
  obtain ⟨-, -, -, -, -, -, hwoken, hpend, -⟩ := qvh
  obtain ⟨-, -, -, -, -, hprog, hrec, hrc, -⟩ := lqv
  set om := stepOm codec evt qy with hom
  leaf_norm
  set mn := st.nodes[id]!.get!.first.second with hmn
  set xn := mn.first.ledger with hxn
  have hfs0 : stepFslot codec evt qy = LogImplementation.freshFromHelper
      (ReplicatedLogServiceImplementation.wokenOrMerged (mqy qy) om)
      (stepStart codec evt qy)
        (ReplicatedLogServiceImplementation.budgetWithin (mqy qy) om) :=
        rfl
  rw [hfs0]
  have hw : ∀ n, ReplicatedLogServiceImplementation.wokenOrMerged
      (mqy qy) om n = true ↔
      n ∈ mn.proposed ∨ n ∈ xn.log ∨ (om.isSome = true ∧ n ∈ om.get!.m) := by
    intro n
    simp only [ReplicatedLogServiceImplementation.wokenOrMerged,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    leaf_norm
    rw [hwoken, hrec, ← Dafny.Map.mem_iff_contains]
    simp [AbstractCoreReq.WokenAt, mn, xn, or_assoc]
  have hstart : stepStart codec evt qy = xn.exec := by
    simp only [stepStart]
    split
    next hs =>
      have := h3 hs
      simp only [ReplicatedLogServiceImplementation.max_, hprog]
      split
      · rfl
      next hc => exact le_antisymm this (not_lt.1 hc)
    · exact hprog
  set ws := mn.proposed ∪ xn.log.keys ∪
      (if om.isSome = true then om.get!.m.keys else ∅) with hws
  have hbud :
      ReplicatedLogServiceImplementation.budgetWithin (mqy qy) om =
      mn.proposed.card + xn.log.size + 1 +
        (if om.isSome = true then om.get!.m.size else 0) := by
    simp only [ReplicatedLogServiceImplementation.budgetWithin,
      ReplicatedLogServiceImplementation.budget]
    leaf_norm
    rw [hpend, hrc]
  have hcard : ws.card < ReplicatedLogServiceImplementation.budgetWithin
      (mqy qy) om := by
    rw [hbud]
    have h1' := Finset.card_union_le (mn.proposed ∪ xn.log.keys)
      (if om.isSome = true then om.get!.m.keys else ∅)
    have h2' := Finset.card_union_le mn.proposed xn.log.keys
    have hs : xn.log.size = xn.log.keys.card := rfl
    have h3' : (if om.isSome = true then om.get!.m.keys else ∅).card =
        (if om.isSome = true then om.get!.m.size else 0) := by
      split
      · rfl
      · rfl
    rw [hws]
    omega
  have hunw := freshFrom_unwoken
    (ReplicatedLogServiceImplementation.wokenOrMerged (mqy qy) om)
    ws (stepStart codec evt qy)
      (ReplicatedLogServiceImplementation.budgetWithin (mqy qy) om)
    (fun n hn => by
      rcases (hw n).1 hn.2 with h | h | h
      · simp only [hws, Finset.mem_union]; exact Or.inl (Or.inl h)
      · simp only [hws, Finset.mem_union, Dafny.Map.mem_keys]; exact
            Or.inl (Or.inr h)
      · simp only [hws, Finset.mem_union, h.1, ↓reduceIte, Dafny.Map.mem_keys]
        exact Or.inr h.2) hcard
  obtain ⟨r1, r2⟩ := good_freshFrom_range
    (ReplicatedLogServiceImplementation.wokenOrMerged (mqy qy) om)
    (stepStart codec evt qy)
      (ReplicatedLogServiceImplementation.budgetWithin (mqy qy) om)
  refine ⟨hstart, ?_⟩
  rw [hstart] at r1 r2 hunw ⊢
  refine ⟨r1, fun h => hunw ((hw _).2 (Or.inl h)),
    fun h => hunw ((hw _).2 (Or.inr (Or.inl h))), fun h =>
      hunw ((hw _).2 (Or.inr (Or.inr h))),
    fun m hm => (hw m).1 (r2 m hm)⟩

theorem good_l_sends {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (e : Nat)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true)
    (h3 : match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False)
    (h4 : InvarHelper wf pcall0 codec st)
    (h5 : match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False)
    (h6 : match qy with
      | some q => stepEpoch codec (EnumeratedNetwork.transitionEvent crypto tr.base) q = e
      | none => False)
    (h7 : (match tr.base with
        | .local_ dest _ _ => dest = AbstractLog.leaderOf (lSt st) e
        | .global _ => False) ∧
      AbstractLog.LeaderHonest (lSt st) e)
    (h8 : match qy with
      | some q => AbstractLog.DistinctSlots
          ((cCtx wf crypto codec tr q).first.first.proposals ())
      | none => False) :
    match tr.base, qy with
    | .local_ dest _ _, some q =>
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      let c := cCtx wf crypto codec tr q
      let marks := c.first.second.proposed
      let props := c.first.first.proposals ()
      let low := st.nodes[dest]!.get!.first.second.first.ledger.low
      (∀ n : SeqNum, n ≥ low →
        (Dafny.IMap.Mem st'.extra.first.first.sent (n, e) ↔
          (Dafny.IMap.Mem st.extra.first.first.sent (n, e) ∨
              n ∈ markSlots marks))) ∧
      (∀ k, Dafny.IMap.Mem st.extra.first.first.sent k ∧ k.1 ≥ low →
        Dafny.IMap.Mem st'.extra.first.first.sent k ∧
          (st'.extra.first.first.sent k).get! =
          (st.extra.first.first.sent k).get!) ∧
      (∀ n : SeqNum,
        n ∈ markSlots marks ∧ n ≥ low ∧
          ¬ Dafny.IMap.Mem st.extra.first.first.sent (n, e) →
        (st'.extra.first.first.sent (n, e)).get! =
          AbstractLog.proposalValue props n)
    | _, _ => True := by
  rcases tr with ⟨base, abs⟩
  cases base with
  | global g => exact h1.elim
  | local_ d ctx l =>
  cases qy with
  | none => simp at h2
  | some q =>
  have hMP := good_marks_proposed wf pcall0 cparams crypto codec st
    ⟨.local_ d ctx l, abs⟩ (some q) h1 h2 h3 h4 h5 h8
  have hLI :=
      good_log_is wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, abs⟩
      (some q) h1 h2 h3 h4
  have hS3 := cCtx_shape3 wf crypto codec ⟨.local_ d ctx l, abs⟩ q trivial
  have hCL := cCtx_low wf crypto codec ⟨.local_ d ctx l, abs⟩ q trivial
  obtain ⟨-, hqp⟩ := query_parts wf pcall0 cparams crypto codec st d _ q h3 h1
  have hqlow := (query_low_win wf pcall0 crypto codec st d _ q h3 h1).1
  dsimp only at hMP hLI hS3 h6 h7 hqlow ⊢
  obtain ⟨hctx, hprop⟩ := hMP
  obtain ⟨hext, hcs, hltr⟩ := hLI
  have hep : (cCtx wf crypto codec ⟨.local_ d ctx l, abs⟩ q).first.first.epoch =
      e := by rw [hS3.2.2.2.2.2.2.2.2]; exact h6
  have hlow : (cCtx wf crypto codec ⟨.local_ d ctx l, abs⟩ q).first.first.low =
      st.nodes[d]!.get!.first.second.first.ledger.low := by
    rw [hCL, hqlow]
  rw [hext]
  simp only [AbstractLog.nextExtra]
  have hHP :
      ∀ n, AbstractLog.HonestProposeAt (pcall0.first.first (logCodec codec))
      (lSt st)
      (lTr wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, abs⟩ (some q)) n
        e ↔
      n ∈ markSlots
        ((cCtx wf crypto codec ⟨.local_ d ctx l, abs⟩ q).first.second.proposed
          ) := by
    intro n
    rw [← hprop n]
    unfold AbstractLog.HonestProposeAt AbstractLog.ProposeAt
    rw [hltr]
    constructor
    · rintro ⟨⟨hp, -⟩, -, -⟩; exact hp
    · intro hp; exact ⟨⟨hp, hep⟩, h7.1, h7.2⟩
  have hS : (lSt st).extra.sent = st.extra.first.first.sent := rfl
  have hval : ∀ k : SeqNum × Nat,
      k.1 ≥ st.nodes[d]!.get!.first.second.first.ledger.low →
      AbstractLog.nextSent (pcall0.first.first (logCodec codec)) (lSt st)
      (lTr wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, abs⟩ (some q))
        k =
      if Dafny.IMap.Mem st.extra.first.first.sent k ∨
          AbstractLog.HonestProposeAt (pcall0.first.first (logCodec codec))
          (lSt st) (lTr wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, abs⟩
              (some q)) k.1 k.2
              then
        some (if Dafny.IMap.Mem st.extra.first.first.sent
            k then (st.extra.first.first.sent k).get! else
          AbstractLog.proposalValue
              ((cCtx wf crypto codec ⟨.local_ d ctx l, abs⟩
                  q).first.first.proposals ()) k.1)
      else none := by
    intro k hk
    have hnr : ¬ AbstractLog.Retires (pcall0.first.first (logCodec codec))
        (lSt st).time
        (lTr wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, abs⟩ (some q))
          k.1 := by
      rw [hltr]
      simp only [AbstractLog.Retires, hlow]
      intro h
      unfold SeqNum at *
      omega
    unfold AbstractLog.nextSent
    simp only [hnr, false_and, not_false_eq_true, true_or, and_true]
    rw [hS, hltr]
    rfl
  refine ⟨fun n hn => ?_, fun k hk => ?_, fun n hn => ?_⟩
  · simp only [Dafny.IMap.Mem]; rw [hval (n, e) hn]; simp only [hHP]
    split <;> rename_i hc <;> simpa [Dafny.IMap.Mem] using hc
  · simp only [Dafny.IMap.Mem]; rw [hval k hk.2]
    simp only [hk.1, true_or, ↓reduceIte, Option.isSome_some,
        Option.get!_some, true_and]
  · rw [hval (n, e) hn.2.1]
    simp only [hHP n, hn.1, or_true, ↓reduceIte, hn.2.2, Option.get!_some]

theorem good_l_props_pre {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src)
    (h3 : match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False) :
    match qy with
    | some q =>
      let evt := EnumeratedNetwork.transitionEvent crypto tr.base
      let mc := mqy q
      let xc := mqy q
      let e := maxEpoch st
      let mn := st.nodes[gLeader st]!.get!.first.second
      (stepAdopting codec evt q).isNone = true ∧
      stepEpoch codec evt q = e ∧
      mc.epoch () = e ∧ mc.ecert () = mn.ecert ∧
      mc.leads e = true ∧
      ¬ ReplicatedLogServiceImplementation.stop q.second (stepTop codec evt q)
        (voting codec evt q) e = true ∧
      mc.heldBatch (stepExpected wf codec evt q (stepCheck tr)) =
        AbstractCoreReq.proposables mn.second (stepExpected wf codec evt q (stepCheck tr)) 0 ∧
      (∀ s : NodeID, xc.expected s = ExecutionLedger.expected
          st.nodes[gLeader st]!.get!.first.second.first.ledger s) ∧
      (∀ s : NodeID, stepExpected wf codec evt q (stepCheck tr) s =
          ExecutionLedger.expected
            (ExecutionLedger.step wf (issuers st) (period st)
              st.nodes[gLeader st]!.get!.first.second.first.ledger
                (decision codec evt q (stepCheck tr))
              (match evt with | .message _ _ => true | _ => false)).1 s)
    | none => True := by
  have h1c := h1
  obtain ⟨⟨⟨hinv, hqv, -⟩, -, -⟩, ⟨-, -, -, hvote, -⟩, hloc, -, -⟩ := h1
  obtain ⟨hqs, hqp⟩ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy hqv hloc
  rcases tr with ⟨base, abs⟩
  cases base with
  | global g => exact hloc.elim
  | local_ d ctx l =>
  cases qy with
  | none => simp at hqs
  | some q =>
  have hNA :=
    good_l_no_adopt wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, abs⟩
    (some q) src at_ cnt h1c h2 h3
  have hNS :=
    good_no_stop wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, abs⟩
    (some q) hloc hqs hqp hinv hvote
  dsimp only at hNA hNS hqp h2 ⊢
  obtain ⟨hna, -, -, -, -, hmn⟩ := hNA
  obtain ⟨hd, -⟩ := h2
  subst hd
  obtain ⟨-, ⟨-, -, -, -, -, qvh, lqv, -⟩⟩ :=
    query_parts wf pcall0 cparams crypto codec st _ _ q hqp hloc
  obtain ⟨hep, hec, -, -, -, hleads, -, -, hheld, -⟩ := qvh
  have lqv' := lqv
  obtain ⟨-, -, hexp, -⟩ := lqv
  have hep' : q.first.second.second.epoch () = maxEpoch st := by rw [hep]; exact hmn
  have hse : stepEpoch codec
      (EnumeratedNetwork.transitionEvent crypto
          (EnumeratedNetwork.Transition.local_ (gLeader st) ctx l)) q = maxEpoch
      st := by
    simp only [stepEpoch]; simp only [Option.isNone_iff_eq_none] at hna
    simp only [hna, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hep']
  have hxs := xc_step_facts wf (issuers st) (period st) (gLeader st)
    st.nodes[gLeader st]!.get!.first.second.first.ledger
    (decision codec (EnumeratedNetwork.transitionEvent crypto
        (EnumeratedNetwork.Transition.local_ (gLeader st) ctx l)) q
          ctx.checkRequest)
    (match EnumeratedNetwork.transitionEvent crypto
        (EnumeratedNetwork.Transition.local_ (gLeader st) ctx l) with
      | .message _ _ => true | _ => false) q lqv'
  refine ⟨hna, hse, hep', hec, ?_, ?_, hheld _, hexp, fun s => hxs.2.1 s⟩
  · rw [mqy_leads, hleads]; simp only [decide_eq_true_eq]
    rw [crSt_length]; rfl
  · exact hNS

theorem glf_evt_nt {Nonce : Type} (crypto : Cryptosystem Nonce) (d : Nat)
    (ctx : ReplicatedLogServiceAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : ¬ (match l with | .timeout _ => True | _ => False)) :
    ∀ t, EnumeratedNetwork.transitionEvent crypto (.local_ d ctx l) ≠ .timeout t := by
  intro t
  cases l with
  | timeout t' => exact absurd trivial h
  | _ => simp [EnumeratedNetwork.transitionEvent]

theorem glf_stepLeads {M : Type} (codec : Codec.Bytes (Message M))
    (evt : Event) (q : Query) (e : Nat) (hnt : ∀ t, evt ≠ .timeout t)
    (hE : stepEpoch codec evt q = e) (hl : q.first.second.second.leads e = true)
    (hs : ¬ ReplicatedLogServiceImplementation.stop q.second
      (stepTop codec evt q)
      (voting codec evt q) e = true) : stepLeads codec evt q = true := by
  unfold stepLeads
  simp only [hE, hl, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
  refine ⟨?_, by simpa using hs⟩
  cases evt with
  | timeout t => exact absurd rfl (hnt t)
  | _ => simp

theorem glf_stepOm_is {M : Type} (codec : Codec.Bytes (Message M))
    (evt : Event) (q : Query) (hL : stepLeads codec evt q = true)
    (hA : (stepAdopting codec evt q).isNone = true) :
    stepOm codec evt q = edgeMerge q (stepEpoch codec evt q)
    (q.first.second.second.ecert ()) := by
  unfold stepOm stepEcert
  simp only [hL, Bool.true_or, ↓reduceIte, edgeMerge]
  rw [Option.isNone_iff_eq_none] at hA
  simp [hA]

theorem glf_leaderOf {P1 P2 P4 : Type} (st : State P1 P2 P4) (h : GoodInvar st)
    (hL : gLeader st < st.nodes.length ∧ st.nodes[gLeader st]!.isSome = true) :
    gLeader st = AbstractLog.leaderOf (lSt st) (maxEpoch st) ∧
      AbstractLog.LeaderHonest (lSt st) (maxEpoch st) := by
  have hNH := nodes_honest st
  have hEq : gLeader st = AbstractLog.leaderOf (lSt st) (maxEpoch st) := by
    unfold AbstractLog.leaderOf gLeader
    rw [hNH.1.1]
    exact congrArg
        (fun x => ProtocolDefinitions.leader x st.nodes.length (maxEpoch st))
        h.1.symm
  refine ⟨hEq, ?_⟩
  rw [AbstractLog.leaderHonest_iff]
  rw [← hEq, hNH.1.1, (hNH.2.1 _ hL.1).1]
  exact hL

theorem glf_good_l_stepOm_k {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (src at_ : NodeID)
    (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src)
    (h3 : match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False)
    (hC : ¬ GSC pcall0 codec st src) :
    qy.isSome = true ∧
    match qy with
    | some q =>
      let evt := (EnumeratedNetwork.transitionEvent crypto tr.base)
      let mn := st.nodes[gLeader st]!.get!.first.second
      let om := stepOm codec evt q
      stepLeads codec evt q = true ∧
      om = stateMerge (pcall0.second (epochCodec codec)) st.extra.second.priv
          (maxEpoch st) mn.ecert ∧
      mn.ledger.low ≤ mn.ledger.exec ∧
      (om.isSome = true → om.get!.low ≤ mn.ledger.low) ∧
      stepLimit codec evt q = win st ∧
      stepKraise codec evt q = false
    | none => True := by
  have hQ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy h1.1.1.2.1 h1.2.2.1
  have hPre :=
      good_l_props_pre wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 h3
  have hL : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨h1.2.1.1.2.2.1, h1.2.1.1.2.2.2.1⟩
  have hinv := h1.1.1.1
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨d, ctx, l⟩
  · exact h2.1.elim
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hQ.1
  refine ⟨rfl, ?_⟩
  have hd : d = gLeader st := h2.1
  subst hd
  have hqyp := hQ.2
  dsimp only at hqyp hPre h3 ⊢
  obtain ⟨hAd, hEp, hmcE, hmcEc, hleads, hstop, -⟩ := hPre
  have hSP :=
      step_checks_pointwise wf pcall0 cparams crypto codec st _ _ q hqyp hL
  have hnt := glf_evt_nt crypto (gLeader st) ctx l h3
  have hLd := glf_stepLeads codec _ q _ hnt hEp hleads hstop
  have hOm := glf_stepOm_is codec _ q hLd hAd
  leaf_norm at hEp hSP hmcEc
  rw [hEp, hmcEc, hSP.2.1] at hOm
  have hEcI : EcertInvar pcall0 codec st := hinv.2.2.2.2.2.2.2.1
  have hNO : NodesOk wf st := hinv.2.2.2.1
  have hlx := ((hNO (gLeader st) hL).1).2.2.2.1
  have hmE : st.nodes[gLeader st]!.get!.first.second.second.epoch = maxEpoch st :=
    le_antisymm ((maxEpoch_is st _ hL).1 _ hL) (Nat.le_of_not_lt h2.2)
  obtain ⟨hlow, -, -, -, hwin, -⟩ :=
    (query_leaf_parts wf pcall0 crypto codec st _ _ q hqyp hL).1.2.1
  have homl : (stepOm codec (EnumeratedNetwork.transitionEvent crypto
      (.local_ (gLeader st) ctx l)) q).isSome = true →
      (stepOm codec (EnumeratedNetwork.transitionEvent crypto
        (.local_ (gLeader st) ctx l)) q).get!.low ≤
        st.nodes[gLeader st]!.get!.first.second.first.ledger.low := by
    rw [hOm]
    intro hs
    rcases Nat.eq_zero_or_pos (maxEpoch st) with he | he
    · have hec := (hEcI _ hL).1 (hmE.trans he)
      rw [hec, he]
      simp [stateMerge, AbstractEpochs.mergeOf]
    · have hCG := h1.2.1.2.2.2.2.2.2.1
      simp only [CGStages, h2.2, hC, ↓reduceIte] at hCG
      exact (hCG.2.2.1 ⟨he, hs⟩).1
  refine ⟨hLd, hOm, hlx, homl, ?_,
    stepKraise_false_of_low _ _ _ (fun hs => by rw [hlow]; exact homl hs)⟩
  · have hw : (lmSt st).extra.params.window = st.extra.first.second.second.params.window :=
      congrArg (·.window) (core_params_agree codec st _ hL)
    rw [(stepKlead_of_low _ _ _ (fun hs => by rw [hlow]; exact homl hs)).2.2.1]
    simp only [win, rLo, hlow, hwin, hw]

theorem glf_good_l_stepOm {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (src at_ : NodeID)
    (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src)
    (h3 : match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False)
    (hC : ¬ GSC pcall0 codec st src) :
    qy.isSome = true ∧
    match qy with
    | some q =>
      let evt := (EnumeratedNetwork.transitionEvent crypto tr.base)
      let mn := st.nodes[gLeader st]!.get!.first.second
      let om := stepOm codec evt q
      stepLeads codec evt q = true ∧
      om = stateMerge (pcall0.second (epochCodec codec)) st.extra.second.priv
          (maxEpoch st) mn.ecert ∧
      mn.ledger.low ≤ mn.ledger.exec ∧
      (om.isSome = true → om.get!.low ≤ mn.ledger.low) ∧
      stepLimit codec evt q = win st
    | none => True := by
  have h := glf_good_l_stepOm_k wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 h3 hC
  refine ⟨h.1, ?_⟩
  obtain ⟨hs, h⟩ := h
  revert h
  cases qy with
  | none => intro _; trivial
  | some q => exact fun ⟨a, b, c, d, e, _⟩ => ⟨a, b, c, d, e⟩

theorem glf_good_l_kraise {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (q : Query) (src at_ : NodeID)
    (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr (some q) src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src)
    (h3 : match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False)
    (hC : ¬ GSC pcall0 codec st src) :
    stepKraise codec (EnumeratedNetwork.transitionEvent crypto tr.base) q = false :=
  (glf_good_l_stepOm_k wf pcall0 cparams crypto codec st tr (some q) src at_ cnt
    h1 h2 h3 hC).2.2.2.2.2.2

theorem proposed_slot_gsl {Private Nonce : Type}
    (pcall : AbstractLog.PrivateCall Private)
    (d : Nat) (C : LogAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractLog.ExtraTransition Private) (n : SeqNum)
    (h : n ∈ AbstractLog.proposed pcall
      ({ base := .local_ d C l, abs := abs } : AbstractLog.Transition
          Private Nonce)) :
    n ∈ AbstractLog.slotsOf (C.proposals ()) := by
  unfold AbstractLog.proposed at h
  simp only at h
  by_cases hd : AbstractLog.DistinctSlots (C.proposals ())
  · cases l <;>
        simp [hd, Set.mem_ofPred_eq] at h <;> first | exact h | exact h.1
  · cases l <;> simp [hd] at h

theorem gl_adopting_timeout {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (id : NodeID) (t : Time) (q : Query) (h1 :
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
      crypto codec pcall0) st id (.timeout t) q)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (hci : CoreInvar codec st := by core_invar) :
    stepAdopting codec (.timeout t) q = none := by
  have hparts := query_parts wf pcall0 cparams crypto codec st id _ q h1 h2
  obtain ⟨-, -, -, -, -, -, -, -, hEP⟩ := hparts
  have hHon := nodes_honest st
  have hcond : id < (eSt st).nodes.length ∧ (eSt st).nodes[id]!.isSome = true :=
    ⟨hHon.1.2.2 ▸ h2.1, ((hHon.2.1 id h2.1).2.2).trans h2.2⟩
  simp only [AbstractEpochs.QueryValid, ifHonest_eq_ite_get!, hcond, and_self,
      ↓reduceIte] at hEP
  have hnow := hEP.2.2.2.2.2.2.2.2.2
      (ReplicatedLogServiceImplementation.checkSummary q.first.first
      (mqy q))
  have hnone : q.second.nowCertificate
      (ReplicatedLogServiceImplementation.checkSummary q.first.first
      (mqy q)) = none := by
    cases hn : q.second.nowCertificate
        (ReplicatedLogServiceImplementation.checkSummary q.first.first
        (mqy q)) with
    | none => rfl
    | some x =>
      rw [hn] at hnow
      exact (hnow.2.1 rfl).elim
  simp only [stepAdopting, ReplicatedLogServiceImplementation.adopting, hnone,
    Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    ReplicatedLogServiceImplementation.learnedCert,
      ReplicatedLogServiceImplementation.clientMessage]
  simp

theorem l_sends_w3 {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src)
    (h3 : CGWinFacts wf pcall0 codec st src at_)
    (hC : ¬ GSC pcall0 codec st src) :
    ∀ n : SeqNum, Dafny.IMap.Mem (nextState wf pcall0 cparams crypto codec st tr
          qy).extra.first.first.sent (n, maxEpoch st) → n < win st := by
  have hglf := fun (hto : match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False) =>
    glf_good_l_stepOm_k wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
      hto hC
  have h1c := h1
  obtain ⟨hctx, hcg, hloc, -, -⟩ := h1c
  have hGC :=
      good_common wf pcall0 cparams crypto codec st tr qy src at_ cnt hctx hcg hloc
  dsimp only at hGC
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hnew, -⟩ := hGC
  have hctx' := hctx
  obtain ⟨⟨hinv, hqv, -⟩, -, -⟩ := hctx'
  obtain ⟨hqs, hq⟩ :=
      qy_local_gs wf pcall0 cparams crypto codec st tr qy hqv hloc
  have hLI := good_log_is wf pcall0 cparams crypto codec st tr qy hloc hqs
    (qy_match_gs wf pcall0 cparams crypto codec st tr qy hloc hqs hq) hinv
  have hw2 := h3.2.1
  intro n hn
  by_cases hold : Dafny.IMap.Mem st.extra.first.first.sent (n, maxEpoch st)
  · exact hw2 n hold
  have hp := hnew n ⟨hn, hold⟩
  obtain ⟨hd, -⟩ := h2
  revert hd hp hLI hloc hq hqs hglf
  rcases tr with ⟨base, abs⟩
  cases base with
  | global _ => intro _ h; exact h.elim
  | local_ d ctx l =>
    cases qy with
    | none => intro _ _ hqs; simp at hqs
    | some q =>
      intro hglf hloc hqs hq hLI hp hd
      simp only at hd hLI
      subst hd
      have hq' := hq _ ctx l q rfl rfl
      have hlim : stepLimit codec (EnumeratedNetwork.transitionEvent crypto
          (.local_ (gLeader st) ctx l)) q = win st := by
        by_cases hto : (match l with | .timeout _ => True | _ => False)
        ·
          cases l with
          | timeout t =>
            have hA := gl_adopting_timeout wf pcall0 cparams crypto codec st
              (gLeader st) t q hq' hloc
            have hOm : stepOm codec (EnumeratedNetwork.transitionEvent crypto
                (.local_ (gLeader st) ctx (.timeout t))) q = none := by
              simp only [EnumeratedNetwork.transitionEvent] at hA ⊢
              simp [stepOm, stepLeads, hA]
            obtain ⟨hlo, hwin⟩ :=
              query_low_win wf pcall0 crypto codec st _ _ q hq' hloc
            rw [(stepKlead_of_low _ _ _ (fun hs => by
              rw [hOm] at hs; exact absurd hs (by simp))).2.2.1]
            simp only [win, rLo, hlo, hwin]
          | _ => exact hto.elim
        · exact (hglf hto).2.2.2.2.2.1
      obtain ⟨-, -, hltr⟩ := hLI
      unfold AbstractLog.HonestProposeAt AbstractLog.ProposeAt at hp
      rw [hltr] at hp
      obtain ⟨⟨hpr, -⟩, -⟩ := hp
      have hsl := proposed_slot_gsl _ _ _ _ _ _ hpr
      obtain ⟨i, hi, hie⟩ := hsl
      have hbl := proposals_below_limit wf crypto codec
        (⟨.local_ (gLeader st) ctx l, abs⟩ : Transition P1 P2 P4 Nonce) q
          trivial i hi
      rw [hie] at hbl
      rw [hlim] at hbl
      exact hbl

theorem gl_relabel_to {Nonce : Type} (t : Time) (k : Prop) :
    relabel (Nonce := Nonce) (.timeout t) k = .timeout t := by
  unfold relabel; simp

theorem gl_proposed_to {Private Nonce : Type}
    (pcall : AbstractLog.PrivateCall Private)
    (d : Nat) (C : LogAPI.Context) (abs : AbstractLog.ExtraTransition Private)
    (n : SeqNum) (t : Time) :
    n ∉ AbstractLog.proposed pcall
        ({ base := .local_ d C (.timeout t), abs := abs } :
            AbstractLog.Transition Private Nonce) := by
  unfold AbstractLog.proposed
  simp only [true_or, ↓reduceIte, Set.mem_empty_iff_false, not_false_eq_true]

private theorem good_cgSent_step_gs {P1 P2 P4 : Type}
    (wf : Runtime.Message → Bool) (st st' : State P1 P2 P4)
    (src at_ : NodeID) (X : Finset SeqNum)
    (h1 : GBase st src at_ ∧ GBase st' src at_) (h2 : CGSent wf st src)
    (h3 : maxEpoch st' = maxEpoch st ∧ gLeader st' = gLeader st)
    (h4 : gLeader st < st.nodes.length ∧ st.nodes[gLeader st]!.isSome = true)
    (h5 : gLeader st < st'.nodes.length ∧ st'.nodes[gLeader st]!.isSome = true)
    (h6 : st'.nodes[gLeader st]!.get!.first.second.first.ledger.low ≥
        st.nodes[gLeader st]!.get!.first.second.first.ledger.low)
    (h7 : st'.nodes[gLeader st]!.get!.first.second.second.proposed =
      keptAbove (st.nodes[gLeader st]!.get!.first.second.second.proposed ∪ X)
        st.nodes[gLeader st]!.get!.first.second.first.ledger.low
        st'.nodes[gLeader st]!.get!.first.second.first.ledger.low) (h8 : ∀ n : SeqNum,
      n ≥ st.nodes[gLeader st]!.get!.first.second.first.ledger.low →
      (Dafny.IMap.Mem st'.extra.first.first.sent (n, maxEpoch st) ↔
        (Dafny.IMap.Mem st.extra.first.first.sent (n, maxEpoch st) ∨ n ∈ X))) :
    CGSent wf st' src := by
  obtain ⟨hE, hL⟩ := h3
  unfold CGSent at h2 ⊢
  dsimp only at h2 ⊢
  rw [hE, hL]
  intro n hn
  have hn0 : n ≥ st.nodes[gLeader st]!.get!.first.second.first.ledger.low :=
      le_trans h6 hn
  leaf_norm
  rw [h8 n hn0, h2 n hn0, h7, keptAbove]
  split
  · simp only [Finset.mem_filter, Finset.mem_union, hn, and_true]
  · simp only [Finset.mem_union]

private theorem good_l_sent_fin_gs {P1 P2 P4 : Type}
    (wf : Runtime.Message → Bool) (st st' : State P1 P2 P4)
    (src at_ : NodeID) (X : Finset SeqNum)
    (h1 : GBase st src at_ ∧ ¬ GS5 st src ∧ GBase st' src at_ ∧ CGSent wf st src)
    (h2 : maxEpoch st' = maxEpoch st ∧ gLeader st' = gLeader st)
    (h3 : gLeader st < st.nodes.length ∧ st.nodes[gLeader st]!.isSome = true)
    (h4 : st'.nodes.length = st.nodes.length ∧
        st'.nodes[gLeader st]!.isSome = true)
    (h5 : srcSlot wf st' src at_ = srcSlot wf st src at_)
    (h6 : ∀ m, HasSlot st.nodes[gLeader st]!.get!.first.second.first.ledger m →
        HasSlot st'.nodes[gLeader st]!.get!.first.second.first.ledger m)
    (h7 : st'.nodes[gLeader st]!.get!.first.second.second.epoch ≥
        st.nodes[gLeader st]!.get!.first.second.second.epoch)
    (h8 : st'.nodes[gLeader st]!.get!.first.second.first.ledger.low ≥
        st.nodes[gLeader st]!.get!.first.second.first.ledger.low)
    (h9 : st'.nodes[gLeader st]!.get!.first.second.second.proposed =
      keptAbove (st.nodes[gLeader st]!.get!.first.second.second.proposed ∪ X)
        st.nodes[gLeader st]!.get!.first.second.first.ledger.low
        st'.nodes[gLeader st]!.get!.first.second.first.ledger.low)
    (h10 : ∀ n : SeqNum,
      n ≥ st.nodes[gLeader st]!.get!.first.second.first.ledger.low →
      (Dafny.IMap.Mem st'.extra.first.first.sent (n, maxEpoch st) ↔
        (Dafny.IMap.Mem st.extra.first.first.sent (n, maxEpoch st) ∨ n ∈ X))) :
    ¬ GS5 st' src ∧ gMissing wf st' src at_ ⊆ gMissing wf st src at_ ∧
    CGSent wf st' src ∧
    (∀ n, n ∈ st.nodes[gLeader st]!.get!.first.second.second.proposed ∧
        n ≥ st'.nodes[gLeader st]!.get!.first.second.first.ledger.low →
        n ∈ st'.nodes[gLeader st]!.get!.first.second.second.proposed) := by
  obtain ⟨hb, h5s, hb', hcs⟩ := h1
  obtain ⟨hE, hL⟩ := h2
  refine ⟨?_, ?_, good_cgSent_step_gs wf st st' src at_ X ⟨hb, hb'⟩ hcs ⟨hE, hL⟩ h3
    ⟨h4.1 ▸ h3.1, h4.2⟩ h8 h9 h10, ?_⟩
  · simp only [GS5, not_lt, hL, hE] at h5s ⊢
    exact le_trans h5s h7
  · intro m hm
    simp only [gMissing, hL, Finset.mem_filter, Finset.mem_range, h5] at hm ⊢
    exact ⟨hm.1, fun h => hm.2 (h6 m h)⟩
  · intro n ⟨hn, hlo⟩
    rw [h9, keptAbove]
    split
    · exact Finset.mem_filter.2 ⟨Finset.mem_union_left _ hn, hlo⟩
    · exact Finset.mem_union_left _ hn

private theorem good_l_sends_tgs {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (e : Nat)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true)
    (h3 : match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False)
    (h4 : InvarHelper wf pcall0 codec st)
    (h5 : match tr.base with
      | .local_ _ _ l => (match l with | .timeout _ => True | _ => False)
      | .global _ => False) :
    match tr.base with
    | .local_ dest _ _ =>
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      let low := st.nodes[dest]!.get!.first.second.first.ledger.low
      ∀ n : SeqNum, n ≥ low →
        (Dafny.IMap.Mem st'.extra.first.first.sent (n, e) ↔
            Dafny.IMap.Mem st.extra.first.first.sent (n, e))
    | .global _ => True := by
  rcases tr with ⟨base, abs⟩
  cases base with
  | global g => exact h1.elim
  | local_ d ctx l =>
  cases qy with
  | none => simp at h2
  | some q =>
  cases l with
  | interrupt => exact absurd h5 id
  | message _ _ _ _ => exact absurd h5 id
  | timeout t =>
  have hLI := good_log_is wf pcall0 cparams crypto codec st
    ⟨.local_ d ctx (.timeout t), abs⟩ (some q) h1 h2 h3 h4
  have hCL :=
      cCtx_low wf crypto codec ⟨.local_ d ctx (.timeout t), abs⟩ q trivial
  obtain ⟨-, hqp⟩ := query_parts wf pcall0 cparams crypto codec st d _ q h3 h1
  have hqlow := (query_low_win wf pcall0 crypto codec st d _ q h3 h1).1
  dsimp only at hLI hqlow ⊢
  obtain ⟨hext, hcs, hltr⟩ := hLI
  rw [gl_relabel_to] at hltr
  have hlow : (cCtx wf crypto codec ⟨.local_ d ctx (.timeout t), abs⟩
      q).first.first.low = st.nodes[d]!.get!.first.second.first.ledger.low := by
    rw [hCL, hqlow]
  intro n hn
  rw [hext]
  simp only [AbstractLog.nextExtra]
  have hnr :
      ¬ AbstractLog.Retires (pcall0.first.first (logCodec codec)) (lSt st).time
      (lTr wf pcall0 cparams crypto codec st ⟨.local_ d ctx (.timeout t), abs⟩
          (some q)) n := by
    rw [hltr]
    simp only [AbstractLog.Retires, hlow]
    intro h
    unfold SeqNum at *
    omega
  have hnp : ¬ AbstractLog.HonestProposeAt (pcall0.first.first (logCodec codec))
      (lSt st)
      (lTr wf pcall0 cparams crypto codec st ⟨.local_ d ctx (.timeout t), abs⟩
          (some q)) n e := by
    unfold AbstractLog.HonestProposeAt AbstractLog.ProposeAt
    rw [hltr]
    rintro ⟨⟨hp, -⟩, -⟩
    exact gl_proposed_to _ _ _ _ _ _ hp
  have hS : (lSt st).extra.sent = st.extra.first.first.sent := rfl
  unfold AbstractLog.nextSent
  simp only [hnr, hnp, false_and, not_false_eq_true, true_or,
    and_true, or_false, hS, Dafny.IMap.Mem]
  split <;> simp_all

private theorem good_l_sent_xtgs {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (src at_ : NodeID)
    (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src)
    (h3 : match tr.base with
      | .local_ _ _ l => (match l with | .timeout _ => True | _ => False)
      | .global _ => False) :
    ∃ X : Finset SeqNum, X = ∅ ∧
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      let l := gLeader st
      let mn := st.nodes[l]!.get!.first.second
      st'.nodes.length = st.nodes.length ∧ st'.nodes[l]!.isSome = true ∧
      st'.nodes[l]!.get!.first.second.second.proposed =
        keptAbove (mn.proposed ∪ X) mn.ledger.low
          st'.nodes[l]!.get!.first.second.first.ledger.low ∧
      (∀ n : SeqNum, n ≥ mn.ledger.low →
        (Dafny.IMap.Mem st'.extra.first.first.sent (n, maxEpoch st) ↔
          (Dafny.IMap.Mem st.extra.first.first.sent (n, maxEpoch st) ∨
              n ∈ X))) := by
  obtain ⟨⟨⟨hinv, hqv, -⟩, -, -⟩, -, hloc, -, -⟩ := h1
  obtain ⟨hqs, hqp⟩ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy hqv hloc
  rcases tr with ⟨base, abs⟩
  cases base with
  | global g => exact hloc.elim
  | local_ d ctx l =>
  cases l with
  | interrupt => exact absurd h3 id
  | message _ _ _ _ => exact absurd h3 id
  | timeout t =>
  cases qy with
  | none => simp at hqs
  | some q =>
  obtain ⟨hd, -⟩ := h2
  simp only at hd
  subst hd
  have hML := mc_lead_shape wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx (.timeout t), abs⟩ (some q) hloc hqs hqp hinv
  have hXC := xc_local (hcore := by core_step_ok) wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx (.timeout t), abs⟩ (some q) hloc hqs
  have hST := good_l_sends_tgs wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx (.timeout t), abs⟩ (some q) (maxEpoch st) hloc
      hqs hqp hinv h3
  simp only [EnumeratedNetwork.transitionEvent] at hML hXC hST
  obtain ⟨hlen, hsome, hto, -, -⟩ := hML
  obtain ⟨-, hxl⟩ := hXC
  obtain ⟨-, -, hprop⟩ := hto trivial
  have hledger := (hxl _ hloc).2
  simp only [not_true_eq_false, and_false, ↓reduceIte] at hledger
  refine ⟨∅, rfl, hlen, hsome, ?_, fun n hn => ?_⟩
  · leaf_norm at hledger hprop
    rw [hprop, hledger, keptAbove]
    simp
  · rw [hST n hn]; simp

private theorem good_l_sent_xmgs {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (src at_ : NodeID)
    (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src)
    (h3 : match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False) :
    ∃ X : Finset SeqNum,
      (match qy with
       | some q => X =
           markSlots ((cCtx wf crypto codec tr q).first.second.proposed)
       | none => True) ∧
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      let l := gLeader st
      let mn := st.nodes[l]!.get!.first.second
      st'.nodes.length = st.nodes.length ∧ st'.nodes[l]!.isSome = true ∧
      st'.nodes[l]!.get!.first.second.second.proposed =
        keptAbove (mn.proposed ∪ X) mn.ledger.low
          st'.nodes[l]!.get!.first.second.first.ledger.low ∧
      (∀ n : SeqNum, n ≥ mn.ledger.low →
        (Dafny.IMap.Mem st'.extra.first.first.sent (n, maxEpoch st) ↔
          (Dafny.IMap.Mem st.extra.first.first.sent (n, maxEpoch st) ∨
              n ∈ X))) := by
  have h1c := h1
  obtain ⟨⟨⟨hinv, hqv, -⟩, -, -⟩, ⟨hgb, -⟩, hloc, -, -⟩ := h1
  obtain ⟨hqs, hqp⟩ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy hqv hloc
  rcases tr with ⟨base, abs⟩
  cases base with
  | global g => exact hloc.elim
  | local_ d ctx l =>
  cases qy with
  | none => simp at hqs
  | some q =>
  obtain ⟨hd, hn5⟩ := h2
  simp only at hd
  subst hd
  have hML := mc_lead_shape wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx l, abs⟩ (some q) hloc hqs hqp hinv
  have hPP := good_l_props_pre wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx l, abs⟩ (some q) src at_ cnt h1c ⟨rfl, hn5⟩ h3
  have hdist := lead_props_distinct wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx l, abs⟩ (some q) ⟨hloc, hqs⟩ hqp
  dsimp only at hPP hdist hML
  obtain ⟨hna, hse, -⟩ := hPP
  have hLh : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨hgb.2.2.1, hgb.2.2.2.1⟩
  obtain ⟨⟨hlL, -, -⟩, hsomeN, -⟩ := nodes_honest st
  have hgi : GoodInvar st := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hinv; exact h
  have hLO : gLeader st = AbstractLog.leaderOf (lSt st) (maxEpoch st) := by
    unfold gLeader AbstractLog.leaderOf; rw [hlL]
    exact congrArg
        (fun x => ProtocolDefinitions.leader x st.nodes.length (maxEpoch st))
        hgi.1.symm
  have hLH : AbstractLog.LeaderHonest (lSt st) (maxEpoch st) := by
    rw [AbstractLog.leaderHonest_iff]; rw
        [← hLO, hlL, (hsomeN _ hLh.1).1]; exact hLh
  have hLS := good_l_sends wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx l, abs⟩
    (some q) (maxEpoch st) hloc hqs hqp hinv h3 hse ⟨hLO, hLH⟩ hdist
  dsimp only at hLS
  obtain ⟨hLS1, -, -⟩ := hLS
  obtain ⟨hlen, hsome, -, hMN, -⟩ := hML
  obtain ⟨-, -, hpr⟩ :=
      hMN ⟨by revert h3; cases l <;> simp [EnumeratedNetwork.transitionEvent], hna⟩
  exact ⟨_, rfl, hlen, hsome, hpr, hLS1⟩

private theorem good_l_sent_xgs {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (src at_ : NodeID)
    (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src) :
    ∃ X : Finset SeqNum,
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      let l := gLeader st
      let mn := st.nodes[l]!.get!.first.second
      st'.nodes.length = st.nodes.length ∧ st'.nodes[l]!.isSome = true ∧
      st'.nodes[l]!.get!.first.second.second.proposed =
        keptAbove (mn.proposed ∪ X) mn.ledger.low
          st'.nodes[l]!.get!.first.second.first.ledger.low ∧
      (∀ n : SeqNum, n ≥ mn.ledger.low →
        (Dafny.IMap.Mem st'.extra.first.first.sent (n, maxEpoch st) ↔
          (Dafny.IMap.Mem st.extra.first.first.sent (n, maxEpoch st) ∨
              n ∈ X))) := by
  by_cases hT : match tr.base with
      | .local_ _ _ l => (match l with | .timeout _ => True | _ => False)
      | .global _ => False
  · obtain ⟨X, -, hX⟩ :=
        good_l_sent_xtgs wf pcall0 cparams crypto codec st tr qy
        src at_ cnt h1 h2 hT
    exact ⟨X, hX⟩
  · have h3 : match tr.base with
        | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
        | .global _ => False := by
      have hloc := h1.2.2.1
      revert hT hloc
      rcases tr.base with g | ⟨_, _, l⟩
      · simp
      · intro hT _; exact hT
    obtain ⟨X, -, hX⟩ :=
        good_l_sent_xmgs wf pcall0 cparams crypto codec st tr qy
        src at_ cnt h1 h2 h3
    exact ⟨X, hX⟩

theorem good_l_sent {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    GBase st' src at_ ∧
    ¬ GS5 st' src ∧
    gMissing wf st' src at_ ⊆ gMissing wf st src at_ ∧
    CGSent wf st' src ∧
    st'.nodes.length = st.nodes.length ∧ st'.nodes[gLeader st]!.isSome = true ∧
    st'.nodes[gLeader st]!.get!.first.second.first.ledger.low ≥
      st.nodes[gLeader st]!.get!.first.second.first.ledger.low ∧
    (∀ n, n ∈ st.nodes[gLeader st]!.get!.first.second.second.proposed ∧
        n ≥ st'.nodes[gLeader st]!.get!.first.second.first.ledger.low →
      n ∈ st'.nodes[gLeader st]!.get!.first.second.second.proposed) := by
  have h1c := h1
  obtain ⟨⟨⟨hinv, -, -, hsrc1, hsrc2, -⟩, -, -⟩,
    ⟨hgb, -, -, -, -, -, hstages, -⟩, hloc, -, -⟩ := h1c
  have hcgs : CGSent wf st src := (cgStages_sf hstages h2.2).1
  have hGC := good_common wf pcall0 cparams crypto codec st tr qy src at_ cnt
      h1.1 h1.2.1 hloc
  have hP2 := p2_pre wf pcall0 cparams crypto codec st tr qy src cnt at_ h1.1
  dsimp only at hGC hP2
  obtain ⟨hlen', hsome', -, -, -, -, hinv', hme', hgl', -, hgb', -⟩ := hGC
  obtain ⟨-, -, -, -, -, -, hlext, -, hexp, -, hmono⟩ := hP2
  have hLh : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨hgb.2.2.1, hgb.2.2.2.1⟩
  have hLh' : (nextState wf pcall0 cparams crypto codec st tr
      qy).nodes[gLeader st]!.isSome = true := by
    rw [hsome' _ hLh.1]; exact hLh.2
  have hSK :=
    srcSlot_kept wf st (nextState wf pcall0 cparams crypto codec st tr qy) src at_
    ⟨hinv.2.2.2.1, hinv'.2.2.2.1⟩
    (p1_src_lt wf pcall0 cparams crypto codec st tr qy src cnt at_ h1.1.1)
    ⟨hsrc1, hsrc2⟩
    ⟨hlen', by rw [hsome' _ hsrc1]; exact hsrc2⟩ hexp
      ((hmono at_ ⟨hsrc1, hsrc2⟩).2.2.2.1) hlext (issuers_step _ _ _ _ _ _ _ _)
  obtain ⟨X, -, -, hXp, hXs⟩ :=
      good_l_sent_xgs wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
  obtain ⟨-, hhs, hlow, -, hep, -⟩ := hmono _ hLh
  have hfin :=
    good_l_sent_fin_gs wf st (nextState wf pcall0 cparams crypto codec st tr qy)
    src at_ X ⟨hgb, h2.2, hgb', hcgs⟩ ⟨hme', hgl'⟩ hLh ⟨hlen', hLh'⟩ hSK hhs
      hep hlow hXp hXs
  obtain ⟨f1, f2, f3, f4⟩ := hfin
  exact ⟨hgb', f1, f2, f3, hlen', hLh', hlow, f4⟩

theorem good_l_sent_xt {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src)
    (h3 : match tr.base with
      | .local_ _ _ l => (match l with | .timeout _ => True | _ => False)
      | .global _ => False) :
    ∃ X : Finset SeqNum, X = ∅ ∧
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      let l := gLeader st
      let mn := st.nodes[l]!.get!.first.second
      st'.nodes.length = st.nodes.length ∧ st'.nodes[l]!.isSome = true ∧
      st'.nodes[l]!.get!.first.second.second.proposed =
        keptAbove (mn.proposed ∪ X) mn.ledger.low
          st'.nodes[l]!.get!.first.second.first.ledger.low ∧
      (∀ n : SeqNum, n ≥ mn.ledger.low →
        (Dafny.IMap.Mem st'.extra.first.first.sent (n, maxEpoch st) ↔
          (Dafny.IMap.Mem st.extra.first.first.sent (n, maxEpoch st) ∨
              n ∈ X))) :=
  good_l_sent_xtgs wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 h3

theorem good_l_sent_xm {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src)
    (h3 : match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False) :
    ∃ X : Finset SeqNum,
      (match qy with
       | some q => X =
           markSlots ((cCtx wf crypto codec tr q).first.second.proposed)
       | none => True) ∧
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      let l := gLeader st
      let mn := st.nodes[l]!.get!.first.second
      st'.nodes.length = st.nodes.length ∧ st'.nodes[l]!.isSome = true ∧
      st'.nodes[l]!.get!.first.second.second.proposed =
        keptAbove (mn.proposed ∪ X) mn.ledger.low
          st'.nodes[l]!.get!.first.second.first.ledger.low ∧
      (∀ n : SeqNum, n ≥ mn.ledger.low →
        (Dafny.IMap.Mem st'.extra.first.first.sent (n, maxEpoch st) ↔
          (Dafny.IMap.Mem st.extra.first.first.sent (n, maxEpoch st) ∨
              n ∈ X))) :=
  good_l_sent_xmgs wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 h3

theorem glf_inv {M P1 P2 P4 : Type} {wf : Runtime.Message → Bool}
    {pcall0 : PrePrivateCall M P1 P2 P4} {codec : Codec.Bytes (Message M)}
    {st : State P1 P2 P4} (h : InvarHelper wf pcall0 codec st) :
    NodesOk wf st ∧ EcertInvar pcall0 codec st ∧ LiveInvar pcall0 codec st ∧
      HeldSubInvar st ∧ HeldWfInvar wf st ∧ GoodInvar st := by
  obtain ⟨-, -, -, hNO, -, -, -, hEc, -, -, hLI, hHS, hHW, -, hGI, -⟩ := h
  exact ⟨hNO, hEc, hLI, hHS, hHW, hGI⟩

theorem good_not_all_rec {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 : ¬ GS5 st src)
    (h3 : (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
      src) ∈ st.nodes[gLeader st]!.get!.first.second.second.inflight) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let ns := st.nodes[gLeader st]!.get!.first.second.second.inflight.get!
      (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
        src)
    ∃ m : SeqNum, m ≤ ns ∧ ¬ RecordedSomewhere st' m := by
  intro st' ns
  by_contra hall
  have hall' : ∀ m : SeqNum, m ≤ ns → RecordedSomewhere st' m := by
    intro m hm
    by_contra hn
    exact hall ⟨m, hm, hn⟩
  have hQ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy h1.1.1.2.1 h1.2.2.1
  have hP2 := p2_pre wf pcall0 cparams crypto codec st tr qy src cnt at_ h1.1
  have hL : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨h1.2.1.1.2.2.1, h1.2.1.1.2.2.2.1⟩
  have hinv := h1.1.1.1
  have hP1 := h1.1.1
  obtain ⟨-, hqv, -, hsrc1, hsrc2, -, -, -, -, -, -, -, -, -, -⟩ :=
      hP1
  have hCG := h1.2.1.2.2.2.2.2.2.1
  by_cases hCs : GSC pcall0 codec st src
  · have he := gsc_inflight hCG hCs
    have h3' : _ ∈ st.nodes[gLeader st]!.get!.first.second.second.inflight := h3
    rw [he] at h3'
    exact absurd h3' (Dafny.Map.not_mem_empty _)
  obtain ⟨-, hFl, hWF⟩ := r11_stages hCG h2 hCs
  have hFl' := hFl
  obtain ⟨hF1, hF2, hF3⟩ := hFl'
  have hVote := h1.2.1.2.2.2.1
  have hBase := h1.2.1.1
  have hnfr := h1.2.2.2.2
  dsimp only at hP2
  obtain ⟨hlen, hsome, -, -, -, hinv', hext, -, hexp, -⟩ := hP2
  set key0 : CoreAPI.Key :=
    (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src)
    with hkey0
  have hkh := (hF1 key0 h3).1
  obtain ⟨hxs, hxe, -⟩ := hF3 h3
  have hxe2 := (hF2 key0 h3).1
  have hRL : Dafny.IMap.Mem st.extra.first.first.log ns := by
    obtain ⟨base, abs⟩ := tr
    rcases base with g | ⟨d, ctx, l⟩
    · exact h1.2.2.1.elim
    obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hQ.1
    exact good_rec_log wf pcall0 cparams crypto codec st
      ⟨.local_ d ctx l, abs⟩ (some q) ns
      h1.2.2.1 rfl hQ.2 hinv (hall' ns le_rfl)
  have hID : ∃ x, (st.extra.first.first.log ns).get! = some x ∧
      (st.nodes[gLeader st]!.get!.first.second.second.held.get! key0).1 ∈
        ClientValueCodec.batchValues x := by
    obtain ⟨base, abs⟩ := tr
    rcases base with g | ⟨d, ctx, l⟩
    · exact h1.2.2.1.elim
    obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hQ.1
    exact good_inflight_decided wf pcall0 cparams crypto codec st d _ q src at_ key0
      hQ.2 h1.2.2.1 hinv ⟨hBase, hVote, h2, hFl⟩ hWF ⟨h3, hkh⟩ hRL
  obtain ⟨hm', hv'⟩ := hext ns hRL
  obtain ⟨x, hx, hxm⟩ := hID
  rw [hx] at hv'
  have hKO := (((glf_inv hinv).2.2.2.1 _ hL) key0 hkh).1
  have hwfL := ((glf_inv hinv).2.2.2.2.1 _ hL) key0 hkh
  have hsrcN : src < issuers st := hwfL.1
  have hFA := good_fold_at wf st st'.extra.first.first.log src (gLeader st) ns
    (glf_inv hinv).1 ⟨hsrcN, hL.1, hL.2⟩ hxe2 hext
  dsimp only at hFA
  have hs' : st'.nodes[at_]!.isSome = true := (hsome _ hsrc1).trans hsrc2
  have hL' : gLeader st < st'.nodes.length ∧
      st'.nodes[gLeader st]!.isSome = true :=
    ⟨hlen ▸ hL.1, (hsome _ hL.1).trans hL.2⟩
  have hinvp := glf_inv hinv'
  apply hnfr
  refine good_ready wf st' src at_ (gLeader st) ns ⟨hinvp.1, hinv'.2.1⟩
    ⟨hlen ▸ hsrc1, hs'⟩ hL'
    (by rw [show issuers st' = issuers st from issuers_step _ _ _ _ _ _ _ _]; exact hFA.1) ?_ ⟨hm', by rw [hv']; rfl⟩ ?_ hall'
  · rw [show issuers st' = issuers st from issuers_step _ _ _ _ _ _ _ _, hexp]; exact le_trans hxs hFA.2
  · rw [hv', hexp]
    refine ⟨_, ClientValueCodec.mem_decodeBatch_of_mem _ _ hxm, hKO, ?_, hwfL.2⟩
    have hs1 := congrArg Prod.fst hKO
    simp only [ClientValueCodec.keyOf] at hs1
    rw [hs1, show issuers st' = issuers st from issuers_step _ _ _ _ _ _ _ _]; exact hsrcN

private theorem good_l_pool_pure_gl (mn node2 n4 n' : AbstractCoreReq.Node) (low0 low1 : SeqNum)
    (marks : List (SeqNum × Option CoreAPI.Key))
    (key : CoreAPI.Key)
    (h1 : key ∈ mn.arrivals → aheadSet n4.arrivals key ⊆ aheadSet
        node2.arrivals key)
    (h2 : aheadSet node2.arrivals key ⊆ aheadSet mn.arrivals key)
    (h3 : key ∈ mn.arrivals →
      ∀ x, x ∈ aheadSet n4.arrivals key ∧ x ∈ mn.inflight → x ∈ n4.inflight)
    (h4 : ∀ k, k ∈ n4.inflight →
      (k ∈ mn.inflight ∧ n4.inflight.get! k = mn.inflight.get! k) ∨
      ∃ i : Nat, 0 ≤ i ∧ i < marks.length ∧
        marks[i]! = (n4.inflight.get! k, some k))
    (h5 : key ∈ mn.held → key ∈ n4.held)
    (h6 : key ∈ mn.inflight ∧ key ∈ mn.held ∧
        (∀ i : Nat, 0 ≤ i ∧ i < marks.length → (marks[i]!).2 ≠ some key) →
      key ∈ n4.inflight ∧ n4.inflight.get! key = mn.inflight.get! key)
    (h7 : ∀ i : Nat, 0 ≤ i ∧ i < marks.length ∧ (marks[i]!).2.isSome = true ∧
        (marks[i]!).2.get! ∈ node2.held → (marks[i]!).2.get! ∈ n4.inflight)
    (h8 : ∀ k, k ∈ mn.held ∧ k ∉ node2.held → k ∉ node2.arrivals)
    (h9 : ∀ k, k ∈ node2.held → k ∈ mn.held ∧ k ∈ n4.held ∧ n4.held.get! k =
        mn.held.get! k) (h10 : ∀ k, k ∈ n4.inflight → k ∈ n4.held)
    (h11 : ∀ k, k ∈ n4.inflight ∧
      ¬ (∃ i : Nat, 0 ≤ i ∧ i < marks.length ∧ marks[i]! =
      (n4.inflight.get! k, some k)) →
      k ∈ node2.held ∧ k ∈ mn.inflight ∧
        n4.inflight.get! k = mn.inflight.get! k)
    (h12 : key ∈ mn.held → key ∈ node2.held)
    (h13 : low1 ≥ low0) (h14 : low1 > low0 →
      ∀ k, k ∈ n'.inflight → n'.inflight.get! k ≥ low1)
    (h15 : low1 = low0 →
      n'.held = n4.held ∧ n'.arrivals = n4.arrivals ∧ n'.inflight = n4.inflight)
    (h16 : ∀ k, k ∈ n'.inflight → k ∈ n4.inflight ∧ n'.inflight.get! k =
        n4.inflight.get! k)
    (h17 : ∀ k, k ∈ n'.held → k ∈ n4.held ∧ n'.held.get! k = n4.held.get! k)
    (h18 : ∀ k, k ∈ n'.inflight → k ∈ n'.held)
    (h19 : key ∈ n4.arrivals → key ∈ n'.arrivals)
    (h20 : aheadSet n'.arrivals key ⊆ aheadSet n4.arrivals key)
    (h21 : key ∈ n4.held → key ∈ n'.held)
    (h22 : key ∈ n4.inflight ∧ n4.inflight.get! key ≥ low1 →
      key ∈ n'.inflight ∧ n'.inflight.get! key = n4.inflight.get! key)
    (h23 : key ∈ mn.inflight → mn.inflight.get! key ≥ low1) :
    low1 ≥ low0 ∧
    (low1 > low0 → ∀ k, k ∈ n'.inflight → n'.inflight.get! k ≥
        low1) ∧
    (key ∈ mn.arrivals → aheadSet n'.arrivals key ⊆ aheadSet
        node2.arrivals key) ∧
    aheadSet node2.arrivals key ⊆ aheadSet mn.arrivals key ∧
    (low1 = low0 ∧ key ∈ mn.arrivals →
      ∀ x, x ∈ aheadSet n'.arrivals key ∧ x ∈ mn.inflight → x ∈ n'.inflight) ∧
    (∀ k, k ∈ n'.inflight →
      (k ∈ mn.inflight ∧ n'.inflight.get! k = mn.inflight.get! k) ∨
      ∃ i : Nat, 0 ≤ i ∧ i < marks.length ∧
        marks[i]! = (n'.inflight.get! k, some k)) ∧
    (key ∈ mn.held → key ∈ n'.held) ∧ (key ∈ mn.inflight ∧ key ∈ mn.held ∧
        (∀ i : Nat, 0 ≤ i ∧ i < marks.length → (marks[i]!).2 ≠ some key) →
      key ∈ n'.inflight ∧ n'.inflight.get! key = mn.inflight.get! key) ∧
    (low1 = low0 →
      ∀ i : Nat, 0 ≤ i ∧ i < marks.length ∧ (marks[i]!).2.isSome = true ∧
        (marks[i]!).2.get! ∈ node2.held → (marks[i]!).2.get! ∈ n'.inflight) ∧
    (∀ k, k ∈ mn.held ∧ k ∉ node2.held → k ∉ node2.arrivals) ∧
    (∀ k, k ∈ node2.held → k ∈ mn.held) ∧
    (∀ k, k ∈ n'.held ∧ k ∈ node2.held → n'.held.get! k = mn.held.get! k) ∧
    (key ∈ node2.held → key ∈ n'.held ∧ n'.held.get! key = mn.held.get! key) ∧
    (low1 = low0 → ∀ k, k ∈ node2.held → k ∈ n'.held) ∧
    (∀ k, k ∈ n'.held → k ∈ n4.held ∧ n'.held.get! k = n4.held.get! k) ∧
    (∀ k, k ∈ n'.inflight → k ∈ n'.held) ∧
    (∀ k, k ∈ n'.inflight ∧ ¬ (∃ i : Nat, 0 ≤ i ∧ i < marks.length ∧ marks[i]! =
      (n'.inflight.get! k, some k)) →
      k ∈ node2.held ∧ k ∈ mn.inflight ∧
        n'.inflight.get! k = mn.inflight.get! k) ∧
    (key ∈ mn.held → key ∈ node2.held) := by
  refine ⟨h13, h14, fun hk => le_trans h20 (h1 hk), h2, ?_, ?_,
    fun hk => h21 (h5 hk), ?_, ?_,
    h8, fun k hk => (h9 k hk).1, ?_, ?_, ?_, h17, h18, ?_, h12⟩
  · rintro ⟨he, hk⟩ x hx
    obtain ⟨e1, e2, e3⟩ := h15 he
    rw [e2] at hx; rw [e3]
    exact h3 hk x hx
  · intro k hk
    obtain ⟨a1, a2⟩ := h16 k hk
    rw [a2]
    exact h4 k a1
  · intro hk
    obtain ⟨b1, b2⟩ := h6 hk
    have hge :
        n4.inflight.get! key ≥ low1 := by rw [b2]; exact h23 hk.1
    obtain ⟨c1, c2⟩ := h22 ⟨b1, hge⟩
    exact ⟨c1, c2.trans b2⟩
  · intro he i hi
    rw [(h15 he).2.2]
    exact h7 i hi
  · rintro k ⟨hk1, hk2⟩
    exact (h17 k hk1).2.trans (h9 k hk2).2.2
  · intro hk
    obtain ⟨d1, d2, d3⟩ := h9 key hk
    have e1 := h21 d2
    exact ⟨e1, (h17 key e1).2.trans d3⟩
  · intro he k hk
    rw [(h15 he).1]
    exact (h9 k hk).2.1
  · rintro k ⟨hk, hnm⟩
    obtain ⟨a1, a2⟩ := h16 k hk
    rw [a2] at hnm ⊢
    exact h11 k ⟨a1, hnm⟩

private theorem good_l_key_not_stale_gl {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (src at_ : NodeID)
    (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) :
    match tr.base with
    | .local_ dest _ _ =>
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      st'.nodes.length = st.nodes.length ∧ st'.nodes[dest]!.isSome = true ∧
        st'.nodes[at_]!.isSome = true ∧
      ExecutionLedger.expected st'.nodes[at_]!.get!.first.second.first.ledger src =
        ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src ∧
      ExecutionLedger.expected st'.nodes[dest]!.get!.first.second.first.ledger src ≤
        ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src
    | .global _ => True := by
  obtain ⟨hctx, hcg, hloc, -, hnf⟩ := h1
  have hA := good_common_a wf pcall0 cparams crypto codec st tr qy src at_
      cnt hctx hcg hloc
  dsimp only at hA
  obtain ⟨hlen, hsome, -, -, -, -, hinv', -⟩ := hA
  have hctx' := hctx
  have hsrcN := p1_src_lt wf pcall0 cparams crypto codec st tr qy src cnt at_ hctx.1
  obtain ⟨⟨-, -, -, hsrc, hsrcs, -, -, -, -, -, -, -, -, hsm, -⟩, -, -⟩ := hctx'
  have hsrc' :
      at_ < (nextState wf pcall0 cparams crypto codec st tr qy).nodes.length ∧
      (nextState wf pcall0 cparams crypto codec st tr qy).nodes[at_]!.isSome =
        true :=
    ⟨hlen ▸ hsrc, (hsome _ hsrc).trans hsrcs⟩
  have hexp : ExecutionLedger.expected
      (nextState wf pcall0 cparams crypto codec st tr
          qy).nodes[at_]!.get!.first.second.first.ledger src =
      ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src := by
    by_contra hne
    exact hsm ⟨hsrc, hsrcs, hsrc'.1, hsrc'.2, hne⟩
  revert hloc
  rcases tr.base with g | ⟨d, _, _⟩
  · intro h; exact h.elim
  · intro hloc
    have hd' :
        d < (nextState wf pcall0 cparams crypto codec st tr qy).nodes.length ∧
        (nextState wf pcall0 cparams crypto codec st tr qy).nodes[d]!.isSome =
          true :=
      ⟨hlen ▸ hloc.1, (hsome _ hloc.1).trans hloc.2⟩
    refine ⟨hlen, hd'.2, hsrc'.2, hexp, ?_⟩
    by_contra hgt
    rw [not_le, ← hexp] at hgt
    exact hnf (not_ahead wf _ src at_ d hinv'.2.2.2.1
      (by rw [issuers_step]; exact hsrcN) hsrc' hd' hgt)

theorem good_l_pool {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src)
    (h3 : match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False) :
    match qy with
    | some q =>
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      let l := gLeader st
      let mn := st.nodes[l]!.get!.first.second
      let T2 := crTr wf crypto codec tr q
      let marks := (cCtx wf crypto codec tr q).first.second.proposed
      let node2 := LeafStep.crNode2 (crSt st) T2 mn.second
      let key :=
          (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
          src)
      st'.nodes.length = st.nodes.length ∧ st'.nodes[l]!.isSome = true ∧
      let n' := st'.nodes[l]!.get!.first.second
      n'.epoch = mn.epoch ∧ n'.ecert = mn.ecert ∧
      n'.ledger.low ≥ mn.ledger.low ∧
      (n'.ledger.low > mn.ledger.low → ∀ k, k ∈ n'.inflight →
          n'.inflight.get! k ≥ n'.ledger.low) ∧
      (key ∈ mn.arrivals → aheadSet n'.arrivals key ⊆ aheadSet
          node2.arrivals key) ∧
      aheadSet node2.arrivals key ⊆ aheadSet mn.arrivals key ∧
      (n'.ledger.low = mn.ledger.low ∧ key ∈ mn.arrivals →
        ∀ x, x ∈ aheadSet n'.arrivals key ∧ x ∈ mn.inflight → x ∈ n'.inflight) ∧
      (∀ k, k ∈ n'.inflight →
        (k ∈ mn.inflight ∧ n'.inflight.get! k = mn.inflight.get! k) ∨
        ∃ i : Nat, 0 ≤ i ∧ i < marks.length ∧
          marks[i]! = (n'.inflight.get! k, some k)) ∧
      (key ∈ mn.held → key ∈ n'.held) ∧
      (key ∈ mn.inflight ∧ key ∈ mn.held ∧
          (∀ i : Nat, 0 ≤ i ∧ i < marks.length → (marks[i]!).2 ≠ some key) →
        key ∈ n'.inflight ∧ n'.inflight.get! key = mn.inflight.get! key) ∧
      (n'.ledger.low = mn.ledger.low →
        ∀ i : Nat, 0 ≤ i ∧ i < marks.length ∧ (marks[i]!).2.isSome = true ∧
          (marks[i]!).2.get! ∈ node2.held → (marks[i]!).2.get! ∈ n'.inflight) ∧
      (∀ k, k ∈ mn.held ∧ k ∉ node2.held → k ∉ node2.arrivals) ∧
      (∀ k, k ∈ node2.held → k ∈ mn.held) ∧
      (∀ k, k ∈ n'.held ∧ k ∈ node2.held → n'.held.get! k = mn.held.get! k) ∧
      (key ∈ node2.held → key ∈ n'.held ∧ n'.held.get! key = mn.held.get! key) ∧
      (n'.ledger.low = mn.ledger.low → ∀ k, k ∈ node2.held → k ∈ n'.held) ∧
      (∀ k, k ∈ n'.held →
        k ∈ (LeafStep.crNode4 (cpc pcall0 codec) crypto (crSt st) T2 mn.second).held ∧
        n'.held.get! k =
          (LeafStep.crNode4 (cpc pcall0 codec) crypto (crSt st) T2 mn.second).held.get! k) ∧
      (∀ k, k ∈ n'.inflight → k ∈ n'.held) ∧
      (∀ k, k ∈ n'.inflight ∧
        ¬ (∃ i : Nat, 0 ≤ i ∧ i < marks.length ∧ marks[i]! =
        (n'.inflight.get! k, some k)) →
        k ∈ node2.held ∧ k ∈ mn.inflight ∧
          n'.inflight.get! k = mn.inflight.get! k) ∧
      (key ∈ mn.held → key ∈ node2.held)
    | none => True := by
  have hNA :=
      good_l_no_adopt wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 h3
  have hNR :=
      good_l_not_run wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 h3
  have hUF :=
      good_l_unflight wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 h3
  have hKS :=
      good_l_key_not_stale_gl wf pcall0 cparams crypto codec st tr qy src at_ cnt h1
  have hNAR :=
      good_not_all_rec wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2.2
  have hQ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy h1.1.1.2.1 h1.2.2.1
  have hL : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨h1.2.1.1.2.2.1, h1.2.1.1.2.2.2.1⟩
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨d, ctx, l⟩
  · exact h2.1.elim
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hQ.1
  have hd : d = gLeader st := h2.1
  subst hd
  have hLK := cr_installed_low wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx l, abs⟩ q hL hQ.2 h3
  dsimp only at hNA hNR hUF hKS hNAR hLK ⊢
  obtain ⟨-, ⟨hNA2, hNA3, hn'⟩, hNA4, hlen, hsome, -⟩ := hNA
  obtain ⟨-, -, -, -, hKS⟩ := hKS
  have h23 :
      (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
      src) ∈ st.nodes[gLeader st]!.get!.first.second.second.inflight →
      st.nodes[gLeader st]!.get!.first.second.second.inflight.get!
        (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
            src) ≥
      (nextState wf pcall0 cparams crypto codec st
        ⟨.local_ (gLeader st) ctx l, abs⟩
        (some q)).nodes[gLeader st]!.get!.first.second.first.ledger.low := by
    intro hk
    by_contra hlt
    obtain ⟨m, hm, hnr⟩ := hNAR hk
    apply hnr
    refine ⟨gLeader st, hlen ▸ hL.1, hsome, Or.inr ?_⟩
    unfold SeqNum at *
    omega
  obtain ⟨l', hT, hl'⟩ := crTr_local wf crypto codec (gLeader st) ctx l abs q h3
  set CC := (ReplicatedLogServiceImplementation.contextJ wf codec
    (EnumeratedNetwork.transitionEvent crypto (.local_ (gLeader st) ctx l)) q
      ctx).first.second.second with hCC
  rw [hT] at hNA2 hNA3 hn'
  rw [hT]
  dsimp only at hNA2
  obtain ⟨-, -, hnc⟩ := hNA2
  leaf_norm
  rw [hn']
  have hPS := good_pool_step (cpc pcall0 codec) crypto (crSt st)
    ⟨.local_ (gLeader st) CC l', abs.first.second.second⟩
    st.nodes[gLeader st]!.get!.first.second.second
    (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src)
      hl' hnc hNA3 hNR hNA4 hUF
  dsimp only at hPS
  have hPP := good_pool_post (cpc pcall0 codec) crypto
    (AbstractProtocol2Sum.codec2 (coreCodec codec)) (crSt st)
    ⟨.local_ (gLeader st) CC l', abs.first.second.second⟩
    st.nodes[gLeader st]!.get!.first.second.second
    (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src)
    _ _ _ hl' hLK hPS.2.2.2.2.2.2.2.2.2.1
  dsimp only at hPP
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, -, -, p11⟩ := hPP
  obtain ⟨q1, q2, q3, q4⟩ := p11 hKS
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12⟩ := hPS
  have hk2 := crNode2_keeps (crSt st) (gLeader st) CC l' abs.first.second.second
    st.nodes[gLeader st]!.get!.first.second.second hnc
  have hpost := LeafStep.cr_post (cpc pcall0 codec) crypto
    (AbstractProtocol2Sum.codec2 (coreCodec codec)) (crSt st) (gLeader st) CC l'
    abs.first.second.second st.nodes[gLeader st]!.get!.first.second.second hl'
  have h4e := LeafStep.crNode4_epoch (cpc pcall0 codec) crypto (crSt st)
    (gLeader st) CC l' abs.first.second.second st.nodes[gLeader st]!.get!.first.second.second
  dsimp only at hpost h4e
  have hc4 : (LeafStep.crNode4 (cpc pcall0 codec) crypto (crSt st)
      ⟨.local_ (gLeader st) CC l', abs.first.second.second⟩
      st.nodes[gLeader st]!.get!.first.second.second).ecert =
      (LeafStep.crNode2 (crSt st) ⟨.local_ (gLeader st) CC l', abs.first.second.second⟩
      st.nodes[gLeader st]!.get!.first.second.second).ecert := by
    rcases h4e with ⟨-, e⟩ | ⟨e, -⟩
    · exact e
    · omega
  refine ⟨hlen, hsome, by rw [hpost.1.2.2.1, hNA3, hk2.1],
    by rw [hpost.1.2.2.2.1, hc4, hk2.2], ?_⟩
  exact good_l_pool_pure_gl _ _ _ _ _ _ _ _ s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12
    p1 p2 p3 p6 p7 p8 q1 q2 q3 q4 h23

theorem good_l_key_not_stale {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (src at_ : NodeID)
    (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) :
    match tr.base with
    | .local_ dest _ _ =>
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      st'.nodes.length = st.nodes.length ∧ st'.nodes[dest]!.isSome = true ∧
        st'.nodes[at_]!.isSome = true ∧
      ExecutionLedger.expected st'.nodes[at_]!.get!.first.second.first.ledger src =
        ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src ∧
      ExecutionLedger.expected st'.nodes[dest]!.get!.first.second.first.ledger src ≤
        ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src
    | .global _ => True :=
  good_l_key_not_stale_gl wf pcall0 cparams crypto codec st tr qy src at_ cnt h1

private theorem stepRepro_range_gl {M : Type} (codec : Codec.Bytes (Message M))
    (evt : Event) (q : Query) (start limit : Nat)
    (h1 : stepStart codec evt q = start ∧ stepLimit codec evt q = limit) :
    let rp := stepRepro codec evt q
    let sm := stepOm codec evt q
    ∀ i : Nat, 0 ≤ i ∧ i < rp.length →
      (rp[i]!).1 ≥ start ∧ sm.isSome = true ∧ (rp[i]!).1 ∈ sm.get!.m := by
  intro rp sm i hi
  obtain ⟨hs, hlim⟩ := h1
  by_cases hc : (stepLeads codec evt q && (stepOm codec evt q).isSome) = true
  · have hrp : rp = ReplicatedLogServiceImplementation.reproposals q.first.first
        (stepOm codec evt q).get!
        start limit (ReplicatedLogServiceImplementation.woken (mqy q))
          (stepEpoch codec evt q)
        (stepPayCert codec evt q) := by
      simp only [rp, stepRepro, hc, ↓reduceIte, hs, hlim]
    have hsm : sm.isSome = true := by
      simp only [Bool.and_eq_true] at hc; exact hc.2
    rw [hrp] at hi ⊢
    obtain ⟨g1, -⟩ :=
      good_repro_slots q.first.first (stepOm codec evt q).get! start limit
      (ReplicatedLogServiceImplementation.woken (mqy q))
        (stepEpoch codec evt q)
      (stepPayCert codec evt q)
    refine ⟨g1 i hi, hsm, ?_⟩
    apply repro_in_merged
    exact ⟨i, hi.2, rfl⟩
  · have hrp : rp = [] := by
      simp only [rp, stepRepro]
      simp only [Bool.not_eq_true] at hc
      simp [hc]
    rw [hrp] at hi
    simp at hi

private theorem x_marks_pure_gl (props rp fp : List LogAPI.Proposal)
    (addressed : Option SeqNum) (reqat : Option (SeqNum × CoreAPI.Key))
    (start limit : Nat) (sm : Option SummaryCodec.Merged) (fslot : Nat)
    (w : SeqNum → Bool) (t : Finset Nat) (h1 : props = rp ++ fp)
    (h2 : ∀ i : Nat, i < props.length → (props[i]!).1 < limit)
    (h3 : ∀ i : Nat, 0 ≤ i ∧ i < rp.length →
      (rp[i]!).1 ≥ start ∧ sm.isSome = true ∧ (rp[i]!).1 ∈ sm.get!.m)
    (h4 : fp.length ≤ 1 ∧ (fp.length = 1 → (fp[0]!).1 = fslot))
    (h5 : fslot ≥ start ∧ ∀ m, start ≤ m ∧ m < fslot → w m = true)
    (h6 : ∀ m, w m = true → m ∈ t) :
    ∀ n, n ∈ markSlots
      (ReplicatedLogServiceImplementation.marks props addressed reqat) →
      start ≤ n ∧ n < limit ∧ ((sm.isSome = true ∧ n ∈ sm.get!.m) ∨
        ∀ m, start ≤ m ∧ m < n → m ∈ t) := by
  intro n hn
  rw [good_markSlots_is] at hn
  obtain ⟨⟨i, hi, hie⟩, -⟩ := hn
  have hlt := h2 i hi
  rw [hie] at hlt
  subst h1
  by_cases hir : i < rp.length
  · have he : (rp ++ fp)[i]! = rp[i]! := by
      rw [getElem!_pos _ i hi, getElem!_pos _ i hir,
          List.getElem_append_left hir]
    rw [he] at hie
    obtain ⟨a1, a2, a3⟩ := h3 i ⟨Nat.zero_le _, hir⟩
    rw [hie] at a1 a3
    exact ⟨a1, hlt, Or.inl ⟨a2, a3⟩⟩
  · have hlen : (rp ++ fp).length = rp.length + fp.length := List.length_append
    have hf1 : fp.length = 1 := by omega
    have hi0 : i = rp.length := by omega
    have he : (rp ++ fp)[i]! = fp[0]! := by
      rw [getElem!_pos _ i hi, getElem!_pos _ 0 (by omega)]
      rw [List.getElem_append_right (by omega)]
      simp [hi0]
    rw [he, h4.2 hf1] at hie
    subst hie
    exact ⟨h5.1, hlt, Or.inr fun m hm => h6 m (h5.2 m hm)⟩

private theorem stepFresh_shape_gl {M : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (Message M)) (evt : Event) (q : Query)
    (ctx : ReplicatedLogServiceAPI.Context) :
    (stepFresh wf codec evt q ctx).length ≤ 1 ∧
    ((stepFresh wf codec evt q ctx).length = 1 →
      ((stepFresh wf codec evt q ctx)[0]!).1 = stepFslot codec evt q) := by
  simp only [stepFresh]
  split
  · simp only [ReplicatedLogServiceImplementation.freshProposal]
    split
    · simp
    · split <;> simp
  · simp

theorem lx_marks {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src)
    (h3 : match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False)
    (h4 : CGWinFacts wf pcall0 codec st src at_) :
    qy.isSome = true ∧
    (match qy with
     | some q =>
       let X := markSlots ((cCtx wf crypto codec tr q).first.second.proposed)
       let xl := st.nodes[gLeader st]!.get!.first.second.first.ledger
       let om := lMerge pcall0 codec st
       (∀ n, n ∈ X → xl.exec ≤ n ∧ n < win st) ∧
       (∀ n, n ∈ X → (maxEpoch st > 0 ∧ om.isSome = true ∧ n ∈ om.get!.m) ∨
         (∀ m, xl.exec ≤ m ∧ m < n → m ∈ ReplicatedLogServiceRestriction.taken
             pcall0 codec st))
     | none => True) := by
  have h1c := h1
  obtain ⟨hctx, hcg, hloc, -, -⟩ := h1
  obtain ⟨⟨hinv, hqv, -⟩, -, -⟩ := hctx
  obtain ⟨hqs, hq⟩ :=
      qy_local_gs wf pcall0 cparams crypto codec st tr qy hqv hloc
  have hb := hcg.1
  have hl : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨hb.2.2.1, hb.2.2.2.1⟩
  have hM := lMerge_l wf pcall0 cparams crypto codec st tr qy src at_ cnt h1c h2
  dsimp only at hM
  obtain ⟨-, -, -, -, -, -, hmnE, -, -⟩ := hM
  have hxo : st.nodes[gLeader st]!.get!.first.second.first.ledger.low ≤
      st.nodes[gLeader st]!.get!.first.second.first.ledger.exec :=
    (hinv.2.2.2.1 (gLeader st) hl).1.2.2.2.1
  have hw1 := h4.1
  cases qy with
  | none => simp at hqs
  | some q =>
  refine ⟨rfl, ?_⟩
  rcases tr with ⟨base, abs⟩
  cases base with
  | global _ => exact hloc.elim
  | local_ d ctx l =>
  obtain ⟨hd, hn5⟩ := h2
  simp only at hd
  subst hd
  have hq' := hq _ ctx l q rfl rfl
  have hPP := good_l_props_pre wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx l, abs⟩ (some q) src at_ cnt h1c ⟨rfl, hn5⟩ h3
  dsimp only at hPP ⊢
  obtain ⟨hna, hse, hep, hec, hleads, hns, -⟩ := hPP
  obtain ⟨-, hqp⟩ := query_parts wf pcall0 cparams crypto codec st _ _ q hq' hl
  have hqvh := hqp.2.2.2.2.2.1
  have hlqv := hqp.2.2.2.2.2.2.1
  obtain ⟨hqlo, hqwin⟩ := query_low_win wf pcall0 crypto codec st _ _ q hq' hl
  obtain ⟨-, -, -, -, -, -, hwoken, -⟩ := hqvh
  obtain ⟨-, -, -, -, -, -, hrec, -⟩ := hlqv
  have hSP := step_checks_pointwise wf pcall0 cparams crypto codec st
      (gLeader st) _ q hq' hl
  dsimp only at hSP
  have hnt : (match EnumeratedNetwork.transitionEvent crypto
      (EnumeratedNetwork.Transition.local_ (gLeader st) ctx l) with
      | .timeout _ => true | _ => false) = false := by
    revert h3; cases l <;> simp [EnumeratedNetwork.transitionEvent]
  generalize hevt : EnumeratedNetwork.transitionEvent crypto
    (EnumeratedNetwork.Transition.local_ (gLeader st) ctx l) = evt at hna hse hns hnt ⊢
  leaf_norm at *
  set xn := st.nodes[gLeader st]!.get!.first.second.first.ledger with hxn
  set mn := st.nodes[gLeader st]!.get!.first.second with hmn
  set om := lMerge pcall0 codec st with hom
  set sm := stepOm codec evt q with hsm
  have hlead : stepLeads codec evt q = true := by
    simp only [stepLeads, hse, Bool.and_eq_true, Bool.not_eq_true', hleads]
    refine ⟨⟨?_, trivial⟩, by simpa using hns⟩
    revert hnt; cases evt <;> simp
  have hecert : stepEcert codec evt q = mn.ecert := by
    simp only [stepEcert, Option.isNone_iff_eq_none] at hna ⊢
    simp only [hna, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hec]
  have hsmS :
      sm = stateMerge (pcall0.second (epochCodec codec)) st.extra.second.priv
      (maxEpoch st) mn.ecert := by
    simp only [hsm, stepOm, hlead, Bool.true_or, ↓reduceIte, hse, hecert]
    exact hSP.2.1 _ _
  have hsmE : maxEpoch st > 0 → sm = om := fun _ => hsmS
  have hsm0 : maxEpoch st = 0 → sm.isSome = true → sm.get!.low = 0 ∧
      sm.get!.m = Dafny.Map.empty := by
    intro he hs
    rw [hsmS, he] at hs ⊢
    simp only [stateMerge, AbstractEpochs.mergeOf, ↓reduceIte] at hs ⊢
    split
    · simp
    · rename_i hc; simp [hc] at hs
  have hsmlow : sm.isSome = true → sm.get!.low ≤ xn.exec := by
    intro hs
    by_cases he : maxEpoch st > 0
    · have := (hw1 ⟨he, hsmE he ▸ hs⟩).1
      rw [hsmE he]
      unfold SeqNum at *
      (leaf_norm at *; omega)
    · rw [(hsm0 (by omega) hs).1]; exact Nat.zero_le _
  have hFW :=
    good_fresh_slot_w wf pcall0 cparams crypto codec st (gLeader st) evt q
    (hevt ▸ hq') hl hsmlow
  dsimp only at hFW
  have hstart : stepStart codec evt q = xn.exec := hFW.1
  have hinst : (stepOm codec evt q).isSome = true →
      (stepOm codec evt q).get!.low ≤ q.first.second.first.low () := by
    intro hs
    rw [hqlo]
    by_cases he : maxEpoch st > 0
    · have := (hw1 ⟨he, hsmE he ▸ hs⟩).1
      rw [← hsm, hsmE he]
      exact this
    · rw [← hsm, (hsm0 (by omega) hs).1]; exact Nat.zero_le _
  have hlim : stepLimit codec evt q = win st := by
    rw [(stepKlead_of_low _ _ _ hinst).2.2.1]
    simp only [win, rLo, hqlo, hqwin]
    rfl
  set t := ReplicatedLogServiceRestriction.taken pcall0 codec st with ht
  set w :=
      ReplicatedLogServiceImplementation.wokenOrMerged (mqy q) sm with hw
  have hwt : ∀ m, w m = true → m ∈ t := by
    intro m hm
    simp only [hw, ReplicatedLogServiceImplementation.wokenOrMerged,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hm
    leaf_norm at hm
    simp only [ht, ReplicatedLogServiceRestriction.taken, Finset.mem_union,
        Dafny.Map.mem_keys]
    rcases hm with (hm | hm) | ⟨hs, hm⟩
    · rw [hwoken] at hm
      rw [decide_eq_true_eq] at hm
      exact Or.inl (Or.inl hm)
    · rw [hrec, ← Dafny.Map.mem_iff_contains] at hm
      exact Or.inl (Or.inr hm)
    · by_cases he : maxEpoch st > 0
      · rw [hsmE he] at hs hm
        right
        simp only [hom] at hs hm
        simp only [hs, he, and_self, ↓reduceIte, Dafny.Map.mem_keys]
        exact hm
      · rw [(hsm0 (by omega) hs).2] at hm
        exact absurd hm (Dafny.Map.not_mem_empty _)
  obtain ⟨fr1, fr2⟩ := good_freshFrom_range w xn.exec
    (ReplicatedLogServiceImplementation.budgetWithin (mqy q) sm)
  have hfs : stepFslot codec evt q = LogImplementation.freshFromHelper w xn.exec
      (ReplicatedLogServiceImplementation.budgetWithin (mqy q) sm) := by
    simp only [stepFslot, hstart]; rfl
  have hshape := proposals_shape wf crypto codec
    (⟨.local_ (gLeader st) ctx l, abs⟩ : Transition P1 P2 P4 Nonce) q trivial
  have hmarks := cCtx_markSlots wf crypto codec
    (⟨.local_ (gLeader st) ctx l, abs⟩ : Transition P1 P2 P4 Nonce) q trivial
  have hbelow := proposals_below_limit wf crypto codec
    (⟨.local_ (gLeader st) ctx l, abs⟩ : Transition P1 P2 P4 Nonce) q trivial
  dsimp only [stepCtx_local] at hshape hmarks hbelow
  rw [hevt] at hshape hmarks hbelow
  rw [hlim] at hbelow
  have hrr := stepRepro_range_gl codec evt q xn.exec (win st) ⟨hstart, hlim⟩
  dsimp only at hrr
  obtain ⟨fs1, fs2⟩ := stepFresh_shape_gl wf codec evt q ctx
  have hXP :=
    x_marks_pure_gl _ (stepRepro codec evt q) (stepFresh wf codec evt q ctx)
    (ReplicatedLogServiceImplementation.slotOf codec evt)
      (stepReqat wf codec evt q ctx)
    xn.exec (win st) sm (stepFslot codec evt q) w t hshape.2 hbelow hrr
    ⟨fs1, fs2⟩ ⟨by rw [hfs]; exact fr1, by rw [hfs]; exact fr2⟩ hwt
  simp only [hmarks]
  refine ⟨fun n hn => ⟨(hXP n hn).1, (hXP n hn).2.1⟩, fun n hn => ?_⟩
  rcases (hXP n hn).2.2 with ⟨hs, hm⟩ | hr
  · by_cases he : maxEpoch st > 0
    · rw [hsmE he] at hs hm
      exact Or.inl ⟨he, hs, hm⟩
    · rw [(hsm0 (by omega) hs).2] at hm
      exact absurd hm (Dafny.Map.not_mem_empty _)
  · exact Or.inr hr

theorem l_log_w9 {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src)
    (h3 : CGWinFacts wf pcall0 codec st src at_ ∧ CGSent wf st src) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let om := lMerge pcall0 codec st
    st'.nodes.length = st.nodes.length ∧ st'.nodes[gLeader st]!.isSome = true ∧
    (let ml' := st'.nodes[gLeader st]!.get!.first.second
     ∀ n, n ∈ ml'.ledger.log → n ∈ ml'.proposed ∨
       (maxEpoch st > 0 ∧ om.isSome = true ∧ n ∈ om.get!.m)) := by
  have hS := good_l_sent wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
  dsimp only at hS
  obtain ⟨-, -, -, -, hlen, hsome, hlow, hprop⟩ := hS
  have hM := lMerge_l wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
  dsimp only at hM
  obtain ⟨hqs, -, -, -, -, -, -, hm1, hm2⟩ := hM
  have hA := good_common_a wf pcall0 cparams crypto codec st tr qy src at_ cnt h1.1
      h1.2.1 h1.2.2.1
  dsimp only at hA
  obtain ⟨-, -, -, -, -, -, hinv', -⟩ := hA
  have hb := h1.2.1.1
  have hl : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨hb.2.2.1, hb.2.2.2.1⟩
  refine ⟨hlen, hsome, fun n hn => ?_⟩
  have hnodeok := hinv'.2.2.2.1 (gLeader st) ⟨hlen ▸ hl.1, hsome⟩
  have hnlo := hnodeok.1.2.2.1 n hn
  cases qy with
  | none => simp at hqs
  | some q =>
    exact l_log_w9_at wf pcall0 cparams crypto codec st tr (some q)
      src at_ cnt h1 n h2
      ⟨h3.2, fun he hs => le_trans (h3.1.1 ⟨he, hs⟩).1 (le_trans hlow hnlo)⟩
      ⟨hlen, hsome, hn, hnlo, hlow, hprop⟩ (fun he => hm2 he)
        (fun he => (hm1 he).1)

theorem cgWinFacts_l {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src)
    (h3 : let st' := nextState wf pcall0 cparams crypto codec st tr qy
      st'.nodes.length = st.nodes.length ∧
           st'.nodes[gLeader st]!.isSome = true ∧
      (let ml' := st'.nodes[gLeader st]!.get!.first.second
       ∀ k, k ∈ ml'.inflight → ml'.inflight.get! k ≥ ml'.ledger.low))
    (hC : ¬ GSC pcall0 codec st src) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    GBase st' src at_ ∧ CGWinFacts wf pcall0 codec st' src at_ := by
  have h1c := h1
  obtain ⟨hctx, hcg, hloc, -, -⟩ := h1
  have hstages := hcg.2.2.2.2.2.2.1
  obtain ⟨hcs, -, hwin⟩ := r11_stages hstages h2.2 hC
  have hGC :=
      good_common wf pcall0 cparams crypto codec st tr qy src at_ cnt hctx hcg hloc
  have hP2 := p2_pre wf pcall0 cparams crypto codec st tr qy src cnt at_ hctx
  dsimp only at hGC hP2
  obtain ⟨hlen', hsome', -, -, -, -, hinv', hme', hgl', -, hgb', -, -,
      -, hml, -⟩ := hGC
  obtain ⟨-, -, -, -, -, -, -, hpar, -, -, hmono⟩ := hP2
  have hinv := hctx.1.1
  have hb := hcg.1
  have hl : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨hb.2.2.1, hb.2.2.2.1⟩
  have hS := good_l_sent wf pcall0 cparams crypto codec st tr qy src at_ cnt h1c h2
  dsimp only at hS
  obtain ⟨-, hn5', hmiss, -, hlen, hsomeL, -, -⟩ := hS
  have hM := lMerge_l wf pcall0 cparams crypto codec st tr qy src at_ cnt h1c h2
  dsimp only at hM
  obtain ⟨-, -, -, -, -, -, -, hm1, -⟩ := hM
  have hW9 := l_log_w9 wf pcall0 cparams crypto codec st tr qy src at_ cnt
      h1c h2 ⟨hwin, hcs⟩
  dsimp only at hW9
  have hW3 :=
      l_sends_w3 wf pcall0 cparams crypto codec st tr qy src at_ cnt h1c h2 hwin hC
  obtain ⟨hlogk, -, hlow, hexec, -⟩ := hmono _ hl
  have hok := (hinv.2.2.2.1 (gLeader st) hl).1
  have hok' := (hinv'.2.2.2.1 (gLeader st) ⟨hlen' ▸ hl.1, hsomeL⟩).1
  dsimp only at h3
  have hX : ∃ X : Finset SeqNum,
      (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
        st]!.get!.first.second.second.proposed =
        keptAbove (st.nodes[gLeader st]!.get!.first.second.second.proposed ∪ X)
          st.nodes[gLeader st]!.get!.first.second.first.ledger.low
          (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
              st]!.get!.first.second.first.ledger.low ∧
      (∀ n, n ∈ X → st.nodes[gLeader st]!.get!.first.second.first.ledger.exec ≤ n) ∧
      (∀ n, n ∈ X → (maxEpoch st > 0 ∧ (lMerge pcall0 codec st).isSome = true ∧
          n ∈ (lMerge pcall0 codec st).get!.m) ∨
        (∀ m, st.nodes[gLeader st]!.get!.first.second.first.ledger.exec ≤ m ∧ m < n →
          m ∈ taken pcall0 codec st)) := by
    by_cases hT : match tr.base with
        | .local_ _ _ l => (match l with | .timeout _ => True | _ => False)
        | .global _ => False
    · obtain ⟨X, hX0, -, -, hXp, -⟩ :=
        good_l_sent_xt wf pcall0 cparams crypto codec st tr qy src at_ cnt h1c h2 hT
      subst hX0
      exact ⟨∅, hXp, by simp, by simp⟩
    · have h3' : match tr.base with
          | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
          | .global _ => False := by
        revert hT hloc
        rcases tr.base with g | ⟨_, _, l⟩
        · simp
        · intro a b; exact b
      obtain ⟨X, hXe, -, -, hXp, -⟩ :=
        good_l_sent_xm wf pcall0 cparams crypto codec st tr qy src at_ cnt
        h1c h2 h3'
      have hLX := lx_marks wf pcall0 cparams crypto codec st tr qy src at_ cnt h1c
          ⟨h2.1, h2.2⟩ h3' hwin
      obtain ⟨hqs, hLX⟩ := hLX
      cases qy with
      | none => simp at hqs
      | some q =>
        simp only at hXe hLX
        subst hXe
        exact ⟨_, hXp, fun n hn => (hLX.1 n hn).1, hLX.2⟩
  obtain ⟨X, hX7, hX8, hX9⟩ := hX
  refine
    ⟨hgb', cgWinFacts_l_pure wf pcall0 codec st _ src at_ X ⟨hb, hgb', h2.2, hn5'⟩
    ⟨hgl', hme', hpar⟩ hwin (fun he => ⟨(hm1 he).1, (hm1 he).2⟩) hml
    ⟨hlow, hexec, hok.2.2.2.1, hok'.2.2.2.1⟩ hX7 hX8 hX9 hlogk hW9.2.2
      hW3 h3.2.2 hmiss⟩

theorem lead_marks_merged {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (src at_ : NodeID)
    (cnt : Counter) (n : SeqNum)
    (h1 : (GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_))
    (h2 : (match tr.base with
      | .local_ dest _ l => dest = gLeader st ∧
          ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False) ∧ ¬ GS5 st src)
    (h3 : (ReplicatedLogServiceImplementation.slotOf codec
        (EnumeratedNetwork.transitionEvent crypto tr.base)).isNone = true)
    (h4 : CGWinFacts wf pcall0 codec st src at_ ∧ maxEpoch st > 0)
    (h5 : (lMerge pcall0 codec st).isSome = true ∧
        n ∈ (lMerge pcall0 codec st).get!.m)
    (h6 : st.nodes[gLeader st]!.get!.first.second.first.ledger.exec ≤ n ∧ n < win st)
    (h7 : n ∉ st.nodes[gLeader st]!.get!.first.second.second.proposed ∧
        n ∉ st.nodes[gLeader st]!.get!.first.second.first.ledger.log) :
    match qy with
    | some q =>
        n ∈ markSlots ((cCtx wf crypto codec tr q).first.second.proposed)
    | none => True := by
  have h1c := h1
  obtain ⟨⟨⟨hinv, hqv, -⟩, -, -⟩, hcg, hloc, -, -⟩ := h1
  obtain ⟨hqs, hqp⟩ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy hqv hloc
  have hl : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨hcg.1.2.2.1, hcg.1.2.2.2.1⟩
  rcases tr with ⟨base, abs⟩
  cases base with
  | global g => exact h2.1.elim
  | local_ d ctx l =>
  cases qy with
  | none => simp at hqs
  | some q =>
  obtain ⟨⟨hd, hnt3⟩, hn5⟩ := h2
  subst hd
  dsimp only at hqp h3 ⊢
  have hPP := good_l_props_pre wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx l, abs⟩ (some q) src at_ cnt h1c ⟨rfl, hn5⟩ hnt3
  dsimp only at hPP
  obtain ⟨hna, hse, -, hec, hleads, hns, -⟩ := hPP
  obtain ⟨-, hqpp⟩ := query_parts wf pcall0 cparams crypto codec st _ _ q hqp hl
  have hqvh := hqpp.2.2.2.2.2.1
  have hlqv := hqpp.2.2.2.2.2.2.1
  obtain ⟨hqlo, hqwin⟩ := query_low_win wf pcall0 crypto codec st _ _ q hqp hl
  obtain ⟨-, -, -, -, -, -, hwoken, -⟩ := hqvh
  obtain ⟨-, -, -, -, -, -, hrec, -⟩ := hlqv
  have hSP := step_checks_pointwise wf pcall0 cparams crypto codec st
      (gLeader st) _ q hqp hl
  dsimp only at hSP
  have hmE : st.nodes[gLeader st]!.get!.first.second.second.epoch = maxEpoch st :=
    le_antisymm ((maxEpoch_is st _ hl).1 _ hl) (Nat.le_of_not_lt hn5)
  have hEc := ((glf_inv hinv).2.1 _ hl).2 (hmE ▸ h4.2)
  rw [hmE] at hEc
  have hc1 : edgeCheckEpoch q (maxEpoch st)
      st.nodes[gLeader st]!.get!.first.second.second.ecert () = true := by
    rw [hSP.1]; exact hEc.1
  have hc2 :
      edgeMerge q (maxEpoch st) st.nodes[gLeader st]!.get!.first.second.second.ecert =
      lMerge pcall0 codec st := hSP.2.1 _ _
  have hMC := merged_checks wf pcall0 cparams crypto codec st (gLeader st) _
    q (maxEpoch st)
    st.nodes[gLeader st]!.get!.first.second.second.ecert hqp hl hinv ⟨hc1, hc2 ▸ h5.1⟩
  dsimp only at hMC
  rw [hc2] at hMC
  have hnt : (match EnumeratedNetwork.transitionEvent crypto
      (EnumeratedNetwork.Transition.local_ (gLeader st) ctx l) with
      | .timeout _ => true | _ => false) = false := by
    revert hnt3; cases l <;> simp [EnumeratedNetwork.transitionEvent]
  have hshape := proposals_shape wf crypto codec
    (⟨.local_ (gLeader st) ctx l, abs⟩ : Transition P1 P2 P4 Nonce) q trivial
  have hmarks := cCtx_markSlots wf crypto codec
    (⟨.local_ (gLeader st) ctx l, abs⟩ : Transition P1 P2 P4 Nonce) q trivial
  dsimp only at hshape hmarks
  have hqp' := hqp
  generalize hevt : EnumeratedNetwork.transitionEvent crypto
    (EnumeratedNetwork.Transition.local_ (gLeader st) ctx l)
    = evt at hna hse hns hnt hshape hmarks h3 hqp'
  leaf_norm at *
  have hlead : stepLeads codec evt q = true := by
    simp only [stepLeads, hse, Bool.and_eq_true, Bool.not_eq_true', hleads]
    refine ⟨⟨?_, trivial⟩, by simpa using hns⟩
    revert hnt; cases evt <;> simp
  have hecert : stepEcert codec evt q =
      st.nodes[gLeader st]!.get!.first.second.second.ecert := by
    simp only [stepEcert, Option.isNone_iff_eq_none] at hna ⊢
    simp only [hna, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hec]
  have hsmL : stepOm codec evt q = lMerge pcall0 codec st := by
    simp only [stepOm, hlead, Bool.true_or, ↓reduceIte, hse, hecert]
    exact hc2
  obtain ⟨hWlow, hWhi⟩ := h4.1.1 ⟨h4.2, h5.1⟩
  have hxo : st.nodes[gLeader st]!.get!.first.second.first.ledger.low ≤
      st.nodes[gLeader st]!.get!.first.second.first.ledger.exec :=
    (hinv.2.2.2.1 (gLeader st) hl).1.2.2.2.1
  have hsmlow : (stepOm codec evt q).isSome = true →
      (stepOm codec evt q).get!.low ≤
        st.nodes[gLeader st]!.get!.first.second.first.ledger.exec := by
    intro _
    rw [hsmL]
    unfold SeqNum at *
    (leaf_norm at *; omega)
  have hFW :=
      good_fresh_slot_w wf pcall0 cparams crypto codec st (gLeader st) evt
      q hqp' hl hsmlow
  dsimp only at hFW
  have hstart := hFW.1
  have hinst : (stepOm codec evt q).isSome = true →
      (stepOm codec evt q).get!.low ≤ q.first.second.first.low () := by
    intro _
    rw [hsmL, hqlo]
    exact hWlow
  have hlim : stepLimit codec evt q = win st := by
    rw [(stepKlead_of_low _ _ _ hinst).2.2.1]
    simp only [win, rLo, hqlo, hqwin]
  have hnw : ¬ ReplicatedLogServiceImplementation.woken (mqy q) n =
      true := by
    simp only [ReplicatedLogServiceImplementation.woken]
    leaf_norm
    simp only [hwoken, hrec, Bool.or_eq_true, AbstractCoreReq.WokenAt]
    rintro (h | h)
    · exact h7.1 (by simpa using h)
    · exact h7.2 ((Dafny.Map.mem_iff_contains _ _).2 h)
  have hRC : n ∈ AbstractLog.slotsOf (stepRepro codec evt q) := by
    have hc :
        (stepLeads codec evt q && (stepOm codec evt q).isSome) = true := by
      rw [hlead, hsmL, h5.1]; rfl
    simp only [stepRepro, hc, ↓reduceIte, hstart, hlim]
    rw [hsmL]
    exact repro_covers _ _ _ _ _ _ _ n ⟨h6.1, hWhi n h5.2, h6.2, h5.2, hnw⟩
        (hMC n h5.2)
  rw [hmarks, good_markSlots_is]
  refine ⟨?_, ?_⟩
  · rw [hshape.2, slotsOf_cat]
    exact Or.inl hRC
  · rw [Option.isNone_iff_eq_none.mp h3]
    simp

theorem lead_step_sends {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter) (n : SeqNum)
    (h1 : (GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_))
    (h2 : (match tr.base with
      | .local_ dest _ l => dest = gLeader st ∧
          ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False) ∧ ¬ GS5 st src)
    (h3 : match qy with
      | some q =>
          n ∈ markSlots ((cCtx wf crypto codec tr q).first.second.proposed)
      | none => False)
    (h4 : n ≥ st.nodes[gLeader st]!.get!.first.second.first.ledger.low) :
    Dafny.IMap.Mem (nextState wf pcall0 cparams crypto codec st tr
        qy).extra.first.first.sent (n, maxEpoch st) := by
  have h1c := h1
  have h1d := h1
  obtain ⟨⟨⟨hinv, hqv, -⟩, -, -⟩, hcg, hloc, -, -⟩ := h1d
  obtain ⟨hqs, hqp⟩ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy hqv hloc
  have hLh : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨hcg.1.2.2.1, hcg.1.2.2.2.1⟩
  rcases tr with ⟨base, abs⟩
  cases base with
  | global g => exact h2.1.elim
  | local_ d ctx l =>
  cases qy with
  | none => exact h3.elim
  | some q =>
  obtain ⟨⟨hd, hnt3⟩, hn5⟩ := h2
  subst hd
  have hPP := good_l_props_pre wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx l, abs⟩ (some q) src at_ cnt h1c ⟨rfl, hn5⟩ hnt3
  have hdist := lead_props_distinct wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx l, abs⟩ (some q) ⟨hloc, hqs⟩ hqp
  dsimp only at hPP hdist
  obtain ⟨-, hse, -⟩ := hPP
  obtain ⟨⟨hlL, -, -⟩, hsomeN, -⟩ := nodes_honest st
  have hgi : GoodInvar st := (glf_inv hinv).2.2.2.2.2
  have hLO : gLeader st = AbstractLog.leaderOf (lSt st) (maxEpoch st) := by
    unfold gLeader AbstractLog.leaderOf; rw [hlL]
    exact congrArg
        (fun x => ProtocolDefinitions.leader x st.nodes.length (maxEpoch st))
        hgi.1.symm
  have hLH : AbstractLog.LeaderHonest (lSt st) (maxEpoch st) := by
    rw [AbstractLog.leaderHonest_iff]; rw
        [← hLO, hlL, (hsomeN _ hLh.1).1]; exact hLh
  have hLS := good_l_sends wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx l, abs⟩
    (some q) (maxEpoch st) hloc hqs hqp hinv hnt3 hse ⟨hLO, hLH⟩ hdist
  dsimp only at hLS
  exact (hLS.1 n h4).2 (Or.inr h3)

theorem not_gsc_l {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src)
    (hC : ¬ GSC pcall0 codec st src) :
    ¬ GSC pcall0 codec (nextState wf pcall0 cparams crypto codec st tr qy) src := by
  have hM := lMerge_l wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
  have hS := good_l_sent wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2
  dsimp only at hM hS
  obtain ⟨-, -, hgl, hme, -, -, -, hm1, -⟩ := hM
  obtain ⟨-, -, -, -, -, -, hlow, -⟩ := hS
  rintro ⟨-, b, c, d⟩
  rw [hme] at b
  rw [(hm1 b).2] at c d
  apply hC
  refine ⟨h2.2, b, c, ?_⟩
  unfold rLo at d ⊢
  rw [hgl] at d
  exact lt_of_le_of_lt hlow d

end ReplicatedLogServiceRestriction
