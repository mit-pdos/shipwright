import Lib4H.HotStuffLogService.LedgerCover
import Lib4H.HotStuffLogService.JoinFacts
import Lib4H.HotStuffLogService.LiveClosedLS
import Lib4H.HotStuffLogService.InvarAuthStep

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)

namespace HotStuffLogServiceRestriction

namespace ExecKey

abbrev Cnts := NodeID → ProtocolDefinitions.Counter

def batchRun (wf : Runtime.Message → Bool) (size : NodeID) (c : Cnts) :
    List ClientValueCodec.ClientValue → Cnts × List RClientsAPI.Key
  | [] => (c, [])
  | cv :: cvs =>
    if decide (cv.src < size) && cv.cnt == c cv.src && wf cv.pay then
      let r := batchRun wf size (fun s => if s = cv.src then cv.cnt + 1 else c s) cvs
      (r.1, (cv.src, cv.cnt) :: r.2)
    else
      batchRun wf size c cvs

def slotRun (wf : Runtime.Message → Bool) (size : NodeID) (c : Cnts) :
    Option ViewValue → Cnts × List RClientsAPI.Key
  | some (some w) => batchRun wf size c (ClientValueCodec.decodeBatch w)
  | _ => (c, [])

def canonRun (wf : Runtime.Message → Bool) (size : NodeID) (L : Nat → Option ViewValue) :
    Nat → Cnts
  | 0 => fun _ => 0
  | h + 1 => (slotRun wf size (canonRun wf size L h) (L h)).1

def ExecAt (wf : Runtime.Message → Bool) (size : NodeID) (L : Nat → Option ViewValue)
    (h : Nat) (x : RClientsAPI.Key) : Prop :=
  x ∈ (slotRun wf size (canonRun wf size L h) (L h)).2

section Pure

variable (wf : Runtime.Message → Bool) (size : NodeID)

theorem batch_canon : ∀ (cvs : List ClientValueCodec.ClientValue)
    (l : ExecutionLedger.Ledger) (c : Cnts),
    (∀ s, ExecutionLedger.expected l s = c s) →
    (∀ s, ExecutionLedger.expected (ExecutionLedger.executeBatch wf size l cvs).1 s =
        (batchRun wf size c cvs).1 s) ∧
    (ExecutionLedger.executeBatch wf size l cvs).2.2 = (batchRun wf size c cvs).2 := by
  intro cvs
  induction cvs with
  | nil => intro l c h; exact ⟨h, rfl⟩
  | cons cv cvs ih =>
    intro l c h
    rw [ExecutionLedger.executeBatch, batchRun, h cv.src]
    by_cases hc : (decide (cv.src < size) && cv.cnt == c cv.src && wf cv.pay) = true
    · rw [ite_eq_left hc, ite_eq_left hc]
      obtain ⟨h1, h2⟩ := ih { l with cnts := l.cnts.insert cv.src (cv.cnt + 1) }
        (fun s => if s = cv.src then cv.cnt + 1 else c s)
        (fun s => by rw [ExecutionLedger.expected_insert, h s])
      exact ⟨h1, by simp only [h2]⟩
    · rw [ite_eq_right hc, ite_eq_right hc]; exact ih l c h

theorem batch_mono (s : NodeID) : ∀ (cvs : List ClientValueCodec.ClientValue) (c : Cnts),
    c s ≤ (batchRun wf size c cvs).1 s := by
  intro cvs
  induction cvs with
  | nil => intro c; exact Nat.le_refl _
  | cons cv cvs ih =>
    intro c
    rw [batchRun]
    split
    · rename_i hc
      refine Nat.le_trans ?_ (ih _)
      split
      · rename_i he; subst he
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        rw [← hc.1.2]; exact Nat.le_succ _
      · exact Nat.le_refl _
    · exact ih c

theorem batch_mem : ∀ (cvs : List ClientValueCodec.ClientValue) (c : Cnts) (x : RClientsAPI.Key),
    x ∈ (batchRun wf size c cvs).2 → c x.1 ≤ x.2 ∧ x.2 < (batchRun wf size c cvs).1 x.1 := by
  intro cvs
  induction cvs with
  | nil => intro c x hx; simp [batchRun] at hx
  | cons cv cvs ih =>
    intro c x hx
    rw [batchRun] at hx ⊢
    split at hx
    · rename_i hc
      rw [ite_eq_left hc]
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · refine ⟨by simp [hc.1.2], ?_⟩
        refine Nat.lt_of_lt_of_le ?_ (batch_mono wf size _ cvs _)
        simp
      · obtain ⟨h1, h2⟩ := ih _ x hx
        refine ⟨Nat.le_trans ?_ h1, h2⟩
        split
        · rename_i he; rw [he, ← hc.1.2]; exact Nat.le_succ _
        · exact Nat.le_refl _
    · rename_i hc
      rw [ite_eq_right hc]
      exact ih c x hx

theorem slot_mono (s : NodeID) (c : Cnts) (v : Option ViewValue) :
    c s ≤ (slotRun wf size c v).1 s := by
  unfold slotRun; split
  · exact batch_mono wf size s _ _
  · exact Nat.le_refl _

theorem canonRun_mono (L : Nat → Option ViewValue) (s : NodeID) {h h' : Nat} (hle : h ≤ h') :
    canonRun wf size L h s ≤ canonRun wf size L h' s := by
  induction hle with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (slot_mono wf size s _ _)

theorem canonRun_congr {L L' : Nat → Option ViewValue} :
    ∀ h, (∀ k, k < h → L k = L' k) → canonRun wf size L h = canonRun wf size L' h := by
  intro h
  induction h with
  | zero => intro _; rfl
  | succ h ih =>
    intro hL
    simp only [canonRun]
    rw [ih (fun k hk => hL k (by omega)), hL h (by omega)]

theorem execAt_congr {L L' : Nat → Option ViewValue} {h : Nat} {x : RClientsAPI.Key}
    (hL : ∀ k, k ≤ h → L k = L' k) (hx : ExecAt wf size L h x) : ExecAt wf size L' h x := by
  unfold ExecAt at hx ⊢
  rw [← canonRun_congr wf size h (fun k hk => hL k (by omega)), ← hL h (Nat.le_refl _)]
  exact hx

theorem execAt_some {L : Nat → Option ViewValue} {h : Nat} {x : RClientsAPI.Key}
    (hx : ExecAt wf size L h x) : ∃ w, L h = some (some w) ∧
      x ∈ (batchRun wf size (canonRun wf size L h) (ClientValueCodec.decodeBatch w)).2 := by
  unfold ExecAt slotRun at hx
  split at hx
  · rename_i w hw; exact ⟨w, hw, hx⟩
  · simp at hx

theorem execAt_counter {L : Nat → Option ViewValue} {h : Nat} {x : RClientsAPI.Key}
    (hx : ExecAt wf size L h x) :
    canonRun wf size L h x.1 ≤ x.2 ∧ x.2 < canonRun wf size L (h + 1) x.1 := by
  obtain ⟨w, hw, hm⟩ := execAt_some wf size hx
  have := batch_mem wf size _ _ x hm
  simp only [canonRun, hw, slotRun]
  exact this

theorem executeOne_canon (L : Nat → Option ViewValue) (l : ExecutionLedger.Ledger)
    (hexp : ∀ s, ExecutionLedger.expected l s = canonRun wf size L l.exec s)
    (hlog : ∀ k v, l.log.get? k = some v → L k = some v)
    (v : ViewValue) (hv : l.log.get? l.exec = some v) :
    (∀ s, ExecutionLedger.expected (ExecutionLedger.executeOne wf size l).1 s =
      canonRun wf size L (ExecutionLedger.executeOne wf size l).1.exec s) ∧
    (ExecutionLedger.executeOne wf size l).2.2 =
      (slotRun wf size (canonRun wf size L l.exec) (L l.exec)).2 := by
  rw [(ExecutionLedger.executeOne_fields wf size l).2.2.1]
  have hL := hlog _ _ hv
  have hg : l.log.get! l.exec = v := by simp [Dafny.Map.get!, hv]
  simp only [canonRun, hL]
  unfold ExecutionLedger.executeOne
  dsimp only
  rw [hg]
  cases v with
  | none => exact ⟨fun s => hexp s, rfl⟩
  | some w =>
    simp only [Option.isNone_some, Bool.false_eq_true, ite_false, Option.get!_some, slotRun]
    exact batch_canon wf size _ _ _ (fun s => hexp s)

theorem execute_canon (L : Nat → Option ViewValue) (stop : SeqNum) (b : Nat) :
    ∀ l : ExecutionLedger.Ledger,
    (∀ s, ExecutionLedger.expected l s = canonRun wf size L l.exec s) →
    (∀ k v, l.log.get? k = some v → L k = some v) →
    (∀ s, ExecutionLedger.expected (ExecutionLedger.execute wf size l b stop).1 s =
      canonRun wf size L (ExecutionLedger.execute wf size l b stop).1.exec s) ∧
    (∀ x ∈ (ExecutionLedger.execute wf size l b stop).2.2, ∃ k, ExecAt wf size L k x) ∧
    (∀ k, k < (ExecutionLedger.execute wf size l b stop).1.exec →
      k < l.exec ∨ (l.log.get? k).isSome = true) := by
  induction b with
  | zero =>
    intro l hexp _
    unfold ExecutionLedger.execute
    simp only [true_or, dite_true]
    exact ⟨hexp, by simp, fun k hk => Or.inl hk⟩
  | succ b ih =>
    intro l hexp hlog
    unfold ExecutionLedger.execute
    split
    · exact ⟨hexp, by simp, fun k hk => Or.inl hk⟩
    · rename_i hcond
      have hmem : l.exec ∈ l.log := by
        by_contra hm; exact hcond (Or.inr (Or.inl hm))
      obtain ⟨v, hv⟩ : ∃ v, l.log.get? l.exec = some v := by
        rw [Dafny.Map.mem_iff_get?_isSome] at hmem
        exact Option.isSome_iff_exists.1 hmem
      have h1 := executeOne_canon wf size L l hexp hlog v hv
      have hlog1 := LedgerStep.executeOne_log wf size l
      have hex1 := (ExecutionLedger.executeOne_fields wf size l).2.2.1
      rcases e : ExecutionLedger.executeOne wf size l with ⟨l1, cs, ks⟩
      rw [e] at h1 hlog1 hex1
      obtain ⟨h1, h1k⟩ := h1
      simp only [Nat.add_sub_cancel]
      obtain ⟨h2, h2k, h2e⟩ := ih l1 h1 (by rw [hlog1]; exact hlog)
      rcases e2 : ExecutionLedger.execute wf size l1 b stop with ⟨l2, cs', ks'⟩
      rw [e2] at h2 h2k h2e
      refine ⟨h2, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_append] at hx
        rcases hx with hx | hx
        · exact ⟨l.exec, by unfold ExecAt; simp only at h1k; rw [← h1k]; exact hx⟩
        · exact h2k x hx
      · intro k hk
        rcases h2e k hk with hk | hk
        · simp only at hex1
          rcases Nat.lt_succ_iff_lt_or_eq.1 (hex1 ▸ hk) with hk | hk
          · exact Or.inl hk
          · subst hk; exact Or.inr (by rw [hv]; rfl)
        · simp only at hlog1; rw [hlog1] at hk; exact Or.inr hk

theorem record_exec (l : ExecutionLedger.Ledger) (d : ExecutionLedger.Decision) :
    (ExecutionLedger.record l d).exec = l.exec := by
  unfold ExecutionLedger.record; split <;> rfl

theorem step_canon (period : SeqNum) (L : Nat → Option ViewValue)
    (l : ExecutionLedger.Ledger) (d : ExecutionLedger.Decision) (run : Bool)
    (hexp : ∀ s, ExecutionLedger.expected l s = canonRun wf size L l.exec s)
    (hlog : ∀ k v, (ExecutionLedger.step wf size period l d run).1.log.get? k = some v →
      L k = some v) :
    (∀ s, ExecutionLedger.expected (ExecutionLedger.step wf size period l d run).1 s =
      canonRun wf size L (ExecutionLedger.step wf size period l d run).1.exec s) ∧
    (∀ x ∈ (ExecutionLedger.step wf size period l d run).2.2, ∃ k, ExecAt wf size L k x) ∧
    (∀ k, k < (ExecutionLedger.step wf size period l d run).1.exec →
      k < l.exec ∨ ((ExecutionLedger.step wf size period l d run).1.log.get? k).isSome = true) := by
  have hexp0 : ∀ s, ExecutionLedger.expected (ExecutionLedger.record l d) s =
      canonRun wf size L (ExecutionLedger.record l d).exec s := by
    intro s; rw [LiveGlue.expected_record, record_exec]; exact hexp s
  cases run with
  | false =>
    simp only [ExecutionLedger.step, Bool.false_eq_true, ite_false]
    exact ⟨hexp0, by simp, fun k hk => Or.inl (by rw [record_exec] at hk; exact hk)⟩
  | true =>
    have hl : (ExecutionLedger.step wf size period l d true).1.log =
        (ExecutionLedger.record l d).log := by
      simp only [ExecutionLedger.step, ite_true, ExecutionLedger.run]
      rw [LedgerStep.execute_log]
    simp only [ExecutionLedger.step, ite_true, ExecutionLedger.run] at hl hlog ⊢
    rw [hl] at hlog ⊢
    obtain ⟨h1, h2, h3⟩ := execute_canon wf size L _ _ _ hexp0 hlog
    refine ⟨h1, h2, fun k hk => ?_⟩
    rw [← record_exec l d]; exact h3 k hk

end Pure

variable {M CS P1 P2 Nonce : Type}

noncomputable def decLog (value : ViewProof → ProtocolDefinitions.Value)
    (ex : AbstractChain.ExtraState P1) : Nat → Option ViewValue :=
  fun h => (decidedBlock ex h).map fun b => HotStuffBlock.valueOf b value

noncomputable def canonExpected (value : ViewProof → ProtocolDefinitions.Value)
    (wf : Runtime.Message → Bool) (size : NodeID) (ex : AbstractChain.ExtraState P1)
    (h : Nat) : Cnts :=
  canonRun wf size (decLog value ex) h

def ExecKey (value : ViewProof → ProtocolDefinitions.Value) (wf : Runtime.Message → Bool)
    (size : NodeID) (ex : AbstractChain.ExtraState P1) (x : RClientsAPI.Key) : Prop :=
  ∃ h, ExecAt wf size (decLog value ex) h x

def Uniq (ex : AbstractChain.ExtraState P1) : Prop :=
  ∀ n b b', DecidedBlock ex n b → DecidedBlock ex n b' → b = b'

section State

variable (value : ViewProof → ProtocolDefinitions.Value) (wf : Runtime.Message → Bool)
  (size : NodeID)

theorem decidedBlock_eq {ex : AbstractChain.ExtraState P1} (hu : Uniq ex) {n : Nat}
    {b : HotStuffBlock.Block} (hb : DecidedBlock ex n b) : decidedBlock ex n = some b := by
  have hx : ∃ b, DecidedBlock ex n b := ⟨b, hb⟩
  unfold decidedBlock
  rw [dite_eq_left hx]
  exact congrArg some (hu _ _ _ (Classical.choose_spec hx) hb)

theorem decLog_decided {ex : AbstractChain.ExtraState P1} {h : Nat} {v : ViewValue}
    (hv : decLog value ex h = some v) :
    ∃ b, DecidedBlock ex h b ∧ HotStuffBlock.valueOf b value = v := by
  unfold decLog at hv
  cases e : decidedBlock ex h with
  | none => rw [e] at hv; cases hv
  | some b => rw [e] at hv; cases hv; exact ⟨b, JoinFacts.decidedBlock_spec e, rfl⟩

theorem decLog_stable {ex ex' : AbstractChain.ExtraState P1}
    (hstab : ∀ m b, DecidedBlock ex m b → DecidedBlock ex' m b) (hu : Uniq ex) (hu' : Uniq ex')
    {k : Nat} {b : HotStuffBlock.Block} (hb : DecidedBlock ex k b) :
    decLog value ex k = decLog value ex' k := by
  unfold decLog; rw [decidedBlock_eq hu hb, decidedBlock_eq hu' (hstab _ _ hb)]

theorem logOf_decLog {st : State P1 P2} {n : Nat} {v : ViewValue}
    (h : logOf value st n = some v) : decLog value (MeasureV3.Ex st) n = some v := by
  unfold logOf at h
  split at h
  · exact h
  · cases h

theorem execKey_mono {ex ex' : AbstractChain.ExtraState P1}
    (hstab : ∀ m b, DecidedBlock ex m b → DecidedBlock ex' m b) (hu : Uniq ex) (hu' : Uniq ex')
    (hdown : LiveClosedLS.DecidedDownClosed ex) {x : RClientsAPI.Key}
    (hx : ExecKey value wf size ex x) : ExecKey value wf size ex' x := by
  obtain ⟨h, hh⟩ := hx
  obtain ⟨w, hw, -⟩ := execAt_some wf size hh
  obtain ⟨b, hb, -⟩ := decLog_decided value hw
  refine ⟨h, execAt_congr wf size (fun k hk => ?_) hh⟩
  obtain ⟨b', hb'⟩ := hdown h b k hb hk
  exact decLog_stable value hstab hu hu' hb'

theorem execKey_next (wf' : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinv : Invar wf' pcall0 crypto codec st)
    (hdown : LiveClosedLS.DecidedDownClosed (MeasureV3.Ex st)) {x : RClientsAPI.Key}
    (hx : ExecKey value wf size (MeasureV3.Ex st) x) :
    ExecKey value wf size (MeasureV3.Ex (nextState wf' pcall0 crypto codec st tr qy)) x :=
  execKey_mono value wf size (LiveClosedLS.decided_stab wf' pcall0 crypto codec st tr qy)
    (LogFacts.decided_unique hinv.1)
    (InvarAuthStep.decidedUnique_next wf' pcall0 crypto codec st tr qy hinv).2 hdown hx

def DecidedNonBatch (ex : AbstractChain.ExtraState P1) : Prop :=
  ∀ h b w, DecidedBlock ex h b → HotStuffBlock.valueOf b value = some w →
    ClientValueCodec.isBatch w = false

def ExpectedCanon (st : State P1 P2) : Prop :=
  ∀ id n, HonestNode st.nodes id n →
    (∀ s, ExecutionLedger.expected n.second.ledger s =
      canonExpected value wf size (MeasureV3.Ex st) n.second.ledger.exec s) ∧
    ∀ k, k < n.second.ledger.exec → (n.second.ledger.log.get? k).isSome = true

theorem expected_eq_canon {st : State P1 P2} (hc : ExpectedCanon value wf size st)
    {m src : NodeID} {n : Node} (hn : HonestNode st.nodes m n) :
    Measure.expectedAt st m src =
      canonExpected value wf size (MeasureV3.Ex st) n.second.ledger.exec src :=
  (LiveGlue.expectedAt_honest hn src).trans ((hc m n hn).1 src)

theorem expectedCanon_init {wf : Runtime.Message → Bool} {pcall0 : PrePrivateCall M CS CL P1 P2} {st : State P1 P2}
    (hi : ChildInit pcall0 st) : ExpectedCanon value wf size st := by
  intro id n hn
  obtain ⟨-, -, h3⟩ := node_init hi hn
  rw [h3]
  refine ⟨fun s => ?_, fun k hk => ?_⟩
  · simp [AbstractRClients.initNode, ExecutionLedger.init, canonExpected, canonRun,
      ExecutionLedger.expected_eq_get?]
  · simp [AbstractRClients.initNode, ExecutionLedger.init] at hk

theorem ledger_canon_step (period : SeqNum) {ex ex' : AbstractChain.ExtraState P1}
    (hstab : ∀ m b, DecidedBlock ex m b → DecidedBlock ex' m b) (hu : Uniq ex) (hu' : Uniq ex')
    (l : ExecutionLedger.Ledger) (d : ExecutionLedger.Decision) (run : Bool)
    (hexp : ∀ s, ExecutionLedger.expected l s = canonExpected value wf size ex l.exec s)
    (hbelow : ∀ k, k < l.exec → (l.log.get? k).isSome = true)
    (hlog0 : ∀ k v, l.log.get? k = some v → decLog value ex k = some v)
    (hlog : ∀ k v, (ExecutionLedger.step wf size period l d run).1.log.get? k = some v →
      decLog value ex' k = some v) :
    (∀ s, ExecutionLedger.expected (ExecutionLedger.step wf size period l d run).1 s =
      canonExpected value wf size ex' (ExecutionLedger.step wf size period l d run).1.exec s) ∧
    (∀ k, k < (ExecutionLedger.step wf size period l d run).1.exec →
      ((ExecutionLedger.step wf size period l d run).1.log.get? k).isSome = true) ∧
    ∀ x ∈ (ExecutionLedger.step wf size period l d run).2.2, ExecKey value wf size ex' x := by
  have hexp' : ∀ s, ExecutionLedger.expected l s =
      canonRun wf size (decLog value ex') l.exec s := by
    intro s
    rw [hexp s]
    refine congrFun (canonRun_congr wf size l.exec fun k hk => ?_) s
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hbelow k hk)
    obtain ⟨b, hb, -⟩ := decLog_decided value (hlog0 k v hv)
    exact decLog_stable value hstab hu hu' hb
  obtain ⟨h1, h2, h3⟩ := step_canon wf size period (decLog value ex') l d run hexp' hlog
  refine ⟨h1, fun k hk => ?_, h2⟩
  rcases h3 k hk with hk | hk
  · rw [LedgerCover.step_log_eq]; exact LedgerCover.record_some _ _ k (hbelow k hk)
  · exact hk

theorem execKey_of_step (period : SeqNum) {ex : AbstractChain.ExtraState P1}
    (l : ExecutionLedger.Ledger) (d : ExecutionLedger.Decision) (run : Bool)
    (hexp : ∀ s, ExecutionLedger.expected l s = canonExpected value wf size ex l.exec s)
    (hlog : ∀ k v, (ExecutionLedger.step wf size period l d run).1.log.get? k = some v →
      decLog value ex k = some v)
    {x : RClientsAPI.Key} (hx : x ∈ (ExecutionLedger.step wf size period l d run).2.2) :
    ExecKey value wf size ex x :=
  (step_canon wf size period _ l d run hexp hlog).2.1 x hx

theorem nextKey_not_execAt_below {st : State P1 P2} (hc : ExpectedCanon value wf size st)
    {m src : NodeID} {n : Node} (hn : HonestNode st.nodes m n) {h : Nat}
    (hx : ExecAt wf size (decLog value (MeasureV3.Ex st)) h (Measure.nextKey st m src)) :
    n.second.ledger.exec ≤ h := by
  have he := expected_eq_canon value wf size hc (src := src) hn
  have h2 := (execAt_counter wf size hx).2
  have e1 : (Measure.nextKey st m src).2 =
      canonRun wf size (decLog value (MeasureV3.Ex st)) n.second.ledger.exec src := he
  have e2 : (Measure.nextKey st m src).1 = src := rfl
  rw [e1, e2] at h2
  apply Nat.le_of_not_lt
  intro hlt
  have := canonRun_mono wf size (decLog value (MeasureV3.Ex st)) src
    (h := h + 1) (h' := n.second.ledger.exec) (by omega)
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h2 this)

end State

theorem expectedCanon_next (wf : Runtime.Message → Bool) (size : NodeID)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinv : Invar wf pcall0 crypto codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy)
    (hsize : (clSt st).extra.params.issuers = size)
    (hc : ExpectedCanon reqValue wf size st) :
    ExpectedCanon reqValue wf size (nextState wf pcall0 crypto codec st tr qy) := by
  intro id node' hn'
  obtain ⟨n, hn, -, -, e3⟩ := JoinStep.nextState_honest wf pcall0 crypto codec st tr qy hn'
  have hnv := hinv.2.2.2 id n hn
  have hlog0 : ∀ k v, n.second.ledger.log.get? k = some v →
      decLog reqValue (MeasureV3.Ex st) k = some v :=
    fun k v h => logOf_decLog _ (hnv.2.2.2.2.2.1.2 k v h)
  have hstab := LiveClosedLS.decided_stab wf pcall0 crypto codec st tr qy
  have hu : Uniq (MeasureV3.Ex st) := LogFacts.decided_unique hinv.1
  have hu' := (InvarAuthStep.decidedUnique_next wf pcall0 crypto codec st tr qy hinv).2
  have hlog : ∀ k v, node'.second.ledger.log.get? k = some v →
      decLog reqValue
        (MeasureV3.Ex (nextState wf pcall0 crypto codec st tr qy)) k = some v :=
    fun k v h => logOf_decLog _
      (LedgerStep.ledgerLogged_next wf pcall0 crypto codec st tr qy hinv hqv hn' k v h)
  obtain ⟨hexp, hbelow⟩ := hc id n hn
  have hcases : node'.second.ledger = n.second.ledger ∨
      ∃ d run, node'.second.ledger =
        (ExecutionLedger.step wf size 0 n.second.ledger d run).1 := by
    rw [e3]
    unfold AbstractRClients.nextNode
    split
    · rename_i dest c l hb
      split
      · rename_i hid
        subst hid
        by_cases hl : ∃ t, l = .timeout t
        · obtain ⟨t, rfl⟩ := hl
          left; rw [NodeStep.rc_timeout _ crypto _ _ n.second hb]
        · right
          obtain ⟨q, trctx, l0, _, htb, hcc, -⟩ :=
            LedgerStep.clCtx_at wf pcall0 crypto codec st tr qy hqv hb hn
          rw [NodeStep.rc_ledger _ crypto _ _ n.second hb
            (fun t e => hl ⟨t, e⟩)]
          subst hcc
          rw [← hsize]
          exact ⟨_, _, rfl⟩
      · left; rfl
    · left; rfl
  rcases hcases with he | ⟨d, run, he⟩
  · rw [he] at hlog ⊢
    refine ⟨fun s => ?_, hbelow⟩
    rw [hexp s]
    refine congrFun (canonRun_congr wf size _ fun k hk => ?_) s
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hbelow k hk)
    obtain ⟨b, hb, -⟩ := decLog_decided _ (hlog0 k v hv)
    exact decLog_stable _ hstab hu hu' hb
  · rw [he] at hlog ⊢
    obtain ⟨h1, h2, -⟩ :=
      ledger_canon_step _ wf size 0 hstab hu hu' _ d run hexp hbelow hlog0 hlog
    exact ⟨h1, h2⟩

theorem execKey_of_executed (wf : Runtime.Message → Bool) (size : NodeID)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hinv : Invar wf pcall0 crypto codec st)
    (hqv : ProofBuilder.QueryValidity crypto codec
      ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
        (Nonce := Nonce)).Qyp crypto codec pcall0) st tr.base qy)
    (hsize : (clSt st).extra.params.issuers = size)
    (hcan : ExpectedCanon reqValue wf size st)
    {d : NodeID} {c : RClientsAPI.Context} {l : EnumeratedNetwork.LocalTransition Nonce}
    (hb : (JoinStep.clTr wf crypto codec st tr qy).base = .local_ d c l)
    {n : Node} (hn : HonestNode st.nodes d n) {x : RClientsAPI.Key}
    (hx : x ∈ (AbstractRClients.stepped (clSt st).extra.params n.second
      c).2.2) :
    ExecKey reqValue wf size (MeasureV3.Ex st) x := by
  obtain ⟨q, trctx, l0, _, htb, hc, hch, hcs, hcl⟩ :=
    LedgerStep.clCtx_at wf pcall0 crypto codec st tr qy hqv hb hn
  subst hc
  have hnv := hinv.2.2.2 d n hn
  have hhon : HonestNode (chainSt st).nodes d n.first.first :=
    honest_nodes1 (honest_nodes1 hn)
  have hu : Uniq (MeasureV3.Ex st) := LogFacts.decided_unique hinv.1
  set evt := EnumeratedNetwork.transitionEvent crypto tr.base
  set r := HotStuffLogServiceImplementation.readings wf codec evt q
    trctx.checkRequest
  have hx' : x ∈ (ExecutionLedger.step wf size 0 n.second.ledger r.decision
      r.run).2.2 := by
    rw [← hsize]; exact hx
  refine execKey_of_step _ wf size 0 _ _ r.run (hcan d n hn).1 ?_ hx'
  intro k v hk
  rcases LedgerStep.step_log wf size 0 _ _ r.run k v hk with hold | hdec
  · exact logOf_decLog _ (hnv.2.2.2.2.2.1.2 k v hold)
  · have hde := decision_eq wf codec evt q trctx.checkRequest
      (chainPC pcall0 codec) (chainSt st) (clSt st) d n
      (hch.1 n.first.first hhon).1 hcs hcl
    rw [hde] at hdec
    obtain ⟨-, b, hb', hvb⟩ := decision_decided wf (chainPC pcall0 codec)
      (chainSt st) hch.2.2.2.2.1 n d _ trctx.checkRequest hnv.1 hdec
    show Option.map _ (decidedBlock (MeasureV3.Ex st) k) = some v
    rw [decidedBlock_eq hu hb']
    exact congrArg some hvb.symm

end ExecKey

end HotStuffLogServiceRestriction
