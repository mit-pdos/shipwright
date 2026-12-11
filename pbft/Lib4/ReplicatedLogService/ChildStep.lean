import Lib4.ReplicatedLogService.Child
import Lib4.ReplicatedLogService.Ledger

open Runtime (NodeID Time Event)
open ProtocolDefinitions (SeqNum ViewValue ViewProof Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical
open CoreStep

namespace ReplicatedLogServiceRestriction

theorem rls_c_install_shape (l : ExecutionLedger.Ledger) (h : SeqNum)
    (cnts : List Counter) (hl : h > l.low) :
    (ExecutionLedger.install l h cnts).exec =
      (if h > l.exec then h else l.exec) ∧
    (ExecutionLedger.install l h cnts).low = h ∧
    (ExecutionLedger.install l h cnts).log =
      l.log.filter (fun n => decide (n ≥ h)) ∧
    ((ExecutionLedger.install l h cnts).exec = l.exec →
      (ExecutionLedger.install l h cnts).cnts = l.cnts) := by
  unfold ExecutionLedger.install ExecutionLedger.compact
  by_cases hx : h > l.exec
  · simp only [hx, ↓reduceIte, hl, true_and]
    intro e; unfold SeqNum at *; omega
  · simp [hx, hl]

theorem rls_c_ledgerAfter_grows_aux {P2 : Type}
    (mpcall : AbstractLogManager.PrivateCall P2) (mpriv : P2)
    (l : ExecutionLedger.Ledger) (stable : Option
        (SeqNum × Runtime.Message × Runtime.Message)) :
    (LeafStep.ledgerAfter mpcall mpriv l stable).exec ≥ l.exec ∧
    (LeafStep.ledgerAfter mpcall mpriv l stable).low ≥ l.low ∧
    ((LeafStep.ledgerAfter mpcall mpriv l stable).exec ≥
        (LeafStep.ledgerAfter mpcall mpriv l stable).low ∨ l.exec < l.low) ∧
    (∀ m, m ∈ l.log ∧ m ≥ (LeafStep.ledgerAfter mpcall mpriv l stable).low →
      m ∈ (LeafStep.ledgerAfter mpcall mpriv l stable).log ∧
        (LeafStep.ledgerAfter mpcall mpriv l stable).log.get! m = l.log.get! m) ∧
    (∀ m, m ∈ (LeafStep.ledgerAfter mpcall mpriv l stable).log → m ∈ l.log ∧
        (LeafStep.ledgerAfter mpcall mpriv l stable).log.get! m = l.log.get! m) ∧
    (∀ m, HasSlot l m → HasSlot (LeafStep.ledgerAfter mpcall mpriv l stable) m) ∧
    ((LeafStep.ledgerAfter mpcall mpriv l stable).exec = l.exec →
        (LeafStep.ledgerAfter mpcall mpriv l stable).cnts = l.cnts) ∧
    ((∀ m, m ∈ l.log → m ≥ l.low) → ∀ m,
        m ∈ (LeafStep.ledgerAfter mpcall mpriv l stable).log →
        m ≥ (LeafStep.ledgerAfter mpcall mpriv l stable).low) := by
  unfold LeafStep.ledgerAfter
  by_cases hc : LeafStep.Stabilizes mpcall mpriv l.low stable
  · rw [LeafStep.ite_true_c hc]
    obtain ⟨e1, e2, e3, e4⟩ := rls_c_install_shape l stable.get!.1
      (CheckpointCodec.decodeState stable.get!.2.2).cnts hc.2.1
    have hl := hc.2.1
    generalize ExecutionLedger.install l stable.get!.1
      (CheckpointCodec.decodeState stable.get!.2.2).cnts = l' at e1 e2 e3 e4 ⊢
    generalize stable.get!.1 = h at e1 e2 e3 e4 hl ⊢
    unfold SeqNum at *
    have hf : ∀ m, m ∈ l'.log ↔ m ∈ l.log ∧ m ≥ h := by
      intro m; rw [e3, Dafny.Map.mem_filter]; simp
    have hg :
        ∀ m, l'.log.get! m = (if m ≥ h then l.log.get! m else default) := by
      intro m; rw [e3]; simp only [Dafny.Map.get!, Dafny.Map.get?_filter]
      split_ifs <;> simp_all
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, e4, ?_⟩
    · rw [e1]; by_cases hx : h > l.exec <;> simp [hx]; omega
    · rw [e2]; omega
    · left; rw [e1, e2]; by_cases hx : h > l.exec <;> simp [hx]; omega
    · rintro m ⟨hm, hge⟩
      rw [e2] at hge
      exact ⟨(hf m).2 ⟨hm, hge⟩, by rw [hg]; simp [hge]⟩
    · intro m hm
      have := (hf m).1 hm
      exact ⟨this.1, by rw [hg]; simp [this.2]⟩
    · rintro m (hm | hm)
      · by_cases hge : m ≥ h
        · exact Or.inl ((hf m).2 ⟨hm, hge⟩)
        · right; rw [e2]; exact Nat.lt_of_not_le hge
      · right; rw [e2]; exact Nat.lt_trans hm hl
    · intro _ m hm
      rw [e2]; exact ((hf m).1 hm).2
  · rw [LeafStep.ite_false_c hc]
    refine ⟨le_refl _, le_refl _, ?_, fun m hm => ⟨hm.1, rfl⟩,
      fun m hm => ⟨hm, rfl⟩, fun m hm => hm, fun _ => rfl, fun h => h⟩
    unfold SeqNum at *
    omega

theorem stepNode_ok {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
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
      | .global _ => True) :
    match tr.base with
    | .local_ dest _ _ =>
        NodeOk wf (nextState wf pcall0 cparams crypto codec st tr qy) dest
    | .global _ => True := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨id, ctx, l⟩
  · exact h1.elim
  rcases qy with _ | q
  · simp at h2
  have hnt : ¬ (match EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l) with
      | .timeout _ => True | _ => False) := by
    cases l with
    | timeout t => exact absurd trivial h5
    | interrupt => simp [EnumeratedNetwork.transitionEvent]
    | message a b c d => simp [EnumeratedNetwork.transitionEvent]
  have hLL :=
      log_local wf pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩
      (some q) h1 h2 h3 h4
  have hDF := decision_facts wf pcall0 cparams crypto codec st
    ⟨.local_ id ctx l, abs⟩ (some q) h1 h2 h3 h4
  have hXC := xc_local (hcore := hcore) wf pcall0 cparams crypto codec st
      ⟨.local_ id ctx l, abs⟩ (some q) h1 h2
  simp only at h1 h3 h5 hLL hDF hXC ⊢
  obtain ⟨hext, _, _, _, _, _, hnodes⟩ := hLL
  obtain ⟨_, _, d3, d4, d5, _⟩ := hDF
  obtain ⟨hlen, hxc⟩ := hXC
  intro _
  obtain ⟨hsome', hled⟩ := hxc id h1
  obtain ⟨_, hdsub, _⟩ := hnodes id h1
  dsimp only
  rw [hled, LeafStep.ite_true_c ⟨rfl, hnt⟩,
    issuers_next wf pcall0 cparams crypto codec st id ctx l abs q h1]
  generalize hE : EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l) = evt at *
  generalize hR :
    logRes wf pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩ (some q) =
    res at *
  obtain ⟨hex, hdone⟩ := h4.2.2.2.1 id h1
  have hl0 : (stepLedger0 wf codec st id evt q ctx.checkRequest).low =
      st.nodes[id]!.get!.first.second.first.ledger.low :=
    LeafStep.step_low _ _ _ _ _ _
  have hSO := stepOk wf st.extra.first.first.log
    (nextState wf pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩
        (some q)).extra.first.first.log
    (issuers st) (period st) st.nodes[id]!.get!.first.second.first.ledger
      (decision codec evt q ctx.checkRequest)
    (match (generalizing := false) evt with | .message _ _ => true | _ => false)
    hex hext (fun ⟨a, _, c⟩ => by
      obtain ⟨m1, m2⟩ := d5 ⟨a, c⟩
      obtain ⟨m3, m4⟩ := hext _ m1
      exact ⟨m3, by rw [m4, ← m2]⟩)
  have hLA :=
    rls_c_ledgerAfter_grows_aux (lpc pcall0 codec)
    st.extra.first.second.first.priv
    (stepLedger0 wf codec st id evt q ctx.checkRequest) (stepStable codec evt q ctx.checkRequest)
  obtain ⟨_, _, _, _, _, hslot, _, _⟩ := hLA
  have hin : ∀ n, HasSlot (stepLedger0 wf codec st id evt q ctx.checkRequest) n →
      n ∈ (stepLedger wf pcall0 codec st id evt q ctx.checkRequest).log ∨
        n < (stepLedger wf pcall0 codec st id evt q ctx.checkRequest).low := hslot
  have hold : ∀ n, n ∈ st.nodes[id]!.get!.first.second.first.ledger.log ∨
      n < st.nodes[id]!.get!.first.second.first.ledger.low →
      HasSlot (stepLedger0 wf codec st id evt q ctx.checkRequest) n := by
    rintro n (hn | hn)
    · exact Or.inl ((hSO.2 n).2 (Or.inl hn))
    · right; rw [hl0]; exact hn
  refine ⟨?_, ?_⟩
  ·
    unfold stepLedger LeafStep.ledgerAfter
    by_cases hc : StepStabilizes wf pcall0 codec st id evt q ctx.checkRequest
    · have hc' : LeafStep.Stabilizes (lpc pcall0 codec)
          st.extra.first.second.first.priv
          (stepLedger0 wf codec st id evt q ctx.checkRequest).low
          (stepStable codec evt q ctx.checkRequest) := by
        rw [hl0]; exact hc
      rw [LeafStep.ite_true_c hc']
      have hSI := stable_is_cast wf pcall0 cparams crypto codec st id _ q ctx.checkRequest
          (hE ▸ h3) h1 hc
      have hCF := castFold_extend _ _ _ _ _
        (h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 _ hSI) hext
      obtain ⟨c1, c2, c3⟩ := hCF
      exact (install_ok wf _ (issuers st) _ _ _ hSO.1 c1 c2
          (fold_size _ _ _ _) c3).1
    · have hc' : ¬ LeafStep.Stabilizes (lpc pcall0 codec)
          st.extra.first.second.first.priv
          (stepLedger0 wf codec st id evt q ctx.checkRequest).low
          (stepStable codec evt q ctx.checkRequest) := by
        rw [hl0]; exact hc
      rw [LeafStep.ite_false_c hc']
      exact hSO.1
  · intro n hn
    have hn' := hdsub hn
    apply hin
    by_cases hnd : n ∈ st.nodes[id]!.get!.first.first.done
    · exact hold n (hdone n hnd)
    · by_cases hrs : res.isSome = true
      · rw [LeafStep.ite_true_c ⟨rfl, hrs⟩] at hn'
        have hn1 : n = res.get!.1 := by
          rcases hn' with h | h
          · exact absurd h hnd
          · exact h
        by_cases hge : n ≥ st.nodes[id]!.get!.first.second.first.ledger.low
        · have hd0 := d4 ⟨hrs, hn1 ▸ hge, hn1 ▸ hnd⟩
          have hr := d3 ⟨hrs, hn1 ▸ hge, hd0⟩
          have hD : decision codec evt q ctx.checkRequest = decision0 q ctx.checkRequest := by
            simp only [decision, hd0, ↓reduceIte]
          left
          refine (hSO.2 n).2 (Or.inr ⟨?_, ?_, hge⟩)
          · rw [hD]; exact hd0
          · rw [hD, ← hr]; exact hn1
        · right; rw [hl0]; exact Nat.lt_of_not_le hge
      · rw [LeafStep.ite_false_c (fun h => hrs h.2)] at hn'
        exact absurd hn' hnd

theorem stepLedger_ge {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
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
      | .global _ => True) :
    match tr.base, qy with
    | .local_ id ctx _, some q =>
      let evt := EnumeratedNetwork.transitionEvent crypto tr.base
      ∀ s : NodeID, s < issuers st →
        ExecutionLedger.expected (stepLedger wf pcall0 codec st id evt q ctx.checkRequest) s ≥
          ExecutionLedger.expected (stepLedger0 wf codec st id evt q ctx.checkRequest) s
    | _, _ => True := by
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨id, ctx, l⟩
  · exact h1.elim
  rcases qy with _ | q
  · simp at h2
  have hLL :=
      log_local wf pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩
      (some q) h1 h2 h3 h4
  have hDF := decision_facts wf pcall0 cparams crypto codec st
    ⟨.local_ id ctx l, abs⟩ (some q) h1 h2 h3 h4
  simp only at h1 h3 h5 hLL hDF ⊢
  obtain ⟨hext, _⟩ := hLL
  obtain ⟨_, _, _, _, d5, _⟩ := hDF
  intro s hs
  have hl0 : (stepLedger0 wf codec st id
      (EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l)) q ctx.checkRequest).low =
      st.nodes[id]!.get!.first.second.first.ledger.low :=
        LeafStep.step_low _ _ _ _ _ _
  unfold stepLedger
  by_cases hc : StepStabilizes wf pcall0 codec st id
      (EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l)) q ctx.checkRequest
  swap
  · have hc' : ¬ LeafStep.Stabilizes (lpc pcall0 codec)
        st.extra.first.second.first.priv
        (stepLedger0 wf codec st id
            (EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l)) q ctx.checkRequest).low
        (stepStable codec (EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l))
            q ctx.checkRequest) := by
      rw [hl0]; exact hc
    rw [LeafStep.ledgerAfter, LeafStep.ite_false_c hc']
  have hc' : LeafStep.Stabilizes (lpc pcall0 codec)
      st.extra.first.second.first.priv
      (stepLedger0 wf codec st id
          (EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l)) q ctx.checkRequest).low
      (stepStable codec (EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l))
          q ctx.checkRequest) := by
    rw [hl0]; exact hc
  rw [LeafStep.ledgerAfter, LeafStep.ite_true_c hc']
  obtain ⟨hex, _⟩ := h4.2.2.2.1 id h1
  have hSO := stepOk wf st.extra.first.first.log
    (nextState wf pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩
        (some q)).extra.first.first.log
    (issuers st) (period st) st.nodes[id]!.get!.first.second.first.ledger
    (decision codec (EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l)) q
      ctx.checkRequest)
    (match EnumeratedNetwork.transitionEvent crypto
        (.local_ id ctx l) with | .message _ _ => true | _ => false)
    hex hext (fun ⟨a, _, c⟩ => by
      obtain ⟨m1, m2⟩ := d5 ⟨a, c⟩
      obtain ⟨m3, m4⟩ := hext _ m1
      exact ⟨m3, by rw [m4, ← m2]⟩)
  have hSI := stable_is_cast wf pcall0 cparams crypto codec st id _ q ctx.checkRequest h3 h1 hc
  have hCF := castFold_extend _ _ _ _ _
    (h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 _ hSI) hext
  obtain ⟨c1, c2, c3⟩ := hCF
  exact (install_ok wf _ (issuers st) _ _ _ hSO.1 c1 c2 (fold_size _ _ _ _)
      c3).2.2.2.2.2.2 s hs

theorem rls_c_execute_exec_c (wf : Runtime.Message → Bool) (size : Nat)
    (xn : ExecutionLedger.Ledger) (budget : Nat) (stop : SeqNum) :
    (ExecutionLedger.execute wf size xn budget stop).1.exec ≥ xn.exec := by
  induction budget generalizing xn with
  | zero => rw [ExecutionLedger.execute]; simp
  | succ b ih =>
    rw [ExecutionLedger.execute]
    split
    · exact le_refl _
    · have e1 : (ExecutionLedger.executeOne wf size xn).1.exec =
          xn.exec + 1 := (ExecutionLedger.executeOne_fields wf size xn).2.2.1
      have := ih (ExecutionLedger.executeOne wf size xn).1
      simp only [Nat.add_sub_cancel] at this ⊢
      rw [e1] at this; exact le_trans (Nat.le_succ _) this

theorem rls_cx_step_exec_grows_aux (wf : Runtime.Message → Bool) (size : Nat)
    (period : SeqNum) (id : NodeID)
    (xn : ExecutionLedger.Ledger) (d : ExecutionLedger.Decision) (run : Bool) :
    (ExecutionLedger.step wf size period xn d run).1.exec ≥ xn.exec := by
  have _ := id
  have hR : (ExecutionLedger.record xn d).exec = xn.exec := by
    unfold ExecutionLedger.record; split <;> rfl
  unfold ExecutionLedger.step
  split
  · simp only [ExecutionLedger.run]
    exact hR ▸ rls_c_execute_exec_c _ _ _ _ _
  · exact le_of_eq hR.symm

theorem expected_of_cnts (l1 l2 : ExecutionLedger.Ledger)
    (h : l1.cnts = l2.cnts) (src : NodeID) : ExecutionLedger.expected l1 src =
      ExecutionLedger.expected l2 src := by
  unfold ExecutionLedger.expected
  simp only [h]

theorem stepExpected_at {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event) (q : Query)
    (chk : ReplicatedLogServiceAPI.CheckQ)
    (h3 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt q)
    (h1 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) (s : NodeID)
    (hci : CoreInvar codec st := by core_invar) :
    stepExpected wf codec evt q chk s =
      ExecutionLedger.expected (stepLedger0 wf codec st id evt q chk) s := by
  have hLQ := query_lm_ledger wf pcall0 crypto codec st id evt q h3 h1 hci
  unfold stepExpected stepLedger0
  cases evt with
  | message m sg =>
    unfold ReplicatedLogServiceImplementation.expected
    simp only [↓reduceIte]
    exact hLQ.2.2.2.1 wf _ s
  | interrupt =>
    unfold ReplicatedLogServiceImplementation.expected ExecutionLedger.step
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [mqy_expected, hLQ.2.2.1 s]
    refine (expected_of_cnts _ _ ?_ s).symm
    unfold ExecutionLedger.record; split <;> rfl
  | timeout t =>
    unfold ReplicatedLogServiceImplementation.expected ExecutionLedger.step
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [mqy_expected, hLQ.2.2.1 s]
    refine (expected_of_cnts _ _ ?_ s).symm
    unfold ExecutionLedger.record; split <;> rfl

theorem relabel_not_timeout {NN : Type} (l : EnumeratedNetwork.LocalTransition NN)
    (keep : Prop) (hl : ¬ (match l with | .timeout _ => True | _ => False)) :
    ¬ (match relabel l keep with | .timeout _ => True | _ => False) := by
  cases l with
  | timeout t => exact (hl trivial).elim
  | interrupt => rw [relabel_interrupt]; exact fun h => h
  | message a b m d =>
    unfold relabel
    split_ifs <;> exact fun h => h

theorem child_nextExtra_aux {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : qy.isSome = true) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    st'.extra.first.first =
      AbstractLog.nextExtra (pcall0.first.first (logCodec codec)) crypto
      (logCodec codec) (lSt st) (lTr wf pcall0 cparams crypto codec st tr qy) ∧
    st'.extra.second =
      AbstractEpochs.nextExtra (pcall0.second (epochCodec codec)) crypto
      (epochCodec codec) (eSt st)
        (eTr wf pcall0 cparams crypto codec st tr qy) := by
  obtain ⟨base, abs⟩ := tr
  cases base with
  | global g => exact absurd h1 id
  | local_ dest ctx l =>
  have hloc :
      match (⟨.local_ dest ctx l, abs⟩ : Transition P1 P2 P4 Nonce).base with
      | .local_ _ _ _ => True | .global _ => False := trivial
  obtain ⟨-, -, -, hl, -, he, -⟩ :=
    child_step_frame wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ qy hloc
  have hcl := child_labels_le wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx l, abs⟩ qy hloc h1 h2
  obtain ⟨⟨hlen, hlenE⟩, hsome, -⟩ := nodes_honest_le st
  dsimp only at h1
  cases qy with
  | none => exact absurd h2 (by simp)
  | some q =>
  dsimp only at hcl
  obtain ⟨hltr, hetr⟩ := hcl
  refine ⟨?_, ?_⟩
  · rw [hl]
    rw [AbstractLog.nextBase_old]
    rw [hltr]
    dsimp only
    have hc : dest < (lSt st).nodes.length ∧
        (lSt st).nodes[dest]!.isSome = true := by
      rw [hlen, (hsome dest h1.1).1]; exact h1
    simp only [hc, and_self, not_true_eq_false, ↓reduceIte]
  · rw [he]
    rw [AbstractEpochs.nextBase_old]
    rw [hetr]
    dsimp only
    have hc : dest < (eSt st).nodes.length ∧
        (eSt st).nodes[dest]!.isSome = true := by
      rw [hlenE, (hsome dest h1.1).2]; exact h1
    simp only [hc, and_self, not_true_eq_false, ↓reduceIte]

theorem pure_step_clauses {M P1 P2 P4 Nonce : Type}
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
    (h4 : InvarHelper wf pcall0 codec st) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let lpcall := pcall0.first.first (logCodec codec)
    let epcall := pcall0.second (epochCodec codec)
    let ltr := lTr wf pcall0 cparams crypto codec st tr qy
    (∀ n e k c, (certX lpcall st.extra.first.first.priv n e k c).isSome = true →
      certX lpcall st'.extra.first.first.priv n e k c =
        certX lpcall st.extra.first.first.priv n e k c) ∧
    (∀ cp e pf, epcall.Check st.extra.second.priv cp e pf →
        epcall.Check st'.extra.second.priv cp e pf) ∧
    (∀ e pf, (epcall.records st.extra.second.priv e pf).isSome = true →
      epcall.records st'.extra.second.priv e pf =
        epcall.records st.extra.second.priv e pf) ∧
    (∀ p, p ∈ ReplicatedLogServiceRestriction.pfs st'.extra.first.first →
      p ∈ ReplicatedLogServiceRestriction.pfs st.extra.first.first ∨
      (let r := AbstractLog.unsealCtx lpcall st.extra.first.first.priv ltr
          p.1 p.2.1 p.2.2.1
       r.isSome = true ∧ r.get!.1 = p.2.2.2)) ∧
    (∀ p, p ∈ st'.extra.first.first.props → p ∈ st.extra.first.first.props ∨
      ((match ltr.base with | .local_ _ _ _ => True | .global _ => False) ∧
        AbstractLog.PropAdmitted lpcall st.extra.first.first.priv ltr p)) := by
  intro st' lpcall epcall ltr
  obtain ⟨hl, he⟩ :=
      child_nextExtra_aux wf pcall0 cparams crypto codec st tr qy h1 h2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n e k c hs
    simp only [certX, st', hl, AbstractLog.nextExtra, AbstractLog.nextPriv]
    split
    · rename_i hm; exact hm n e k c hs
    · rfl
  · intro cp e pf hc
    simp only [st', he, AbstractEpochs.nextExtra]
    split
    · rename_i hm; exact hm.1 cp e pf hc
    · exact hc
  · intro e pf hs
    simp only [st', he, AbstractEpochs.nextExtra]
    split
    · rename_i hm; exact hm.2 e pf hs
    · rfl
  · intro p hp
    simp only [ReplicatedLogServiceRestriction.pfs, st', hl,
        AbstractLog.nextExtra, AbstractLog.nextPfs] at hp
    rcases hp with hp | ⟨-, hp⟩
    · left
      split at hp
      · exact hp.1
      · exact hp
    · exact Or.inr hp
  · intro p hp
    simp only [st', hl, AbstractLog.nextExtra, AbstractLog.nextProps] at hp
    rcases hp with hp | ⟨-, hp⟩
    · left
      split at hp
      · exact hp.1
      · exact hp
    · right
      refine ⟨?_, hp⟩
      obtain ⟨base, abs⟩ := tr
      cases base with
      | global g => exact absurd h1 id
      | local_ dest ctx l =>
        cases qy with
        | none => exact absurd h2 (by simp)
        | some q =>
          have hcl := child_labels_le wf pcall0 cparams crypto codec st
            ⟨.local_ dest ctx l, abs⟩ (some q) trivial h1 h2
          dsimp only at hcl
          show match
            (lTr wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
            (some q)).base with | .local_ _ _ _ => True | .global _ => False
          rw [hcl.1]; trivial

theorem countedInvar_local {M P1 P2 P4 Nonce : Type}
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
    (h4 : InvarHelper wf pcall0 codec st) :
    CountedInvar pcall0 codec
        (nextState wf pcall0 cparams crypto codec st tr qy) := by
  have hpure :=
      (pure_step_clauses wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4).1
  have hmcl := mc_local wf pcall0 cparams crypto codec st tr qy h1 h2
  have hix : IXInvar st := h4.2.2.2.2.1
  have hcnt : CountedInvar pcall0 codec st := h4.2.2.2.2.2.2.2.2.2.1
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨id, ctx, l⟩
  · exact h1.elim
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp h2
  have hep := ep_step wf pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩
    (some q) h1 rfl h3
  have hcs :=
      checkSummary_is_state wf pcall0 cparams crypto codec st id _ q h3 h1
  dsimp only at hep hmcl
  obtain ⟨hlen, hsome, hother, -, hcounted, -⟩ := hep
  have hck := hmcl.2.1
  have hmono : ∀ c : Nat × Runtime.Message,
      stateCP (pcall0.first.first (logCodec codec)) st.extra.first.first.priv
        (mpc pcall0 codec)
        st.extra.first.second.first.priv st.extra.first.second.second.params.window c.1 c.2
          () = true →
      stateCP (pcall0.first.first (logCodec codec))
        (nextState wf pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩
            (some q)).extra.first.first.priv
        (mpc pcall0 codec)
        (nextState wf pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩
            (some q)).extra.first.second.first.priv
        (nextState wf pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩
            (some q)).extra.first.second.second.params.window
        c.1 c.2 () = true := by
    intro c hp
    simp only [stateCP, decide_eq_true_eq] at hp ⊢
    obtain ⟨hs, hc, hall⟩ := hp
    have hpar : (nextState wf pcall0 cparams crypto codec st
        ⟨.local_ id ctx l, abs⟩ (some q)).extra.first.second.second.params =
        st.extra.first.second.second.params := hmcl.1
    rw [hpar]
    refine ⟨hs, by rw [hck _ _ hc]; exact hc, fun i hi =>
      ⟨(hall i hi).1, (hall i hi).2.1, ?_⟩⟩
    rw [hpure _ _ _ _ (hall i hi).2.2]
    exact (hall i hi).2.2
  unfold CountedInvar
  dsimp only
  rintro h c ⟨hl, hs, hc⟩
  have hl' : h < st.nodes.length := hlen ▸ hl
  have hs' : st.nodes[h]!.isSome = true := (hsome h hl').symm.trans hs
  apply hmono
  by_cases hid : h = id
  · subst hid
    rcases hcounted c hc with hc | hc
    · exact hcnt h c ⟨hl', hs', hc⟩
    · rw [← hcs]; exact hc
  · rw [hother h ⟨hl', hs', hid⟩] at hc
    exact hcnt h c ⟨hl', hs', hc⟩

theorem ledgerAfter_grows {P2 : Type}
    (mpcall : AbstractLogManager.PrivateCall P2) (mpriv : P2)
    (l : ExecutionLedger.Ledger) (stable : Option
        (SeqNum × Runtime.Message × Runtime.Message)) :
    (LeafStep.ledgerAfter mpcall mpriv l stable).exec ≥ l.exec ∧
    (LeafStep.ledgerAfter mpcall mpriv l stable).low ≥ l.low ∧
    ((LeafStep.ledgerAfter mpcall mpriv l stable).exec ≥
        (LeafStep.ledgerAfter mpcall mpriv l stable).low ∨ l.exec < l.low) ∧
    (∀ m, m ∈ l.log ∧ m ≥ (LeafStep.ledgerAfter mpcall mpriv l stable).low →
      m ∈ (LeafStep.ledgerAfter mpcall mpriv l stable).log ∧
        (LeafStep.ledgerAfter mpcall mpriv l stable).log.get! m = l.log.get! m) ∧
    (∀ m, m ∈ (LeafStep.ledgerAfter mpcall mpriv l stable).log → m ∈ l.log ∧
        (LeafStep.ledgerAfter mpcall mpriv l stable).log.get! m = l.log.get! m) ∧
    (∀ m, HasSlot l m → HasSlot (LeafStep.ledgerAfter mpcall mpriv l stable) m) ∧
    ((LeafStep.ledgerAfter mpcall mpriv l stable).exec = l.exec →
        (LeafStep.ledgerAfter mpcall mpriv l stable).cnts = l.cnts) ∧
    ((∀ m, m ∈ l.log → m ≥ l.low) → ∀ m,
        m ∈ (LeafStep.ledgerAfter mpcall mpriv l stable).log →
        m ≥ (LeafStep.ledgerAfter mpcall mpriv l stable).low) :=
  rls_c_ledgerAfter_grows_aux mpcall mpriv l stable

theorem x_step_exec_grows (wf : Runtime.Message → Bool) (size : Nat)
    (period : SeqNum) (id : NodeID)
    (xn : ExecutionLedger.Ledger) (d : ExecutionLedger.Decision) (run : Bool) :
    (ExecutionLedger.step wf size period xn d run).1.exec ≥ xn.exec :=
  rls_cx_step_exec_grows_aux wf size period id xn d run

theorem log_retired_step {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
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
    (h4 : InvarHelper wf pcall0 codec st) :
    RetiredBelow (nextState wf pcall0 cparams crypto codec st tr qy) := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  have hXC := xc_local (hcore := hcore) wf pcall0 cparams crypto codec st tr qy h1 h2
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h1.elim
  rcases qy with _ | q
  · simp at h2
  simp only at h1 h3 hXC
  have hCS := child_step_frame wf pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ (some q) trivial
  have hCL := child_labels_le wf pcall0 cparams crypto codec st
    ⟨.local_ dest ctx l, abs⟩ (some q) trivial h1 rfl
  have hCC := cCtx_shape wf crypto codec
    (⟨.local_ dest ctx l, abs⟩ : Transition P1 P2 P4 Nonce) q trivial
  obtain ⟨⟨hlenL, _⟩, hsomeN, hgetN⟩ := nodes_honest_le st
  simp only at hCS hCL hCC
  obtain ⟨_, _, _, _, _, _, hlen, hsome, hnode⟩ := hCS
  obtain ⟨hltr, _⟩ := hCL
  obtain ⟨_, _, _, _, _, _, _, _, hlowc⟩ := hCC
  obtain ⟨_, hxc⟩ := hXC
  have hqlow :
      q.first.second.first.low () = st.nodes[dest]!.get!.first.second.first.ledger.low :=
    (query_leaf_parts wf pcall0 crypto codec st dest _ q h3 h1).1.2.1.1
  have hRB : RetiredBelow st := h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1
  have hb := congrArg AbstractNetwork.Transition.base hltr
  simp only at hb
  have hlowup : ∀ i, i < st.nodes.length ∧ st.nodes[i]!.isSome = true →
      st.nodes[i]!.get!.first.second.first.ledger.low ≤
        (nextState wf pcall0 cparams crypto codec st ⟨.local_ dest ctx l, abs⟩
          (some q)).nodes[i]!.get!.first.second.first.ledger.low := by
    intro i hi
    rw [(hxc i hi).2]
    split_ifs with hc
    · obtain ⟨rfl, _⟩ := hc
      have e1 :=
        (rls_c_ledgerAfter_grows_aux (lpc pcall0 codec)
        st.extra.first.second.first.priv
        (stepLedger0 wf codec st i
            (EnumeratedNetwork.transitionEvent crypto (.local_ i ctx l)) q ctx.checkRequest)
        (stepStable codec (EnumeratedNetwork.transitionEvent crypto (.local_ i ctx l))
            q ctx.checkRequest)).2.1
      have e2 : (stepLedger0 wf codec st i
          (EnumeratedNetwork.transitionEvent crypto (.local_ i ctx l)) q ctx.checkRequest).low =
          st.nodes[i]!.get!.first.second.first.ledger.low :=
            LeafStep.step_low _ _ _ _ _ _
      unfold stepLedger
      rw [← e2]; exact e1
    · exact le_refl _
  intro h n ⟨hh, hsh, hn⟩
  rw [hlen] at hh
  have hh0 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true :=
    ⟨hh, by rw [← hsome h hh]; exact hsh⟩
  refine lt_of_lt_of_le ?_ (hlowup h hh0)
  rw [(hnode h hh0).1] at hn
  have hg := (hgetN h hh0).1
  rw [← hg] at hn
  unfold AbstractLog.nextNode at hn
  rw [hb] at hn
  simp only at hn
  by_cases hid : h = dest
  · subst hid
    simp only [↓reduceIte] at hn
    unfold AbstractLog.nextNodeLocal at hn
    simp only at hn
    rw [hb] at hn
    simp only at hn
    rcases hn with hn | ⟨hr, _⟩
    · rw [hg] at hn
      exact hRB h n ⟨hh0.1, hh0.2, hn⟩
    · simp only [AbstractLog.retired, AbstractLog.Retires, Set.mem_ofPred_eq]
          at hr
      rw [hb] at hr
      simp only at hr
      have := hr.1
      rw [hlowc, hqlow] at this
      exact this
  · simp only [hid, ↓reduceIte] at hn
    rw [hg] at hn
    exact hRB h n ⟨hh0.1, hh0.2, hn⟩

theorem castsFold_step {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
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
    (h4 : InvarHelper wf pcall0 codec st) :
    CastsFold wf (nextState wf pcall0 cparams crypto codec st tr qy) := by
  have hCN := checkpoints_next wf pcall0 cparams crypto codec st tr qy h1 h2
    h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1
  have hLL := log_local wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4
  have hDF := decision_facts wf pcall0 cparams crypto codec st tr qy h1 h2 h3 h4
  rcases tr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨id, ctx, l⟩
  · exact h1.elim
  rcases qy with _ | q
  · simp at h2
  simp only at h1 h3 hLL hDF hCN
  obtain ⟨hext, _⟩ := hLL
  obtain ⟨_, _, _, _, d5, _⟩ := hDF
  obtain ⟨_, hcks, _⟩ := hCN
  have hCF : CastsFold wf st := h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  obtain ⟨hex, _⟩ := h4.2.2.2.1 id h1
  have hSO := stepOk wf st.extra.first.first.log
    (nextState wf pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩
        (some q)).extra.first.first.log
    (issuers st) (period st) st.nodes[id]!.get!.first.second.first.ledger
    (decision codec (EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l)) q
      ctx.checkRequest)
    (match EnumeratedNetwork.transitionEvent crypto
        (.local_ id ctx l) with | .message _ _ => true | _ => false)
    hex hext (fun ⟨a, _, c⟩ => by
      obtain ⟨m1, m2⟩ := d5 ⟨a, c⟩
      obtain ⟨m3, m4⟩ := hext _ m1
      exact ⟨m3, by rw [m4, ← m2]⟩)
  have hlen :
      (nextState wf pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩
      (some q)).nodes.length = st.nodes.length :=
    (child_step_frame wf pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩
        (some q) trivial).2.2.2.2.2.2.1
  intro x hx
  unfold CastsFold at *
  rw [issuers_next wf pcall0 cparams crypto codec st id ctx l abs q h1]
  rw [hcks] at hx
  rcases hx with hx | hx
  · exact castFold_extend _ _ _ _ _ (hCF x hx) hext
  · split_ifs at hx with hc
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      revert hc
      simp only [stepCast]
      split_ifs
      · intro _
        simp only [Option.get!_some]
        obtain ⟨_, _, _, _, _, e6, e7⟩ := hSO.1
        refine ⟨by simp [ExecutionLedger.counters], e6, fun src hs => ?_⟩
        refine Eq.trans ?_ (e7 src hs)
        show (ExecutionLedger.counters _ (issuers st))[src]! = _
        simp only [ExecutionLedger.counters]
        rw [getElem!_pos _ src (by simpa using hs), Dafny.Seq.getElem_gen]
        rfl
      · intro hc; simp at hc
    · exact absurd hx (Set.notMem_empty _)

theorem rls_c_higherStable_ge (a b : Option
        (SeqNum × Runtime.Message × Runtime.Message)) (hb : b.isSome = true) :
    (ReplicatedLogServiceImplementation.higherStable a b).isSome = true ∧
      (ReplicatedLogServiceImplementation.higherStable a b).get!.1 ≥
        b.get!.1 := by
  unfold ReplicatedLogServiceImplementation.higherStable
  split_ifs with h
  · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨ha, hn | hge⟩
    · simp [Option.isNone_iff_eq_none.mp hn] at hb
    · exact ⟨ha, hge⟩
  · exact ⟨hb, le_refl _⟩

theorem ent_packed {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event) (qy : Query)
    (chk : ReplicatedLogServiceAPI.CheckQ)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h4 : (stepEnt qy chk).isSome = true)
    (hci : CoreInvar codec st := by core_invar) :
    ∃ k : SeqNum × Runtime.Message,
      ReplicatedLogServiceImplementation.packedCK (stepEnt qy chk).get!.2.2 = some k ∧
      (stepEnt qy chk).get!.1 < k.1 + st.extra.first.second.second.params.window ∧
      ((mpc pcall0 codec).ckcheck st.extra.first.second.first.priv k.1 k.2).isSome =
        true := by
  obtain ⟨⟨_, _, _, _, pc5, pc6, _⟩, -⟩ :=
    query_parts_log wf pcall0 crypto codec st id evt qy h1 h2
  have hpin :=
      log_unsealPinned wf pcall0 cparams crypto codec st id evt qy h1 h2
  have hCQ := (query_leaf_parts wf pcall0 crypto codec st id evt qy h1 h2).1.2.1
  have hwin : qy.first.second.first.window () = st.extra.first.second.second.params.window := by
    rw [hCQ.2.2.2.2.1]; exact congrArg (·.window) (core_params_agree codec st id h2 hci)
  have hqck := (query_ck_wm wf pcall0 cparams crypto codec st id evt qy h1 h2 hci).1
  obtain ⟨ent, hent⟩ := Option.isSome_iff_exists.mp h4
  have hne := pc5 (edgeUnseal chk) (edgeCheckW qy) (edgeMergeW qy)
  rcases evt with _ | _ | ⟨msg, sigs⟩
  · simp [stepEnt, hne] at h4
  · simp [stepEnt, hne] at h4
  have hE : (pcall0.first.first (logCodec codec)).entered (edgeUnseal chk)
      (edgeCheckW qy) (edgeMergeW qy)
      (lSt st).extra.priv id msg sigs = some ent := by
    rw [← hent]; exact hne.symm
  have hU := pc6 (edgeUnseal chk) (edgeCheckW qy) (edgeMergeW qy) msg sigs
      (by rw [hE]; rfl)
  simp only [hE, Option.get!_some] at hU
  rw [hpin] at hU
  have hW :=
    within_unseal qy.first.first.checkCert (edgeUnseal chk) (edgeCheckEpoch qy)
    qy.first.second.first.checkCheckpoint
    (edgeMerge qy) (qy.first.second.first.window ()) ent.1 ent.2.1 ent.2.2 hU
  obtain ⟨⟨hdec, _⟩, hp, _, hck, _, _, _, hlt, _⟩ := hW
  obtain ⟨op, hop⟩ := Option.isSome_iff_exists.mp hdec
  simp only [hop, Option.get!_some] at hp hck hlt
  obtain ⟨pv, hpv⟩ := Option.isSome_iff_exists.mp hp
  simp only [hpv, Option.get!_some] at hck hlt
  generalize hk :
      ReplicatedLogServiceImplementation.unpackCK pv.2 = k at hck hlt
  have hpk : ReplicatedLogServiceImplementation.packedCK ent.2.2 = some k := by
    simp only [ReplicatedLogServiceImplementation.packedCK, hop]
    rw [hpv]
    simp only [hk]
  rw [hwin] at hlt
  rw [hqck] at hck
  refine ⟨k, ?_, ?_, hck⟩
  · rw [hent]; exact hpk
  · rw [hent]; exact hlt

theorem ent_within {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event) (qy : Query)
    (chk : ReplicatedLogServiceAPI.CheckQ)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h4 : (stepEnt qy chk).isSome = true)
    (hci : CoreInvar codec st := by core_invar) :
    (stepEnt qy chk).get!.1 <
      (AbstractCore.raise (CoreView.mergeNode st.nodes[id]!.get!.first.second)
        (stepCertified codec evt qy chk)).wm +
        st.extra.first.second.second.params.window := by
  obtain ⟨k, hpk, hlt, -⟩ :=
    ent_packed wf pcall0 cparams crypto codec st id evt qy chk h1 h2 h4 hci
  have hwm := (query_ck_wm wf pcall0 cparams crypto codec st id evt qy h1 h2 hci).2.1
  have hge := AbstractCore.raise_wm_ge (CoreView.mergeNode st.nodes[id]!.get!.first.second)
    (stepCertified codec evt qy chk)
  simp only [CoreView.mergeNode_wm] at hge
  by_cases hkw : k.1 > st.nodes[id]!.get!.first.second.second.wm
  ·
    obtain ⟨hs, hsge⟩ := (certifiedOf_ge (mqy qy) (stepOm codec evt qy)
      (stepEnt qy chk)
      (stepStable codec evt qy chk)).2.2 k h4 hpk (by simp only [mqy_wm]; rw [hwm]; exact hkw)
    obtain ⟨⟨c1, c2⟩, hc⟩ := Option.isSome_iff_exists.mp hs
    have hcs : stepCertified codec evt qy chk = some (c1, c2) := hc
    rw [hc, Option.get!_some] at hsge
    rw [hcs]
    have := AbstractCore.raise_wm_some_ge (CoreView.mergeNode st.nodes[id]!.get!.first.second)
      c1 c2
    unfold SeqNum at *
    omega
  · unfold SeqNum at *
    omega

theorem stepOm_checks {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event) (qy : Query)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h3 : InvarHelper wf pcall0 codec st)
    (ho : (stepOm codec evt qy).isSome = true) :
    edgeCheckEpoch qy (stepEpoch codec evt qy) (stepEcert codec evt qy) () = true ∧
    stepOm codec evt qy =
      edgeMerge qy (stepEpoch codec evt qy) (stepEcert codec evt qy) := by
  have hom : stepOm codec evt qy =
      edgeMerge qy (stepEpoch codec evt qy) (stepEcert codec evt qy) := by
    unfold stepOm at ho ⊢
    split at ho
    · next h => rw [if_pos h]; rfl
    · simp at ho
  refine ⟨?_, hom⟩
  cases ha : stepAdopting codec evt qy with
  | some a =>
    have he : stepEpoch codec evt qy = a.1 := by simp [stepEpoch, ha]
    have hc : stepEcert codec evt qy = a.2 := by simp [stepEcert, ha]
    rw [he, hc]
    have hac :=
      adopting_checks wf pcall0 cparams crypto codec st id evt qy h1 h2
      h3.2.2.2.2.2.2.2.2.2.1
    simp only [ha, Option.isSome_some, Option.get!_some, forall_const] at hac
    exact hac.1
  | none =>
    have he : stepEpoch codec evt qy = qy.first.second.second.epoch () := by
      simp [stepEpoch, ha]
    have hc : stepEcert codec evt qy = qy.first.second.second.ecert () := by
      simp [stepEcert, ha]
    rw [he, hc]
    exact (ecert_checks wf pcall0 cparams crypto codec st id evt qy h1 h2 h3).1

theorem stepCertified_checks {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event) (qy : Query)
    (chk : ReplicatedLogServiceAPI.CheckQ)
    (h1 :
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st id evt qy)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h3 : InvarHelper wf pcall0 codec st) :
    ∀ c, stepCertified codec evt qy chk = some c →
      ((mpc pcall0 codec).ckcheck st.extra.first.second.first.priv c.1 c.2).isSome =
        true := by
  intro c hc
  have hci : CoreInvar codec st := by core_invar
  have hqck := (query_ck_wm wf pcall0 cparams crypto codec st id evt qy h1 h2 hci).1
  rcases certifiedOf_cases _ _ _ _ c hc with ⟨hs, rfl⟩ | ⟨ho, hlw, rfl⟩ |
      ⟨he, hpk, -⟩
  ·
    have hst :=
        (stepStable_from wf pcall0 cparams crypto codec st id evt qy chk h1 h2 hci).1 hs
    exact Option.isSome_iff_exists.mpr ⟨_, hst.2.2⟩
  ·
    obtain ⟨hce, hom⟩ := stepOm_checks wf pcall0 cparams crypto codec st id evt qy
      h1 h2 h3 ho
    have hml := merged_low_checks wf pcall0 cparams crypto codec st id evt qy
      (stepEpoch codec evt qy) (stepEcert codec evt qy) h1 h2
      ⟨hce, by rw [← hom]; exact ho⟩
    dsimp only at hml
    rw [← hom] at hml
    have hpos : (stepOm codec evt qy).get!.low > 0 := by
      unfold SeqNum at *; omega
    have := hml hpos
    rw [hqck] at this
    exact this
  ·
    obtain ⟨k, hpk', -, hck⟩ :=
      ent_packed wf pcall0 cparams crypto codec st id evt qy chk h1 h2 he hci
    rw [hpk] at hpk'
    cases hpk'
    exact hck

theorem stepLedger_low_cases {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (evt : Event) (qy : Query)
    (chk : ReplicatedLogServiceAPI.CheckQ) :
    (stepLedger wf pcall0 codec st id evt qy chk).low =
        st.nodes[id]!.get!.first.second.first.ledger.low ∨
      ((stepStable codec evt qy chk).isSome = true ∧
        (stepLedger wf pcall0 codec st id evt qy chk).low =
          (stepStable codec evt qy chk).get!.1) := by
  have hl0 : (stepLedger0 wf codec st id evt qy chk).low =
      st.nodes[id]!.get!.first.second.first.ledger.low :=
    LeafStep.step_low _ _ _ _ _ _
  unfold stepLedger LeafStep.ledgerAfter
  by_cases hc : LeafStep.Stabilizes (lpc pcall0 codec) st.extra.first.second.first.priv
      (stepLedger0 wf codec st id evt qy chk).low (stepStable codec evt qy chk)
  · rw [LeafStep.ite_true_c hc]
    exact Or.inr ⟨hc.1, (rls_c_install_shape _ _ _ hc.2.1).2.1⟩
  · rw [LeafStep.ite_false_c hc]
    exact Or.inl hl0

private theorem proposals_below_limit_parts_aux {M : Type}
    (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (Message M)) (evt : Event) (q : Query)
    (ctx : ReplicatedLogServiceAPI.Context) :
    (∀ i : Nat, i < (stepRepro codec evt q).length →
      ((stepRepro codec evt q)[i]!).1 < stepLimit codec evt q) ∧
    (∀ i : Nat, i < (stepFresh wf codec evt q ctx).length →
      ((stepFresh wf codec evt q ctx)[i]!).1 < stepLimit codec evt q) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · unfold stepRepro at hi ⊢
    dsimp only at hi ⊢
    split at hi
    next hc =>
      simp only [hc, ↓reduceIte]
      exact (reproposals_shape _ _ _ _ _ _ _ i hi).2.2.2.2.2
    · simp at hi
  · unfold stepFresh at hi ⊢
    dsimp only at hi ⊢
    split at hi
    next hc =>
      simp only [hc, ↓reduceIte]
      have hlt : stepFslot codec evt q < stepLimit codec evt q := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2.1
      unfold ReplicatedLogServiceImplementation.freshProposal at hi ⊢
      split at hi
      · simp only [List.length_singleton, Nat.lt_one_iff] at hi
        subst hi; simpa using hlt
      · split at hi
        · simp only [List.length_singleton, Nat.lt_one_iff] at hi
          subst hi; simp only [↓reduceIte, *]; simpa using hlt
        · simp at hi
    · simp at hi

theorem proposals_below_limit {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (tr : Transition P1 P2 P4 Nonce)
    (q : Query)
    (h1 : match tr.base with | .local_ _ _ _ => True | .global _ => False) :
    let props := (cCtx wf crypto codec tr q).first.first.proposals ()
    ∀ i : Nat, i < props.length → (props[i]!).1 < stepLimit codec (EnumeratedNetwork.transitionEvent crypto tr.base) q := by
  intro props i hi
  have hp :
      props = stepRepro codec (EnumeratedNetwork.transitionEvent crypto tr.base) q ++
      stepFresh wf codec (EnumeratedNetwork.transitionEvent crypto tr.base) q
        (stepCtx (M := M) tr) :=
    (proposals_shape wf crypto codec tr q h1).2
  obtain ⟨hr, hf⟩ := proposals_below_limit_parts_aux wf codec
      (EnumeratedNetwork.transitionEvent crypto tr.base) q (stepCtx (M := M) tr)
  rw [hp] at hi ⊢
  rw [getElem!_pos _ i hi, List.getElem_append]
  split
  next h =>
    have := hr i h; rwa [getElem!_pos _ i h] at this
  next h =>
    rw [List.length_append] at hi
    have := hf
      (i - (stepRepro codec (EnumeratedNetwork.transitionEvent crypto tr.base) q).length)
      (by omega)
    rwa [getElem!_pos _ _ (by omega)] at this

theorem proposals_leads {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (tr : Transition P1 P2 P4 Nonce)
    (q : Query)
    (h1 : match tr.base with | .local_ _ _ _ => True | .global _ => False)
    (h2 : ((cCtx wf crypto codec tr q).first.first.proposals ()).length > 0) :
    stepLeads codec (EnumeratedNetwork.transitionEvent crypto tr.base) q = true := by
  have hp := (proposals_shape wf crypto codec tr q h1).2
  rw [hp, List.length_append] at h2
  by_contra hl
  have hr : stepRepro codec (EnumeratedNetwork.transitionEvent crypto tr.base) q = [] := by
    unfold stepRepro; simp [hl]
  have hf : stepFresh wf codec (EnumeratedNetwork.transitionEvent crypto tr.base) q
      (stepCtx (M := M) tr) = [] := by
    unfold stepFresh; simp [hl]
  rw [hr, hf] at h2
  simp at h2

theorem klead_le_raise {M : Type} (codec : Codec.Bytes (Message M))
    (evt : Event) (q : Query) (chk : ReplicatedLogServiceAPI.CheckQ)
    (node : AbstractCore.Node)
    (hlow : q.first.second.first.low () ≤ node.wm)
    (hwm : q.first.second.second.wm () = node.wm) :
    stepKlead codec evt q ≤ (AbstractCore.raise node (stepCertified codec evt q chk)).wm := by
  have hge := AbstractCore.raise_wm_ge node (stepCertified codec evt q chk)
  unfold stepKlead
  by_cases hk : stepKraise codec evt q = true
  · simp only [hk, ↓reduceIte]
    unfold stepKraise at hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    by_cases hw : (stepOm codec evt q).get!.low > node.wm
    · obtain ⟨hs, hsge⟩ := (certifiedOf_ge (mqy q) (stepOm codec evt q)
        (stepEnt q chk) (stepStable codec evt q chk)).2.1
        ⟨hk.1, by simp only [mqy_wm]; rw [hwm]; exact hw⟩
      obtain ⟨⟨c1, c2⟩, hc⟩ := Option.isSome_iff_exists.mp hs
      have hcs : stepCertified codec evt q chk = some (c1, c2) := hc
      rw [hc, Option.get!_some] at hsge
      rw [hcs]
      have := AbstractCore.raise_wm_some_ge node c1 c2
      unfold SeqNum at *; omega
    · unfold SeqNum at *; omega
  · simp only [hk, Bool.false_eq_true, ↓reduceIte]
    unfold SeqNum at *; omega

theorem stepKraise_false_of_low {M : Type} (codec : Codec.Bytes (Message M))
    (evt : Event) (q : Query)
    (h : (stepOm codec evt q).isSome = true →
      (stepOm codec evt q).get!.low ≤ q.first.second.first.low ()) :
    stepKraise codec evt q = false := by
  unfold stepKraise
  by_cases ho : (stepOm codec evt q).isSome = true
  · have := h ho
    simp only [ho, Bool.true_and, decide_eq_false_iff_not, not_lt]
    exact this
  · simp [ho]

theorem stepFresh_kraise {M : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (Message M)) (evt : Event) (q : Query)
    (ctx : ReplicatedLogServiceAPI.Context)
    (h : stepKraise codec evt q = true) :
    stepFresh wf codec evt q ctx = [] := by
  unfold stepFresh
  simp [h]

theorem stepKlead_of_low {M : Type} (codec : Codec.Bytes (Message M))
    (evt : Event) (q : Query)
    (h : (stepOm codec evt q).isSome = true →
      (stepOm codec evt q).get!.low ≤ q.first.second.first.low ()) :
    stepKlead codec evt q = q.first.second.first.low () ∧
    stepKcert codec evt q = q.first.second.first.stableCert () ∧
    stepLimit codec evt q = q.first.second.first.low () + q.first.second.first.window () ∧
    stepPayCert codec evt q = ReplicatedLogServiceImplementation.payCert
      (stepEcert codec evt q) (q.first.second.first.low ())
      (q.first.second.first.stableCert ()) := by
  have hk : stepKraise codec evt q = false := stepKraise_false_of_low codec evt q h
  have h1 : stepKlead codec evt q = q.first.second.first.low () := by
    simp [stepKlead, hk]
  have h2 : stepKcert codec evt q = q.first.second.first.stableCert () := by
    simp [stepKcert, hk]
  refine ⟨h1, h2, ?_, ?_⟩
  · unfold stepLimit; rw [h1]
  · unfold stepPayCert; rw [h1, h2]

theorem a_nodes {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4) :
    let ast := aState wf codec st
    ast.nodes.length = st.nodes.length ∧
    (∀ i : Nat, i < st.nodes.length → ast.nodes[i]!.isSome =
        st.nodes[i]!.isSome) ∧
    (∀ i : Nat, i < st.nodes.length ∧ st.nodes[i]!.isSome = true →
      ast.nodes[i]!.get! =
        ({ ledger := st.nodes[i]!.get!.first.second.first.ledger,
           held := st.nodes[i]!.get!.first.second.second.held.keys } :
          LedgerLogService.Node)) := by
  have hn : ∀ i : Nat, i < st.nodes.length → (aState wf codec st).nodes[i]! =
      (st.nodes[i]!).map (fun n =>
        ({ ledger := n.first.second.first.ledger,
           held := n.first.second.second.held.keys } :
          LedgerLogService.Node)) := by
    intro i hi
    simp only [aState, ProofBuilder.semiInterpretStateExtra]
    rw [getElem!_pos _ i (by simp [ProofBuilder.semiInterpretNodes]; exact hi),
      getElem!_pos _ i hi]
    simp only [ProofBuilder.semiInterpretNodes, Dafny.Seq.getElem_gen]
    split <;> simp_all [interpretNode, interpretNodeAt]
  refine ⟨by simp [aState, ProofBuilder.semiInterpretStateExtra,
    ProofBuilder.semiInterpretNodes], fun i hi => by rw [hn i hi,
                                                      Option.isSome_map],
    fun i hi => ?_⟩
  rw [hn i hi.1]
  obtain ⟨n, hsn⟩ : ∃ n, st.nodes[i]! = some n :=
      Option.isSome_iff_exists.mp hi.2
  simp [hsn]

theorem execute_shape (wf : Runtime.Message → Bool) (size : Nat)
    (id : NodeID) (xn : ExecutionLedger.Ledger) (budget : Nat) (stop : SeqNum) :
    let xn' := (ExecutionLedger.execute wf size xn budget stop).1
    xn'.log = xn.log ∧ xn'.hi = xn.hi ∧ xn'.low = xn.low := by
  have _ := id
  exact LeafStep.execute_shape wf size xn budget stop

theorem step_counts (wf : Runtime.Message → Bool) (size : Nat)
    (period : SeqNum) (xn : ExecutionLedger.Ledger)
    (d : ExecutionLedger.Decision) (run : Bool) :
    (ExecutionLedger.step wf size period xn d run).1.cnts =
      (if run then (runOf wf size period xn d).1 else xn).cnts ∧
    (ExecutionLedger.step wf size period xn d run).1.exec =
      (if run then (runOf wf size period xn d).1 else xn).exec := by
  have hR : ∀ l : ExecutionLedger.Ledger, (ExecutionLedger.record l d).cnts =
      l.cnts ∧ (ExecutionLedger.record l d).exec = l.exec := by
    intro l; unfold ExecutionLedger.record; split <;> exact ⟨rfl, rfl⟩
  unfold ExecutionLedger.step
  cases run
  · exact hR xn
  · simp only [↓reduceIte, runOf]
    exact ⟨trivial, trivial⟩

end ReplicatedLogServiceRestriction
