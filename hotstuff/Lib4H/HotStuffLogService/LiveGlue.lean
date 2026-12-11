import Lib4H.HotStuffLogService.LiveRef
import Lib4H.HotStuffLogService.PhaseRunsFetch2
import Lib4H.HotStuffLogService.ViewsResidue

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (View ViewValue ViewProof ValueCertificate SeqNum)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace HotStuffLogServiceRestriction

namespace LiveGlue

open LiveRef

variable {M CS P1 P2 Nonce O : Type}

def ChildFair (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (t : ProofBuilder.AbstractTask Task) : Prop :=
  ProofBuilder.Fair (childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)).Tickp
    ((childSpec (M := M) (CS := CS) (P1 := P1) (P2 := P2)
      (Nonce := Nonce)).Fair crypto codec pcall0) t st
    (rTr wf crypto codec tr qy)

def AbsFair (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M CS CL P1 P2)
    (params : List (Option ImplParameters)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M CS CL))
    (atask : AbstractReplicatedLogService.Task) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) : Prop :=
  (aVxP (M := M) (CS := CS) (P1 := P1) (P2 := P2) (Nonce := Nonce) wf).Fair
    crypto codec (interpretPrivateCallP wf pcall0) atask
    (ProofBuilder.semiInterpretStateExtra codec (interpretExtra pcall0 params)
      interpretNodeP st)
    { base := tr.base,
      abs := interpretTransition wf pcall0 crypto codec st tr qy }

abbrev mk8 (a p c1 c2 c3 c4 c5 c6 : Nat) : LsPrefix := (a, p, c1, c2, c3, c4, c5, c6)

abbrev pA (x : LsPrefix) : Nat := x.1
abbrev pPhase (x : LsPrefix) : Nat := x.2.1
abbrev pC1 (x : LsPrefix) : Nat := x.2.2.1
abbrev pC2 (x : LsPrefix) : Nat := x.2.2.2.1
abbrev pC3 (x : LsPrefix) : Nat := x.2.2.2.2.1
abbrev pC4 (x : LsPrefix) : Nat := x.2.2.2.2.2.1
abbrev pC5 (x : LsPrefix) : Nat := x.2.2.2.2.2.2.1
abbrev pC6 (x : LsPrefix) : Nat := x.2.2.2.2.2.2.2

@[simp] theorem lsLess_mk8 (a p c1 c2 c3 c4 c5 c6 a' p' d1 d2 d3 d4 d5 d6 : Nat) :
    lsLess (mk8 a p c1 c2 c3 c4 c5 c6) (mk8 a' p' d1 d2 d3 d4 d5 d6) ↔
      a < a' ∨ (a = a' ∧ (p < p' ∨ (p = p' ∧ (c1 < d1 ∨ (c1 = d1 ∧ (c2 < d2 ∨
        (c2 = d2 ∧ (c3 < d3 ∨ (c3 = d3 ∧ (c4 < d4 ∨ (c4 = d4 ∧ (c5 < d5 ∨
        (c5 = d5 ∧ c6 < d6))))))))))))) := Iff.rfl

theorem lex_lt_at0 {x y : LsPrefix} (h : pA x < pA y) : lsLess x y := Or.inl h

theorem lex_lt_at1 {x y : LsPrefix} (e0 : pA x = pA y) (h : pPhase x < pPhase y) :
    lsLess x y := Or.inr ⟨e0, Or.inl h⟩

theorem lex_lt_at2 {x y : LsPrefix} (e0 : pA x = pA y) (e1 : pPhase x = pPhase y)
    (h : pC1 x < pC1 y) : lsLess x y := Or.inr ⟨e0, Or.inr ⟨e1, Or.inl h⟩⟩

theorem lex_lt_at3 {x y : LsPrefix} (e0 : pA x = pA y) (e1 : pPhase x = pPhase y)
    (e2 : pC1 x = pC1 y) (h : pC2 x < pC2 y) : lsLess x y :=
  Or.inr ⟨e0, Or.inr ⟨e1, Or.inr ⟨e2, Or.inl h⟩⟩⟩

theorem lex_lt_at4 {x y : LsPrefix} (e0 : pA x = pA y) (e1 : pPhase x = pPhase y)
    (e2 : pC1 x = pC1 y) (e3 : pC2 x = pC2 y) (h : pC3 x < pC3 y) : lsLess x y :=
  Or.inr ⟨e0, Or.inr ⟨e1, Or.inr ⟨e2, Or.inr ⟨e3, Or.inl h⟩⟩⟩⟩

theorem lex_lt_at5 {x y : LsPrefix} (e0 : pA x = pA y) (e1 : pPhase x = pPhase y)
    (e2 : pC1 x = pC1 y) (e3 : pC2 x = pC2 y) (e4 : pC3 x = pC3 y)
    (h : pC4 x < pC4 y) : lsLess x y :=
  Or.inr ⟨e0, Or.inr ⟨e1, Or.inr ⟨e2, Or.inr ⟨e3, Or.inr ⟨e4, Or.inl h⟩⟩⟩⟩⟩

theorem lex_lt_at6 {x y : LsPrefix} (e0 : pA x = pA y) (e1 : pPhase x = pPhase y)
    (e2 : pC1 x = pC1 y) (e3 : pC2 x = pC2 y) (e4 : pC3 x = pC3 y)
    (e5 : pC4 x = pC4 y) (h : pC5 x < pC5 y) : lsLess x y :=
  Or.inr ⟨e0, Or.inr ⟨e1, Or.inr ⟨e2, Or.inr ⟨e3, Or.inr ⟨e4, Or.inr ⟨e5, Or.inl h⟩⟩⟩⟩⟩⟩

theorem lex_lt_at7 {x y : LsPrefix} (e0 : pA x = pA y) (e1 : pPhase x = pPhase y)
    (e2 : pC1 x = pC1 y) (e3 : pC2 x = pC2 y) (e4 : pC3 x = pC3 y)
    (e5 : pC4 x = pC4 y) (e6 : pC5 x = pC5 y) (h : pC6 x < pC6 y) : lsLess x y :=
  Or.inr ⟨e0, Or.inr ⟨e1, Or.inr ⟨e2, Or.inr ⟨e3, Or.inr ⟨e4, Or.inr ⟨e5,
    Or.inr ⟨e6, h⟩⟩⟩⟩⟩⟩⟩

section Exits

variable (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
  (params : List (Option ImplParameters)) (crypto : Cryptosystem Nonce)
  (codec : Codec.Bytes (Message M CS CL))

theorem absFair_of_not_stable (atask : AbstractReplicatedLogService.Task)
    (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query) (hs : st.stable = false) :
    AbsFair wf pcall0 params crypto codec atask st tr qy :=
  Task.fair_of_not_stable wf _ crypto _ _ atask (by
    simpa [ProofBuilder.semiInterpretStateExtra] using hs)

theorem absFair_of_dishonest (h src : NodeID) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hd : ∀ n, ¬ HonestNode st.nodes h n) :
    AbsFair wf pcall0 params crypto codec (.advanceF h src) st tr qy := by
  intro node hnode
  obtain ⟨n, hn, -⟩ := honest_semiInterpret hnode
  exact absurd hn (hd n)

theorem absFair_of_aComp_zero (h src : NodeID)
    (cnt : ProtocolDefinitions.Counter) (st : State P1 P2)
    (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
      (ExtraTransition P1 P2)) (qy : Option Query)
    (hcnt : Task.frontierOf st h src ≤ cnt) (ha : Task.aComp st h src cnt = 0) :
    AbsFair wf pcall0 params crypto codec (.advanceF h src) st tr qy := by
  apply absFair_of_dishonest
  intro n hn
  have hn' : st.nodes[h]? = some (some n) := hn
  have ha2 : cnt + 1 - ExecutionLedger.expected n.second.ledger src = 0 := by
    simpa only [Task.aComp, hn'] using ha
  have hc2 : ExecutionLedger.expected n.second.ledger src ≤ cnt := by
    simpa only [Task.frontierOf, hn'] using hcnt
  exact absurd ((Nat.sub_eq_zero_iff_le.mp ha2).trans hc2)
    (Nat.not_succ_le_self cnt)

end Exits

section Child

variable (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
  (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
  (st : State P1 P2)
  (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
    (ExtraTransition P1 P2))
  (qy : Option Query)

theorem childFair_chain (t : AbstractChain.Task) :
    ChildFair wf pcall0 crypto codec st tr qy (.extraF (.first (.first t))) ↔
      AbstractChain.Fair (chainPC pcall0 codec) crypto t (chainSt st)
        (JoinStep.chainTr wf crypto codec st tr qy) := Iff.rfl

theorem childFair_cs (t : AbstractChainState.Task) :
    ChildFair wf pcall0 crypto codec st tr qy (.extraF (.first (.second t))) ↔
      AbstractChainState.Fair (csPC pcall0 codec) crypto t (csSt st)
        (JoinStep.csTr wf crypto codec st tr qy) := Iff.rfl

end Child

section Key

theorem expected_record (l : ExecutionLedger.Ledger) (d : _) (s : NodeID) :
    ExecutionLedger.expected (ExecutionLedger.record l d) s =
      ExecutionLedger.expected l s := by
  unfold ExecutionLedger.record; split <;> rfl

theorem expected_executeOne (wf : Runtime.Message → Bool) (size s : NodeID)
    (l : ExecutionLedger.Ledger) :
    ExecutionLedger.expected l s ≤
      ExecutionLedger.expected (ExecutionLedger.executeOne wf size l).1 s := by
  unfold ExecutionLedger.executeOne
  dsimp only
  split
  · exact Nat.le_refl _
  · refine Nat.le_trans (Nat.le_of_eq ?_)
      (ExecutionLedger.executeBatch_expected_mono wf size s _ _)
    simp only [ExecutionLedger.expected]

theorem expected_execute (wf : Runtime.Message → Bool) (size s : NodeID) :
    ∀ (budget : Nat) (l : ExecutionLedger.Ledger) (stop : SeqNum),
      ExecutionLedger.expected l s ≤
        ExecutionLedger.expected
          (ExecutionLedger.execute wf size l budget stop).1 s := by
  intro budget
  induction budget with
  | zero => intro l stop; rw [ExecutionLedger.execute]; simp
  | succ b ih =>
    intro l stop
    rw [ExecutionLedger.execute]
    split
    · exact Nat.le_refl _
    · have h1 := expected_executeOne wf size s l
      generalize ExecutionLedger.executeOne wf size l = r at h1 ⊢
      obtain ⟨l1, cs, ks⟩ := r
      dsimp only at h1 ⊢
      have h2 := ih l1 stop
      rw [Nat.add_sub_cancel]
      generalize ExecutionLedger.execute wf size l1 b stop = r2 at h2 ⊢
      obtain ⟨l2, cs', ks'⟩ := r2
      exact Nat.le_trans h1 h2

theorem expected_step (wf : Runtime.Message → Bool) (size : NodeID)
    (period : SeqNum) (l : ExecutionLedger.Ledger) (d : _) (run : Bool)
    (s : NodeID) :
    ExecutionLedger.expected l s ≤
      ExecutionLedger.expected (ExecutionLedger.step wf size period l d run).1
        s := by
  unfold ExecutionLedger.step
  cases run
  · exact Nat.le_of_eq (expected_record l d s).symm
  · rw [← expected_record l d s]
    exact expected_execute wf size s _ _ _

theorem expected_clients_next (pcall : AbstractRClients.PrivateCall)
    (crypto : Cryptosystem Nonce) (S : AbstractRClients.State)
    (T : AbstractRClients.Transition Nonce) (id : NodeID)
    (n : AbstractRClients.Node) (s : NodeID) :
    ExecutionLedger.expected n.ledger s ≤
      ExecutionLedger.expected
        (AbstractRClients.nextNode pcall crypto S T id n).ledger s := by
  unfold AbstractRClients.nextNode
  split
  · next dest c l hb =>
    split
    · cases l with
      | timeout t =>
        unfold AbstractRClients.nextNodeLocal
        rw [hb]
      | interrupt =>
        rw [NodeStep.rc_ledger pcall crypto S T n hb (fun t h => by cases h)]
        exact expected_step _ _ _ _ _ _ s
      | message _ _ _ _ =>
        rw [NodeStep.rc_ledger pcall crypto S T n hb (fun t h => by cases h)]
        exact expected_step _ _ _ _ _ _ s
    · exact Nat.le_refl _
  · exact Nat.le_refl _

theorem expectedAt_honest {st : State P1 P2} {h : NodeID} {n : Node}
    (hn : HonestNode st.nodes h n) (src : NodeID) :
    Measure.expectedAt st h src =
      ExecutionLedger.expected n.second.ledger src := by
  have e : st.nodes[h]? = some (some n) := hn
  simp [Measure.expectedAt, Measure.nodeAt, e]

theorem expectedAt_dishonest {st : State P1 P2} {h : NodeID}
    (hd : ∀ n, ¬ HonestNode st.nodes h n) (src : NodeID) :
    Measure.expectedAt st h src = 0 := by
  cases hx : st.nodes[h]? with
  | none => simp [Measure.expectedAt, Measure.nodeAt, hx]
  | some o =>
    cases o with
    | none => simp [Measure.expectedAt, Measure.nodeAt, hx]
    | some n => exact absurd hx (hd n)

theorem aComp_honest {st : State P1 P2} {h : NodeID} {n : Node}
    (hn : HonestNode st.nodes h n) (src : NodeID)
    (cnt : ProtocolDefinitions.Counter) :
    Task.aComp st h src cnt = cnt + 1 - Measure.expectedAt st h src := by
  have e : st.nodes[h]? = some (some n) := hn
  rw [expectedAt_honest hn]
  simp [Task.aComp, e]

theorem honest_of_aComp_pos {st : State P1 P2} {h src : NodeID}
    {cnt : ProtocolDefinitions.Counter} (hp : 0 < Task.aComp st h src cnt) :
    ∃ n, HonestNode st.nodes h n := by
  cases hx : st.nodes[h]? with
  | none => simp [Task.aComp, hx] at hp
  | some o =>
    cases o with
    | none => simp [Task.aComp, hx] at hp
    | some n => exact ⟨n, hx⟩

variable (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M CS CL P1 P2)
  (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M CS CL))
  (st : State P1 P2)
  (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
    (ExtraTransition P1 P2))
  (qy : Option Query)

theorem expectedAt_mono (h src : NodeID) :
    Measure.expectedAt st h src ≤
      Measure.expectedAt (nextState wf pcall0 crypto codec st tr qy) h src := by
  by_cases hh : ∃ n, HonestNode st.nodes h n
  · obtain ⟨n, hn⟩ := hh
    obtain ⟨n', hn'⟩ := PhaseViews.honest_fwd wf pcall0 crypto codec st tr qy hn
    rw [expectedAt_honest hn, expectedAt_honest hn',
      JoinFacts.ledger_join wf pcall0 crypto codec st tr qy hn hn']
    exact expected_clients_next _ _ _ _ _ _ _
  · rw [expectedAt_dishonest (fun n hn => hh ⟨n, hn⟩)]
    exact Nat.zero_le _

theorem nextKey_change' {st st' : State P1 P2} {h src : NodeID}
    (hk : Measure.nextKey st' h src ≠ Measure.nextKey st h src) :
    Measure.expectedAt st' h src ≠ Measure.expectedAt st h src :=
  fun e => hk (by simp [Measure.nextKey, e])

theorem nextKey_change (h src : NodeID)
    (hk : Measure.nextKey (nextState wf pcall0 crypto codec st tr qy) h src ≠
      Measure.nextKey st h src) :
    Measure.expectedAt st h src <
      Measure.expectedAt (nextState wf pcall0 crypto codec st tr qy) h src :=
  Nat.lt_of_le_of_ne (expectedAt_mono wf pcall0 crypto codec st tr qy h src)
    (fun e => nextKey_change' hk e.symm)

theorem aComp_lt_of_nextKey_change (h src : NodeID)
    (cnt : ProtocolDefinitions.Counter) (hpos : 0 < Task.aComp st h src cnt)
    (hk : Measure.nextKey (nextState wf pcall0 crypto codec st tr qy) h src ≠
      Measure.nextKey st h src) :
    Task.aComp (nextState wf pcall0 crypto codec st tr qy) h src cnt <
      Task.aComp st h src cnt := by
  obtain ⟨n, hn⟩ := honest_of_aComp_pos hpos
  obtain ⟨n', hn'⟩ := PhaseViews.honest_fwd wf pcall0 crypto codec st tr qy hn
  have hr := nextKey_change wf pcall0 crypto codec st tr qy h src hk
  rw [aComp_honest hn] at hpos ⊢
  rw [aComp_honest hn']
  omega

theorem aComp_eq_of_key (h src : NodeID) (cnt : ProtocolDefinitions.Counter)
    (hpos : 0 < Task.aComp st h src cnt)
    (hk : Measure.nextKey (nextState wf pcall0 crypto codec st tr qy) h src =
      Measure.nextKey st h src) :
    Task.aComp (nextState wf pcall0 crypto codec st tr qy) h src cnt =
      Task.aComp st h src cnt := by
  obtain ⟨n, hn⟩ := honest_of_aComp_pos hpos
  obtain ⟨n', hn'⟩ := PhaseViews.honest_fwd wf pcall0 crypto codec st tr qy hn
  have he : Measure.expectedAt (nextState wf pcall0 crypto codec st tr qy) h
      src = Measure.expectedAt st h src := congrArg Prod.snd hk
  rw [aComp_honest hn, aComp_honest hn', he]

end Key

section Restrict

open StoreFacts (NT) in
open PhaseRunsFetch2 (EdgeMsgAt) in
theorem msg_lockstep1 {NN M1 M2 C1 C2 : Type} (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (b : EnumeratedNetwork.Transition (JoinProgram2Sum.X2 C1 C2) NN) (d : NodeID)
    (h : EdgeMsgAt (AbstractProtocol2Sum.lockstep1 codec b) d) : EdgeMsgAt b d := by
  rcases b with ⟨g⟩ | ⟨d', c, l⟩
  · obtain ⟨_, _, _, _, _, e⟩ := h; simp [AbstractProtocol2Sum.lockstep1] at e
  · obtain ⟨c1, cr, s, m, o, e⟩ := h
    cases l with
    | interrupt => simp [AbstractProtocol2Sum.lockstep1] at e
    | timeout t => simp [AbstractProtocol2Sum.lockstep1] at e
    | message cr' s' m' p' =>
      have hnt : NT (AbstractProtocol2Sum.lockstep1 codec
          (.local_ d' c (.message cr' s' m' p'))) d := ⟨c1, _, e, fun t ht => by cases ht⟩
      obtain ⟨c2, l2, e2, -⟩ := (StoreFacts.nt_lockstep1 codec d d' c _).1 hnt
      obtain ⟨rfl, -, -⟩ := EnumeratedNetwork.Transition.local_.inj e2
      exact ⟨c, cr', s', m', p', rfl⟩

open StoreFacts (NT) in
open PhaseRunsFetch2 (EdgeMsgAt) in
theorem msg_lockstep2 {NN M1 M2 C1 C2 : Type} (codec : Codec.Bytes (JoinProgram2Sum.U2 M1 M2))
    (b : EnumeratedNetwork.Transition (JoinProgram2Sum.X2 C1 C2) NN) (d : NodeID)
    (h : EdgeMsgAt (AbstractProtocol2Sum.lockstep2 codec b) d) : EdgeMsgAt b d := by
  rcases b with ⟨g⟩ | ⟨d', c, l⟩
  · obtain ⟨_, _, _, _, _, e⟩ := h; simp [AbstractProtocol2Sum.lockstep2] at e
  · obtain ⟨c1, cr, s, m, o, e⟩ := h
    cases l with
    | interrupt => simp [AbstractProtocol2Sum.lockstep2] at e
    | timeout t => simp [AbstractProtocol2Sum.lockstep2] at e
    | message cr' s' m' p' =>
      have hnt : NT (AbstractProtocol2Sum.lockstep2 codec
          (.local_ d' c (.message cr' s' m' p'))) d := ⟨c1, _, e, fun t ht => by cases ht⟩
      obtain ⟨c2, l2, e2, -⟩ := (StoreFacts.nt_lockstep2 codec d d' c _).1 hnt
      obtain ⟨rfl, -, -⟩ := EnumeratedNetwork.Transition.local_.inj e2
      exact ⟨c, cr', s', m', p', rfl⟩

open PhaseRunsFetch2 (EdgeMsgAt) in
theorem msg_wrap {C S N NN : Type} (ctx0 : C) (st : ProofBuilder.AbstractState S N)
    (b : EnumeratedNetwork.Transition C NN) (d : NodeID)
    (h : EdgeMsgAt (AbstractProtocol2Sum.wrapTransition ctx0 st b) d) : EdgeMsgAt b d := by
  rcases b with ⟨g⟩ | ⟨d', c, l⟩
  · obtain ⟨_, _, _, _, _, e⟩ := h
    revert e; dsimp only [AbstractProtocol2Sum.wrapTransition]; simp
  · obtain ⟨c', e⟩ := StoreFacts.nt_wrap ctx0 st d d' c l
    rw [e] at h
    obtain ⟨c1, cr, s, m, o, e2⟩ := h
    obtain ⟨rfl, -, rfl⟩ := EnumeratedNetwork.Transition.local_.inj e2
    exact ⟨c, cr, s, m, o, rfl⟩

variable (wf : Runtime.Message → Bool) (crypto : Cryptosystem Nonce)
  (codec : Codec.Bytes (Message M CS CL)) (st : State P1 P2)
  (tr : AbstractNetwork.Transition ReplicatedLogServiceAPI.Context Nonce
    (ExtraTransition P1 P2))
  (qy : Option Query)

theorem nt_rTr (d : NodeID) :
    StoreFacts.NT (rTr wf crypto codec tr qy).base d ↔ StoreFacts.NT tr.base d := by
  rcases tr with ⟨b, a⟩
  simp only [rTr]
  rcases b with ⟨g⟩ | ⟨d', c, l⟩ <;> simp [StoreFacts.NT, ProofBuilder.restrictTransition]

theorem msg_rTr (d : NodeID) :
    PhaseRunsFetch2.EdgeMsgAt (rTr wf crypto codec tr qy).base d ↔
      PhaseRunsFetch2.EdgeMsgAt tr.base d := by
  rcases tr with ⟨b, a⟩
  simp only [rTr]
  rcases b with ⟨g⟩ | ⟨d', c, l⟩ <;>
    simp [PhaseRunsFetch2.EdgeMsgAt, ProofBuilder.restrictTransition]

theorem actsAt_cs_iff (d : NodeID) :
    PhaseRunsFetch.ActsAt (JoinStep.csTr wf crypto codec st tr qy) d ↔
      StoreFacts.NT tr.base d :=
  (StoreFacts.nt_join2 _ _ _ _ d).trans ((StoreFacts.nt_join1 _ _ _ _ d).trans
    (nt_rTr wf crypto codec tr qy d))

theorem actsAt_cs_of_edgeMsg {d : NodeID} (h : PhaseRunsFetch2.EdgeMsgAt tr.base d) :
    PhaseRunsFetch.ActsAt (JoinStep.csTr wf crypto codec st tr qy) d := by
  refine (actsAt_cs_iff wf crypto codec st tr qy d).2 ?_
  obtain ⟨c, cr, s, m, o, e⟩ := h
  exact ⟨c, _, e, fun t ht => by cases ht⟩

theorem edgeMsg_of_messageAt_cs {d : NodeID}
    (h : PhaseRunsFetch.MessageAt (JoinStep.csTr wf crypto codec st tr qy) d) :
    PhaseRunsFetch2.EdgeMsgAt tr.base d :=
  (msg_rTr wf crypto codec tr qy d).1 (msg_wrap _ _ _ d (msg_lockstep1 _ _ d
    (msg_wrap _ _ _ d (msg_lockstep2 _ _ d h))))

end Restrict

end LiveGlue

end HotStuffLogServiceRestriction
