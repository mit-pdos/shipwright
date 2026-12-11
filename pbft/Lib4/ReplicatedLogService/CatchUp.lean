import Lib4.ReplicatedLogService.GoodEntry

open Runtime (NodeID Event)
open ProtocolDefinitions (SeqNum Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical
open CoreStep

namespace ReplicatedLogServiceRestriction

macro "cu_unab" : tactic => `(tactic| (
  bad_unab
  try unfold ProtocolDefinitions.Counter at *
  try unfold AbstractReplicatedLogService.Counter at *))

theorem tSlot_spec {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (st : State P1 P2 P4) (src : NodeID) (T : Nat) (h1 : NodesOk wf st)
    (hs : src < issuers st) (q : NodeID)
    (hq : q < st.nodes.length ∧ st.nodes[q]!.isSome = true)
    (hT : T ≤ ExecutionLedger.expected st.nodes[q]!.get!.first.second.first.ledger src) :
    tSlot wf st src T ≤ st.nodes[q]!.get!.first.second.first.ledger.exec ∧
    T ≤ ((fold wf st.extra.first.first.log (issuers st)
      (tSlot wf st src T)).done[src]!).length ∧
    ∀ k, k < tSlot wf st src T →
      ((fold wf st.extra.first.first.log (issuers st) k).done[src]!).length < T := by
  obtain ⟨⟨hlen, _, _, _, _, _, hexp⟩, _⟩ := h1 q hq
  have hP : src < (fold wf st.extra.first.first.log (issuers st)
      st.nodes[q]!.get!.first.second.first.ledger.exec).done.length ∧
      T ≤ ((fold wf st.extra.first.first.log (issuers st)
        st.nodes[q]!.get!.first.second.first.ledger.exec).done[src]!).length :=
    ⟨by rw [hlen]; exact hs, by rw [← hexp src hs]; exact hT⟩
  have hex : ∃ k, src < (fold wf st.extra.first.first.log (issuers st)
      k).done.length ∧ T ≤ ((fold wf st.extra.first.first.log (issuers st)
        k).done[src]!).length := ⟨_, hP⟩
  have he : tSlot wf st src T = Nat.find hex := by
    unfold tSlot; rw [dite_eq_left hex]
  rw [he]
  refine ⟨Nat.find_min' hex hP, (Nat.find_spec hex).2, fun k hk => ?_⟩
  have hn := Nat.find_min hex hk
  rw [fold_size] at hn
  exact Nat.lt_of_not_le (fun h => hn ⟨hs, h⟩)

theorem lt_tSlot {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (st : State P1 P2 P4) (src : NodeID) (T : Nat) (h1 : NodesOk wf st)
    (hs : src < issuers st) (hq : SomeAt st src T) (p : NodeID)
    (hp : p < st.nodes.length ∧ st.nodes[p]!.isSome = true)
    (hpT : ExecutionLedger.expected st.nodes[p]!.get!.first.second.first.ledger src < T) :
    st.nodes[p]!.get!.first.second.first.ledger.exec < tSlot wf st src T := by
  obtain ⟨q, hq1, hq2, hq3⟩ := hq
  obtain ⟨-, hT, -⟩ := tSlot_spec wf st src T h1 hs q ⟨hq1, hq2⟩ hq3
  obtain ⟨⟨_, _, _, _, _, _, hexp⟩, _⟩ := h1 p hp
  by_contra hc
  have hm := (fold_monotone wf st.extra.first.first.log (issuers st)
    (tSlot wf st src T) st.nodes[p]!.get!.first.second.first.ledger.exec
    (Nat.le_of_not_lt hc)).2.2 src hs
  have := hexp src hs
  cu_unab
  omega

theorem recorded_below {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (st : State P1 P2 P4) (src : NodeID) (T : Nat) (h1 : NodesOk wf st)
    (hs : src < issuers st) (hq : SomeAt st src T) (m : Nat)
    (hm : m < tSlot wf st src T) : RecordedSomewhere st m := by
  obtain ⟨q, hq1, hq2, hq3⟩ := hq
  obtain ⟨hle, -, -⟩ := tSlot_spec wf st src T h1 hs q ⟨hq1, hq2⟩ hq3
  obtain ⟨⟨_, _, _, _, hrange, _, _⟩, _⟩ := h1 q ⟨hq1, hq2⟩
  refine ⟨q, hq1, hq2, ?_⟩
  by_cases hl : m < st.nodes[q]!.get!.first.second.first.ledger.low
  · exact Or.inr hl
  · exact Or.inl (hrange m ⟨Nat.le_of_not_lt hl, Nat.lt_of_lt_of_le hm hle⟩)

theorem tSlot_kept {P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (st st' : State P1 P2 P4) (src : NodeID) (T : Nat) (h1 : NodesOk wf st)
    (hs : src < issuers st) (hlen : issuers st' = issuers st)
    (hq : SomeAt st src T)
    (hext : LogExtends st.extra.first.first.log st'.extra.first.first.log) :
    tSlot wf st' src T = tSlot wf st src T := by
  obtain ⟨q, hq1, hq2, hq3⟩ := hq
  obtain ⟨hle, hT, hmin⟩ := tSlot_spec wf st src T h1 hs q ⟨hq1, hq2⟩ hq3
  obtain ⟨⟨_, _, _, _, _, hmem, _⟩, _⟩ := h1 q ⟨hq1, hq2⟩
  have hagree : ∀ k : Nat, k ≤ st.nodes[q]!.get!.first.second.first.ledger.exec →
      fold wf st'.extra.first.first.log (issuers st') k =
        fold wf st.extra.first.first.log (issuers st) k := by
    intro k hk
    rw [hlen]
    refine (fold_agree wf _ _ _ k ?_).symm
    intro n hn
    have hn1 := hmem n (by omega)
    have hn2 := hext n hn1
    exact ⟨⟨fun _ => hn2.1, fun _ => hn1⟩, fun _ => hn2.2.symm⟩
  have hex' : ∃ k, src < (fold wf st'.extra.first.first.log (issuers st')
      k).done.length ∧ T ≤ ((fold wf st'.extra.first.first.log (issuers st')
        k).done[src]!).length :=
    ⟨tSlot wf st src T, by rw [hagree _ hle, fold_size]; exact hs,
      by rw [hagree _ hle]; exact hT⟩
  have he : tSlot wf st' src T = Nat.find hex' := by
    unfold tSlot; rw [dite_eq_left hex']
  rw [he]
  apply le_antisymm
  · exact Nat.find_min' hex' ⟨by rw [hagree _ hle, fold_size]; exact hs,
      by rw [hagree _ hle]; exact hT⟩
  · by_contra hc
    have hlt := Nat.lt_of_not_le hc
    have h0 := Nat.find_spec hex'
    have hk : Nat.find hex' ≤ st.nodes[q]!.get!.first.second.first.ledger.exec := by
      omega
    rw [hagree _ hk] at h0
    have := hmin _ hlt
    omega

theorem catch_step {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src p : NodeID)
    (h1 : InvarHelper wf pcall0 codec st)
    (h2 : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy)
    (h3 : st.stable = true)
    (hcs : AbstractReplicatedLogService.ContextStep (aState wf codec st)
      { base := tr.base, abs := interpretTransition wf pcall0 cparams crypto
          codec st tr qy })
    (hs : src < issuers st)
    (hp : p < st.nodes.length ∧ st.nodes[p]!.isSome = true)
    (hq : SomeAt st src
      (ExecutionLedger.expected st.nodes[p]!.get!.first.second.first.ledger src + 1))
    (hpe : ExecutionLedger.expected (nextState wf pcall0 cparams crypto codec st tr
        qy).nodes[p]!.get!.first.second.first.ledger src =
      ExecutionLedger.expected st.nodes[p]!.get!.first.second.first.ledger src)
    (hcan : CanFetch st p) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let _vx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf
    let m := catchMeasure wf st p src
    let m' := catchMeasure wf st' p src
    ULess m'.1 m.1 ∨
      (¬ FairU wf pcall0 cparams crypto codec m.2 st tr qy ∧
        m.1 = m'.1 ∧ m.2 = m'.2) := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  intro st' vx m m'
  obtain ⟨hinv', hext⟩ := invar_step wf pcall0 cparams crypto codec st tr qy h1 h2 hcs
  have hok := h1.2.2.2.1
  have hok' := hinv'.2.2.2.1
  obtain ⟨hlen, hsome, -⟩ := x_logs_grow (hcore := hcore) wf pcall0 cparams crypto codec st tr qy h2
  have hp' : p < st'.nodes.length ∧ st'.nodes[p]!.isSome = true :=
    ⟨hlen ▸ hp.1, (hsome _ hp.1) ▸ hp.2⟩
  set T := ExecutionLedger.expected st.nodes[p]!.get!.first.second.first.ledger src + 1
    with hT
  have hTe : ExecutionLedger.expected st'.nodes[p]!.get!.first.second.first.ledger src + 1 =
      T := by rw [hT, ← hpe]
  have hpT : ExecutionLedger.expected st.nodes[p]!.get!.first.second.first.ledger src < T := by
    rw [hT]; exact Nat.lt_succ_self _
  have hiss : issuers st' = issuers st := issuers_step _ _ _ _ _ _ _ _
  have hts := tSlot_kept wf st st' src T hok hs hiss hq hext
  have hlt := lt_tSlot wf st src T hok hs hq p hp hpT
  set xp := st.nodes[p]!.get!.first.second.first.ledger with hxp
  set xp' := st'.nodes[p]!.get!.first.second.first.ledger with hxp'
  have hfe : m = ((.lagging, tSlot wf st src T - xp.exec), .extraF (.slotF p xp.exec)) := by
    simp only [m, catchMeasure, hcan, ↓reduceIte]; rfl
  have hfe' : CanFetch st' p →
      m' = ((.lagging, tSlot wf st src T - xp'.exec), .extraF (.slotF p xp'.exec)) := by
    intro h; simp only [m', catchMeasure, h, ↓reduceIte]; rw [← hxp', hTe, hts]
  have hid' : ¬ CanFetch st' p → m'.1 = (.lagging, 0) := by
    intro h; simp only [m', catchMeasure, h, ↓reduceIte]
  have hcfe : CanFetch st p → CanFetch st' p ∨ xp'.exec > xp.exec :=
    fun h => (held_kept_unless_run_any_aux_bs wf pcall0 cparams crypto codec st tr qy p
      h1 h2 hp).2.2 h
  have hlt0 : xp.exec < tSlot wf st src T := hlt
  rw [hfe]
  by_cases hc' : CanFetch st' p
  · rw [hfe' hc']
    have hrec : RecordedSomewhere st xp.exec := recorded_below wf st src T hok hs hq _ hlt
    rcases slot_step wf pcall0 cparams crypto codec st tr qy p
        (tSlot wf st src T) (tSlot wf st src T) h2 h3 hp hcan hrec hlt0 le_rfl hcore with
      hd | ⟨hd, hex, hnf⟩
    · left; exact uLess_pair _ _ _ hd
    · right; exact ⟨hnf, by rw [hd], by rw [hex]⟩
  ·
    left
    rw [hid' hc']
    have hmove : xp'.exec > xp.exec := (hcfe hcan).resolve_left hc'
    refine uLess_pair _ _ _ ?_
    cu_unab
    omega

theorem task_phase_catch {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M))
    (aparams : List (Option ReplicatedLogServiceImplementation.ImplParameters))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (p src : NodeID)
    (hcs : AbstractReplicatedLogService.ContextStep (aState wf codec st)
      { base := tr.base, abs := interpretTransition wf pcall0
          (ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams)
          crypto codec st tr qy }) :
    let cparams :=
      ProofBuilder.mapParams ReplicatedLogServiceImplementation.ppJ aparams
    let _vx := cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf
    TaskAtV wf pcall0 cparams crypto codec (Invar wf pcall0) ULess (interpretExtra wf)
        (interpretNode wf) (interpretTransition wf pcall0 cparams)
        (fun _ (_ : Unit) st => measureCatch wf st p src)
        (fun _ => LedgerLogService.FairCatch wf (interpretPrivateCall wf pcall0 codec)
          crypto p src)
        (fun _ _ => True) () st tr qy := by
  apply task_at_intro_bs
  intro hiq cparams vx st' m m'
  have h1 : InvarHelper wf pcall0 codec st := hiq.1
  have h2 := hiq.2
  obtain ⟨ha1, ha2, ha3⟩ := a_nodes wf codec st
  by_cases hen : LedgerLogService.CatchEnabled (aState wf codec st) p src
  swap
  · left; intro node hn h; exact absurd h hen
  have hen0 := hen
  obtain ⟨⟨node, hnode, ⟨k, hk⟩, mm, mnode, hmn, hlt⟩, -, -, hstab⟩ := hen0
  obtain ⟨hp1, hp2, hnd⟩ := honestNode_iff_get!.1 hnode
  have hp1' : p < st.nodes.length := ha1 ▸ hp1
  have hp2' : st.nodes[p]!.isSome = true := (ha2 p hp1').symm.trans hp2
  obtain ⟨hm1, hm2, hmd⟩ := honestNode_iff_get!.1 hmn
  have hm1' : mm < st.nodes.length := ha1 ▸ hm1
  have hm2' : st.nodes[mm]!.isSome = true := (ha2 mm hm1').symm.trans hm2
  rw [← hnd, ha3 p ⟨hp1', hp2'⟩] at hk hlt
  rw [← hmd, ha3 mm ⟨hm1', hm2'⟩] at hlt
  have hk' : (src, k) ∈ st.nodes[p]!.get!.first.second.second.held :=
    (Dafny.Map.mem_keys _ _).mp hk
  have hcan : CanFetch st p := held_pos_bs st p _ hk'
  have hs : src < issuers st :=
    (h1.2.2.2.2.2.2.2.2.2.2.2.2.1 p ⟨hp1', hp2'⟩ _ hk').1
  have hq : SomeAt st src
      (ExecutionLedger.expected st.nodes[p]!.get!.first.second.first.ledger src + 1) :=
    ⟨mm, hm1', hm2', hlt⟩
  have hstab' : st.stable = true := hstab
  obtain ⟨hs', -, hlen, hsome, -⟩ :=
      step_frame_aux_bs wf pcall0 cparams crypto codec st tr qy
  have hm : m = catchMeasure wf st p src := by
    simp only [m, measureCatch, hstab', not_true_eq_false, ↓reduceIte]
  have hm' : m' = catchMeasure wf st' p src := by
    have hs'' : st'.stable = true := hs' hstab'
    simp only [m', measureCatch, hs'', not_true_eq_false, ↓reduceIte]
  obtain ⟨-, -, hn⟩ := nodes_grow wf pcall0 cparams crypto codec st tr qy h1 h2
  have hge := (hn p ⟨hp1', hp2'⟩).2.2.2 src hs
  by_cases hpe : ExecutionLedger.expected
      st'.nodes[p]!.get!.first.second.first.ledger src =
      ExecutionLedger.expected st.nodes[p]!.get!.first.second.first.ledger src
  · have hc := catch_step wf pcall0 cparams crypto codec st tr qy src p h1 h2
      hstab' hcs hs ⟨hp1', hp2'⟩ hq hpe hcan
    rw [hm, hm']
    rcases hc with hc | hc
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr hc)
  left
  intro node0 hn0 _
  obtain ⟨-, -, hnd0⟩ := honestNode_iff_get!.1 hn0
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨dest, ctx, l⟩
  · exact absurd (catch_ledger_kept wf pcall0 cparams crypto codec st ⟨.global g, abs⟩
      qy p h1 h2 ⟨hp1', hp2'⟩ (fun h => h) ▸ rfl) hpe
  cases l with
  | interrupt =>
    exact absurd (by rw [catch_ledger_kept wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx .interrupt, abs⟩ qy p h1 h2 ⟨hp1', hp2'⟩ (fun h => h)]) hpe
  | timeout t =>
    exact absurd (by rw [catch_ledger_kept wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx (.timeout t), abs⟩ qy p h1 h2 ⟨hp1', hp2'⟩ (fun h => h)]) hpe
  | message c sr mg ps =>
  by_cases hd : dest = p
  swap
  · exact absurd (by rw [catch_ledger_kept wf pcall0 cparams crypto codec st
      ⟨.local_ dest ctx (.message c sr mg ps), abs⟩ qy p h1 h2 ⟨hp1', hp2'⟩
      (fun h => hd h)]) hpe
  subst hd
  obtain ⟨q, hq0, hqv'⟩ :=
    bad_query_at wf pcall0 cparams crypto codec st _ qy dest ctx _ h2 rfl
      ⟨hp1', hp2'⟩
  subst hq0
  have hN := node_step_refines wf pcall0 cparams crypto codec st
    ⟨.local_ dest ctx (.message c sr mg ps), abs⟩ (some q) ⟨hp1', hp2'⟩
      rfl hqv' h1 trivial
  obtain ⟨-, -, -, -, hinst⟩ := hN
  refine ⟨rfl, ?_⟩
  rw [← hnd0]
  simp only [LedgerLogService.nextNodeLocal]
  dsimp only at hinst ⊢
  rw [show ProofBuilder.semiInterpretStateExtra codec (interpretExtra wf)
      (interpretNode wf) st = aState wf codec st from rfl]
  rw [hinst, ha3 dest ⟨hp1', hp2'⟩]
  exact lt_of_le_of_ne hge (Ne.symm hpe)

end ReplicatedLogServiceRestriction
