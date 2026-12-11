import Lib4H.RClients.Steps
import Lib4.ReplicatedLogService.Live

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum View ViewProof Value)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace RClientsRemoveNetwork

theorem step_keys (wf : Runtime.Message → Bool) (size : Nat)
    (period : SeqNum) (xn : ExecutionLedger.Ledger)
    (d : ExecutionLedger.Decision) (run : Bool) (s : NodeID) (j : Nat)
    (hj : ExecutionLedger.expected xn s ≤ j ∧
      j < ExecutionLedger.expected
        (ExecutionLedger.step wf size period xn d run).1 s) :
    (s, j) ∈ (ExecutionLedger.step wf size period xn d run).2.2 := by
  have hrec : ExecutionLedger.expected (ExecutionLedger.record xn d) s =
      ExecutionLedger.expected xn s := by
    apply ReplicatedLogServiceRestriction.live_expected_cnts
    unfold ExecutionLedger.record; split <;> rfl
  cases run with
  | false =>
    simp only [ExecutionLedger.step, Bool.false_eq_true, ↓reduceIte] at hj
    rw [hrec] at hj
    exact absurd hj.2 (Nat.not_lt.mpr hj.1)
  | true =>
    simp only [ExecutionLedger.step, ↓reduceIte, ExecutionLedger.run] at hj ⊢
    rw [← hrec] at hj
    exact (ReplicatedLogServiceRestriction.execute_keys wf size 0
      (ExecutionLedger.record xn d) _ _).2 s j hj

theorem allocationEq (n : AbstractRClients.Node) (s : NodeID) :
    AbstractRClients.allocation n s = (n.allocation.get? s).getD 0 := by
  unfold AbstractRClients.allocation
  split
  · rename_i h; rw [Dafny.Map.get_eq_get? _ _ h]; rfl
  · rename_i h; rw [(Dafny.Map.get?_eq_none_iff _ _).2 h]; rfl

theorem allocCnt_same (params : AbstractRClients.Parameters)
    (a b : AbstractRClients.Node) (h1 : AbstractRClients.AllocCnt params a)
    (h2 : b.held = a.held ∧ b.load = a.load ∧ b.allocation = a.allocation) :
    AbstractRClients.AllocCnt params b := by
  have hA : ∀ s, AbstractRClients.allocation b s =
      AbstractRClients.allocation a s := by
    intro s; unfold AbstractRClients.allocation; rw [h2.2.2]
  have hH : ∀ s, AbstractRClients.heldOf b s = AbstractRClients.heldOf a s :=
    by intro s; unfold AbstractRClients.heldOf; rw [h2.1]
  obtain ⟨a1, a2, a3⟩ := h1
  exact ⟨fun k hk => a1 k (h2.1 ▸ hk), fun s => by rw [hA, hH]; exact a2 s,
    by rw [h2.2.1, h2.1]; exact a3⟩

theorem releaseKey_cnt (params : AbstractRClients.Parameters)
    (node : AbstractRClients.Node) (key : Key)
    (h : AbstractRClients.AllocCnt params node) :
    AbstractRClients.AllocCnt params (AbstractRClients.releaseKey node key) ∧
    ∀ k, k ∈ (AbstractRClients.releaseKey node key).held ↔
      k ∈ node.held ∧ k ≠ key := by
  by_cases hk : key ∈ node.held
  · have hn' : AbstractRClients.releaseKey node key = { node with
        held := node.held.erase key,
        arrivals := RClientsImplementation.remove node.arrivals key,
        inflight := node.inflight.erase key,
        load := if node.load > 0 then node.load - 1 else 0,
        allocation := node.allocation.insert key.1
          (if AbstractRClients.allocation node key.1 > 0 then
            AbstractRClients.allocation node key.1 - 1 else 0) } := by
      simp only [AbstractRClients.releaseKey, hk, ↓reduceIte]
    rw [hn']
    obtain ⟨a1, a2, a3⟩ := h
    have hkeys : (node.held.erase key).keys = node.held.keys.erase key :=
      Dafny.Map.keys_erase _ _
    have hkin : key ∈ node.held.keys := by simpa using hk
    have hkin2 :
        key ∈ node.held.keys.filter (fun k => k.1 = key.1) := by simp [hkin]
    unfold AbstractRClients.heldOf at a2
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro k hk'
      simp only [Dafny.Map.mem_erase] at hk'
      exact a1 k hk'.2
    · intro s
      rw [allocationEq, Dafny.Map.get?_insert_eq]
      show _ = ((node.held.erase key).keys.filter (fun k => k.1 = s)).card
      rw [hkeys, Finset.filter_erase]
      split
      · rename_i hs; subst hs
        rw [Finset.card_erase_of_mem hkin2, ← a2 key.1]
        simp only [Option.getD_some]; split_ifs <;> omega
      next hs =>
        rw [← allocationEq, a2 s]
        congr 1
        rw [Finset.erase_eq_of_notMem]
        simp; intro _ h'; exact hs h'.symm
    · have hcard : (node.held.keys.erase key).card + 1 = node.held.keys.card :=
        Finset.card_erase_add_one hkin
      show (if node.load > 0 then node.load - 1 else 0) =
        (node.held.erase key).keys.card
      rw [hkeys]; split_ifs <;> omega
    · intro k
      show k ∈ node.held.erase key ↔ _
      simp only [Dafny.Map.mem_erase]
      exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  · have hn' : AbstractRClients.releaseKey node key = node := by
      simp only [AbstractRClients.releaseKey, hk, ↓reduceIte]
    rw [hn']
    refine ⟨h, fun k => ⟨fun hk' => ⟨hk', fun e => hk (e ▸ hk')⟩,
      fun h => h.1⟩⟩

theorem release_cnt (params : AbstractRClients.Parameters) (keys : List Key) :
    ∀ (node : AbstractRClients.Node),
    AbstractRClients.AllocCnt params node →
    AbstractRClients.AllocCnt params (AbstractRClients.release node keys) ∧
    ∀ k, k ∈ (AbstractRClients.release node keys).held ↔
      k ∈ node.held ∧ k ∉ keys := by
  induction keys with
  | nil =>
    intro node h
    exact ⟨h, fun k => by simp [AbstractRClients.release]⟩
  | cons key keys ih =>
    intro node h
    obtain ⟨k1, k2⟩ := releaseKey_cnt params node key h
    obtain ⟨r1, r2⟩ := ih (AbstractRClients.releaseKey node key) k1
    have hc : AbstractRClients.release node (key :: keys) =
        AbstractRClients.release (AbstractRClients.releaseKey node key) keys :=
      rfl
    rw [hc]
    refine ⟨r1, fun k => ?_⟩
    rw [r2, k2, List.mem_cons, not_or]
    exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩

theorem admit_cnt (params : AbstractRClients.Parameters)
    (node : AbstractRClients.Node) (expected : RClientsAPI.ExpectedQ)
    (wellformed : Runtime.Message → Bool) (oc : Option CoreAPI.Candidate)
    (h : AbstractRClients.AllocCnt params node) :
    let n' := AbstractRClients.admit_ params node expected wellformed oc
    AbstractRClients.AllocCnt params n' ∧
    ∀ k, k ∈ n'.held → k ∈ node.held ∨
      (AbstractRClients.AdmitOk params node expected wellformed oc ∧
        ∃ c, oc = some c ∧ k = c.key) := by
  intro n'
  by_cases hok : AbstractRClients.AdmitOk params node expected wellformed oc
  · cases oc with
    | none => exact absurd hok (by simp [AbstractRClients.AdmitOk])
    | some c =>
      have hn' : n' = { node with
          held := node.held.insert c.key (c.val, c.proof),
          arrivals := node.arrivals ++ [c.key],
          load := node.load + 1,
          allocation := node.allocation.insert c.key.1
            (AbstractRClients.allocation node c.key.1 + 1) } := by
        simp only [n', AbstractRClients.admit_, hok, ↓reduceIte]
      rw [hn']
      have hok' := hok
      simp only [AbstractRClients.AdmitOk] at hok'
      obtain ⟨hsz, hnot, -⟩ := hok'
      set key := c.key with hkey
      obtain ⟨a1, a2, a3⟩ := h
      unfold AbstractRClients.heldOf at a2
      have hkeys :
          (node.held.insert key (c.val, c.proof)).keys =
            insert key node.held.keys :=
        Dafny.Map.keys_insert _ _ _
      have hnk : key ∉ node.held.keys := by simpa using hnot
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · intro k hk
        simp only [Dafny.Map.mem_insert] at hk
        rcases hk with rfl | hk
        · exact hsz
        · exact a1 k hk
      · intro s
        rw [allocationEq, Dafny.Map.get?_insert_eq]
        show _ = (Finset.filter (fun k => k.1 = s)
            (node.held.insert key _).keys).card
        rw [hkeys, Finset.filter_insert]
        split
        · rename_i hs; subst hs
          rw [ite_eq_left rfl, Finset.card_insert_of_notMem (by simp [hnk]),
              ← a2]
          rfl
        next hs =>
          rw [ite_eq_right (fun e => hs e.symm), ← allocationEq, a2 s]
      · show node.load + 1 = (node.held.insert key _).keys.card
        rw [hkeys, Finset.card_insert_of_notMem hnk, a3]
      · intro k hk
        simp only [Dafny.Map.mem_insert] at hk
        by_cases hkk : k = key
        · exact Or.inr ⟨hok, c, rfl, hkk⟩
        · exact Or.inl (hk.resolve_left hkk)
  · have hn' : n' = node := by
      simp only [n', AbstractRClients.admit_, hok, ↓reduceIte]
    rw [hn']
    exact ⟨h, fun k hk => Or.inl hk⟩

theorem unflightDecided_same (node : AbstractRClients.Node)
    (d : Option (Nat × Option Key)) :
    let b := AbstractRClients.unflightDecided node d
    b.held = node.held ∧ b.load = node.load ∧
      b.allocation = node.allocation := by
  rcases d with _ | ⟨_, _ | _⟩ <;> exact ⟨rfl, rfl, rfl⟩

theorem mark_same (node : AbstractRClients.Node)
    (p : Option (View × Option Key)) :
    let b := AbstractRClients.mark node p
    b.held = node.held ∧ b.load = node.load ∧
      b.allocation = node.allocation := by
  rcases p with _ | ⟨v, _ | key⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · unfold AbstractRClients.mark
    dsimp only
    split <;> exact ⟨rfl, rfl, rfl⟩

def NodeInv (n : RClientsImplementation.Node) : Prop :=
  AbstractRClients.AllocCnt n.params.toPublicParameters (interpretNode n) ∧
    AbstractRClients.HeldAbove (interpretNode n)

theorem nodeInv_safe (n : RClientsImplementation.Node) (h : NodeInv n) :
    AbstractRClients.AllocCnt n.params.toPublicParameters (interpretNode n) ∧
      AbstractRClients.HeldAbove (interpretNode n) :=
  h

theorem nodeInv_init (p : RClientsAPI.Parameters) :
    NodeInv (RClientsImplementation.init p) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro k hk; exact absurd hk (Dafny.Map.not_mem_empty k)
  · intro s
    have h1 : AbstractRClients.allocation
        (interpretNode (RClientsImplementation.init p)) s = 0 := by
      unfold AbstractRClients.allocation
      exact dite_eq_right_iff.2 (fun h => absurd h (Dafny.Map.not_mem_empty s))
    rw [h1]
    symm
    unfold AbstractRClients.heldOf
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k hk
    exact absurd ((Dafny.Map.mem_keys _ _).1 hk) (Dafny.Map.not_mem_empty k)
  · show 0 = (Dafny.Map.empty : Dafny.Map Key (Value × ViewProof)).keys.card
    rw [eq_comm, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro k hk
    exact absurd ((Dafny.Map.mem_keys _ _).1 hk) (Dafny.Map.not_mem_empty k)
  · intro k hk; exact absurd hk (Dafny.Map.not_mem_empty k)

theorem interpret_stepOf {Env LazySig : Type}
    (codec : Codec.Bytes RClientsImplementation.Message)
    (n : RClientsImplementation.Node)
    (rt : NodeRuntime.Input Env RClientsAPI.Context LazySig) :
    let s := RClientsImplementation.stepLedger n rt.ctx.wellformed
      (rt.ctx.record ()) (rt.ctx.run ())
    let node4 := AbstractRClients.mark
      (AbstractRClients.admit_ n.params.toPublicParameters
        (AbstractRClients.unflightDecided
          (AbstractRClients.release (interpretNode n) s.2.2)
          (rt.ctx.decided ()))
        (ExecutionLedger.expected s.1) rt.ctx.wellformed
        (AbstractRClients.offered (privateCall codec) rt.ctx rt.evt))
      (rt.ctx.proposed ())
    interpretNode (stepOf codec n rt) =
      { node4 with
        ledger := s.1,
        decided := RClientsImplementation.noteDecided node4.decided
          (rt.ctx.decided ()) s.1.exec,
        casts := RClientsImplementation.castsAfter n.params.toPublicParameters
          (interpretNode n).casts n.ledger s.1 (rt.ctx.snapshot ()) } := by
  intro s node4
  unfold stepOf
  dsimp only
  rw [interpret_upd, mark_interpret, candidate_interpret,
    unflightDecided_interpret, release_interpret, unflightDecided_params,
    release_params]
  rfl

theorem nodeInv_step {Env LazySig : Type}
    (codec : Codec.Bytes RClientsImplementation.Message)
    (n : RClientsImplementation.Node)
    (rt : NodeRuntime.Input Env RClientsAPI.Context LazySig)
    (h : NodeInv n) :
    NodeInv (RClientsImplementation.handleHelper codec n rt).1 := by
  rw [handleHelper_fst]
  split
  · exact h
  · obtain ⟨hA, hH⟩ := h
    unfold NodeInv
    rw [stepOf_params, interpret_stepOf]
    set params := n.params.toPublicParameters
    set s := RClientsImplementation.stepLedger n rt.ctx.wellformed
      (rt.ctx.record ()) (rt.ctx.run ()) with hs
    set E := ExecutionLedger.expected s.1
    set oc := AbstractRClients.offered (privateCall codec) rt.ctx rt.evt
    obtain ⟨r1, r2⟩ := release_cnt params s.2.2 (interpretNode n) hA
    set node1 := AbstractRClients.release (interpretNode n) s.2.2
    set node2 := AbstractRClients.unflightDecided node1 (rt.ctx.decided ())
    have u := unflightDecided_same node1 (rt.ctx.decided ())
    have hA2 : AbstractRClients.AllocCnt params node2 :=
      allocCnt_same params node1 node2 r1 u
    obtain ⟨a1, a2⟩ := admit_cnt params node2 E rt.ctx.wellformed oc hA2
    set node3 := AbstractRClients.admit_ params node2 E rt.ctx.wellformed oc
    have m := mark_same node3 (rt.ctx.proposed ())
    set node4 := AbstractRClients.mark node3 (rt.ctx.proposed ())
    refine ⟨allocCnt_same params node3 _ a1 m, ?_⟩
    intro k hk
    have hk3 : k ∈ node3.held := m.1 ▸ hk
    show k.2 ≥ ExecutionLedger.expected s.1 k.1
    rcases a2 k hk3 with hk2 | ⟨hok, c, hoc, rfl⟩
    · have hk1 : k ∈ node1.held := u.1 ▸ hk2
      obtain ⟨hkn, hkx⟩ := (r2 k).1 hk1
      have hold : k.2 ≥ ExecutionLedger.expected n.ledger k.1 := hH k hkn
      by_contra hlt
      push Not at hlt
      apply hkx
      have := step_keys rt.ctx.wellformed n.params.issuers 0 n.ledger
        (rt.ctx.record ()) (rt.ctx.run ()) k.1 k.2 ⟨hold, hlt⟩
      exact this
    · rw [hoc] at hok
      exact hok.2.2.1

end RClientsRemoveNetwork
