import Lib4.Core.Window.Heartbeat

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum ValueCertificate Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical
open CoreWindow (dueBoundOf)

namespace CoreKept

theorem kept_ite_t {α : Type} {c : Prop} [Decidable c] (a b : α) (h : c) :
    (if c then a else b) = a := by simp [h]

theorem kept_ite_f {α : Type} {c : Prop} [Decidable c] (a b : α) (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

noncomputable def DeliversStableC {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2)
    (crypto : Cryptosystem Nonce) (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (k : NodeID × SeqNum) : Prop :=
  match mtr.base with
  | .local_ dest _ _ =>
    let evt := EnumeratedNetwork.transitionEvent crypto mtr.base
    let s := match evt with
      | .message msg _ => pcall.stablemsg msg
      | _ => none
    dest = k.1 ∧ s.isSome = true ∧ s.get!.1 ≥ k.2 ∧
      AbstractCore.StableDelivered pcall mst.extra.priv mst.nodes[k.1]!.get! s.get!
  | .global _ => False

theorem mod_aligned (lo p e : Nat)
    (h1 : p > 0 ∧ lo % p = 0 ∧ lo ≤ e ∧ e < lo + p) :
    e % p = e - lo ∧ e + p - e % p = lo + p := by
  obtain ⟨hp, hlo, hle, hlt⟩ := h1
  have hm : e % p = e - lo := by
    have he : e = lo + (e - lo) := by omega
    rw [he, Nat.add_mod, hlo, Nat.zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt (by omega)]
    omega
  exact ⟨hm, by omega⟩

theorem ck_kept {P2 Nonce : Type} (pcall : AbstractCore.PrivateCall P2)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (k : NodeID × NodeID × SeqNum)
    (h1 : match mtr.base with
      | .local_ dest _ _ => dest < mst.nodes.length ∧
          mst.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : k.2.1 < mst.nodes.length ∧ mst.nodes[k.2.1]!.isSome = true)
    (h3 : ¬ AbstractCore.DeliversVote pcall crypto mst mtr k) :
    let m := mst.extra.ckreach
    let m' := AbstractCore.nextCkreach pcall crypto codec mst mtr
    (Dafny.IMap.Mem m k → Dafny.IMap.Mem m' k ∧ (m' k).get! ≤ (m k).get!) ∧
    (Dafny.IMap.Mem m' k ∧ ¬ Dafny.IMap.Mem m k →
        (m' k).get! = mst.time + mst.delay) ∧
    (mst.stable = true ∧ AbstractCore.SendsVote mst mtr k →
        Dafny.IMap.Mem m' k ∧ (m' k).get! ≤ mst.time + mst.delay) := by
  intro m m'
  apply LeafStep.kept_core
  simp only [m', m, AbstractCore.nextCkreach, LeafStep.of_pred_get]
  simp only [AbstractCore.ckreachAt, honestNode_iff_guard, h2, h3,
      Dafny.IMap.dite_mem_get, not_true_eq_false, and_self, ↓reduceIte]

theorem dec_kept {P2 Nonce : Type} (pcall : AbstractCore.PrivateCall P2)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce) (k : NodeID × SeqNum × Nat ×
        ValueCertificate)
    (h1 : match mtr.base with
      | .local_ dest _ _ => dest < mst.nodes.length ∧
          mst.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : k.1 < mst.nodes.length ∧ mst.nodes[k.1]!.isSome = true)
    (h3 : ¬ (match mtr.base, EnumeratedNetwork.transitionEvent crypto mtr.base with
      | .local_ dest _ _, .message msg _ =>
        dest = k.1 ∧ pcall.decision msg = some (k.2.1, k.2.2.1, k.2.2.2)
      | _, _ => False)) :
    let m := mst.extra.decreach
    let m' := AbstractCore.nextDecreach pcall crypto codec mst mtr
    (Dafny.IMap.Mem m k → Dafny.IMap.Mem m' k ∧ (m' k).get! ≤ (m k).get!) ∧
    (Dafny.IMap.Mem m' k ∧ ¬ Dafny.IMap.Mem m k →
        (m' k).get! = mst.time + mst.delay) ∧
    (mst.stable = true ∧ AbstractCore.SendsDecision pcall crypto mst mtr
        k → Dafny.IMap.Mem m' k ∧ (m' k).get! ≤ mst.time + mst.delay) := by
  intro m m'
  apply LeafStep.kept_core
  simp only [m', m, AbstractCore.nextDecreach, LeafStep.of_pred_get]
  simp only [AbstractCore.decreachAt, honestNode_iff_guard, h2,
      Dafny.IMap.dite_mem_get, not_true_eq_false, and_self, ↓reduceIte]
  apply ite_eq_right_iff.mpr
  intro hx; exfalso; apply h3
  revert hx
  generalize EnumeratedNetwork.transitionEvent crypto mtr.base = e
  cases mtr.base <;> cases e <;> simp_all

theorem st_kept {P2 Nonce : Type} (pcall : AbstractCore.PrivateCall P2)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce) (k : NodeID × SeqNum)
    (h1 : match mtr.base with
      | .local_ dest _ _ => dest < mst.nodes.length ∧
          mst.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : k.1 < mst.nodes.length ∧ mst.nodes[k.1]!.isSome = true)
    (h3 : ¬ DeliversStableC pcall crypto mst mtr k) :
    let m := mst.extra.stablereach
    let m' := AbstractCore.nextStablereach pcall crypto codec mst mtr
    (Dafny.IMap.Mem m k → Dafny.IMap.Mem m' k ∧ (m' k).get! ≤ (m k).get!) ∧
    (Dafny.IMap.Mem m' k ∧ ¬ Dafny.IMap.Mem m k →
        (m' k).get! = mst.time + mst.delay) ∧
    (mst.stable = true ∧ AbstractCore.SendsStable pcall crypto mst mtr
        k → Dafny.IMap.Mem m' k ∧ (m' k).get! ≤ mst.time + mst.delay) := by
  intro m m'
  apply LeafStep.kept_core
  simp only [m', m, AbstractCore.nextStablereach, LeafStep.of_pred_get]
  simp only [AbstractCore.stablereachAt, honestNode_iff_guard, h2,
      Dafny.IMap.dite_mem_get, not_true_eq_false, and_self, ↓reduceIte]
  apply ite_eq_right_iff.mpr
  intro hx; exfalso; apply h3
  unfold DeliversStableC
  revert hx
  generalize EnumeratedNetwork.transitionEvent crypto mtr.base = e
  cases mtr.base <;> cases e <;> simp_all

theorem mcqv_not_both {P2 Nonce : Type}
    (pc0 : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage →
        AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2) (id : NodeID)
    (evt : Event) (q : CoreAPI.Query)
    (msg : Runtime.Message) (sigs : List Signature)
    (h1 : AbstractCore.QueryValid (pc0 codec) codec mst id evt q)
    (h2 : id < mst.nodes.length ∧ mst.nodes[id]!.isSome = true)
    (h3 : ((pc0 codec).ckvote mst.extra.priv msg sigs).isSome = true) :
    ((pc0 codec).fetch msg).isNone = true := by
  simp only [AbstractCore.queryValid_eq, h2, and_self, ↓reduceDIte] at h1
  rw [h1.2.2.2.1 msg, h1.2.2.2.2.1 msg sigs h3]
  rfl

theorem staleAsker_l {P2 : Type} (pcall : AbstractCore.PrivateCall P2)
    (priv : P2) (size : Nat)
    (n : AbstractCore.Node) (h : NodeID) (evt : Event)
    (l : NodeID) (b : Nat) (h1 : l < size ∧ l ≠ h ∧ 0 < b ∧ b ≤ n.ledger.low)
    (h2 : match evt with
      | .message msg sigs =>
        ((pcall.ckvote priv msg sigs).isSome = true ∧
          (pcall.ckvote priv msg sigs).get!.1 = l ∧
          (pcall.ckvote priv msg sigs).get!.2.1 = b ∧
            (pcall.fetch msg).isNone = true) ∨
        (∃ s : Nat, s < n.ledger.low ∧ pcall.fetch msg = some (l, s))
      | _ => False) :
    AbstractCore.staleAsker pcall priv size n h evt = some l := by
  obtain ⟨hl, hlh, hb, hbl⟩ := h1
  cases evt with
  | message msg sigs =>
    simp only at h2
    simp only [AbstractCore.staleAsker]
    rcases h2 with ⟨hv, hv1, hv2, hf⟩ | ⟨s, hs, hf⟩
    · have hf' :
          ¬ ((pcall.fetch msg).isSome = true ∧ (pcall.fetch msg).get!.1 < size ∧
          (pcall.fetch msg).get!.2 < n.ledger.low) := by
        rintro ⟨h, -⟩; simp_all
      rw [kept_ite_f _ _ hf', kept_ite_t _ _ ⟨hv, Nat.lt_of_lt_of_le hb hbl, by rw
                                                                             [hv1]; exact hl,
        by rw [hv1]; exact hlh, by rw [hv2]; exact hb, by rw [hv2]; exact hbl⟩,
                                                                             hv1]
    · rw [kept_ite_t _ _
          (by simp only [hf, Option.isSome_some, Option.get!_some]; exact
               ⟨trivial, hl, hs⟩)]
      simp [hf]
  | _ => exact h2.elim

theorem dueBound_no_tick {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with
      | .local_ _ _ l => (match l with | .timeout _ => True | _ => False)
      | .global _ => False)
    (h2 : match mtr.base with
      | .local_ _ ctx _ => AbstractCore.Clocked node ∨
          (ctx.behind = true ∧ node ≠ AbstractCore.initNode)
      | .global _ => False)
    (h3 : ¬ AbstractCore.TicksDue mst mtr node) :
    let n' := AbstractCore.nextNodeLocal pcall crypto codec mst mtr node
    let dur := mst.extra.params.duration
    match mtr.base with
    | .local_ dest _ _ =>
      n'.sent = node.sent ∧
      dueBoundOf (AbstractCore.nextClocks mst mtr) dest n'.sent
        dur mst.delay ≤ dueBoundOf mst.extra.clocks dest node.sent dur mst.delay
    | .global _ => True := by
  obtain ⟨base, ab⟩ := mtr
  cases base with
  | global g => exact h1.elim
  | local_ d ctx l =>
  cases l with
  | timeout lt =>
    simp only at h2
    simp only [AbstractCore.TicksDue, h2, true_and, not_and, not_lt]
        at h3
    intro n' dur
    by_cases hlt : lt > mst.time
    · have hn : n' = node := by
        simp only [n', AbstractCore.nextNodeLocal, hlt,
            or_true, ↓reduceIte]
      have hc : AbstractCore.nextClocks (Nonce := Nonce) mst
          ⟨.local_ d ctx (.timeout lt), ab⟩ = mst.extra.clocks := by
        simp only [AbstractCore.nextClocks]
        rw [kept_ite_f _ _ (fun hh => absurd hh.1 (Nat.not_le.mpr hlt))]
      simp only [hn, hc, le_refl, and_self]
    · have hle := h3 (Nat.le_of_not_lt hlt)
      have hn : n'.sent = node.sent := by
        simp only [n', AbstractCore.nextNodeLocal, hlt, or_false, h2,
          not_true_eq_false, ↓reduceIte]
        exact kept_ite_f _ _
            (by simp only [decide_eq_true_eq]; exact Nat.not_lt.mpr hle)
      refine ⟨hn, ?_⟩
      rw [hn]
      have hmax : lt ≤ (if lt > node.time then lt else node.time) := by
        split
        · exact le_refl _
        · rename_i hh; exact Nat.le_of_not_lt hh
      have hlt2 : lt ≤ node.sent + dur := le_trans hmax hle
      simp only [dueBoundOf, AbstractCore.nextClocks]
      unfold Time at *
      split
      next hcnd =>
        simp only [Dafny.Map.mem_insert, true_or, ↓reduceIte, Dafny.Map.get!,
          Dafny.Map.get?_insert, Option.get!_some]
        split_ifs <;> omega
      · exact le_refl _
  | _ => exact h1.elim

theorem mc_vote_due {P2 Nonce : Type} (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node) (k : NodeID × NodeID × SeqNum)
    (h1 : match mtr.base with
      | .local_ dest _ _ => dest < mst.nodes.length ∧
          mst.nodes[dest]! = some node
      | .global _ => False)
    (h2 : AbstractCore.TicksDue mst mtr node)
    (h3 :
      (match mtr.base with | .local_ dest _ _ => k.1 =
                            dest | .global _ => False) ∧
      k.2.2 ∈ node.snaps ∧ node.ledger.low < k.2.2 ∧ k.2.2 ≤ node.ledger.exec) :
    AbstractCore.SendsVote mst mtr k := by
  obtain ⟨base, ab⟩ := mtr
  cases base with
  | global g => exact h1.elim
  | local_ d ctx l =>
  simp only at h1 h3
  simp only [AbstractCore.SendsVote, h1.2, Option.get!_some]
  exact ⟨h3.1, Or.inr ⟨h2, h3.2⟩⟩

theorem mc_fetch_due {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2)
    (crypto : Cryptosystem Nonce) (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node) (k : NodeID × NodeID × SeqNum)
    (h1 : match mtr.base with
      | .local_ dest _ _ => dest < mst.nodes.length ∧
          mst.nodes[dest]! = some node
      | .global _ => False)
    (h2 : AbstractCore.TicksDue mst mtr node)
    (h3 : match mtr.base with
      | .local_ _ ctx _ => ctx.behind = true ∨ node.held.size > 0
      | .global _ => False)
    (h4 : match mtr.base with
      | .local_ dest ctx _ => k.1 = dest ∧ k.2.2 = ctx.base
      | .global _ => False) :
    AbstractCore.SendsFetch pcall crypto mst mtr k := by
  obtain ⟨base, ab⟩ := mtr
  cases base with
  | global g => exact h1.elim
  | local_ d ctx l =>
  simp only at h1 h3 h4
  simp only [AbstractCore.SendsFetch, h1.2, Option.get!_some]
  exact ⟨h4.1, h4.2, Or.inl ⟨h2, h3⟩⟩

end CoreKept
