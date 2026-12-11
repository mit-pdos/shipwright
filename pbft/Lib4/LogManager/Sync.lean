import Lib4.LogManager.Fetch

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace LMSync

open AbstractLogManager LMFetch

variable {Private Nonce : Type}

theorem boundary_gt (exec period : SeqNum) (budget : Nat) :
    ExecutionLedger.boundary exec period budget > exec := by
  unfold ExecutionLedger.boundary
  split
  · lmfomega
  · have := Nat.mod_lt exec (Nat.pos_of_ne_zero ‹_›)
    lmfomega

theorem execute_facts (wf : Runtime.Message → Bool) (size : NodeID)
    (l : ExecutionLedger.Ledger) (budget : Nat) (stop : SeqNum) :
    (ExecutionLedger.execute wf size l budget stop).1.log = l.log ∧
    (ExecutionLedger.execute wf size l budget stop).1.low = l.low ∧
    (ExecutionLedger.execute wf size l budget stop).1.exec ≥ l.exec ∧
    (budget > 0 → l.exec ∈ l.log → l.exec < stop →
      (ExecutionLedger.execute wf size l budget stop).1.exec > l.exec) := by
  induction budget generalizing l with
  | zero =>
    rw [ExecutionLedger.execute]
    simp
  | succ b ih =>
    rw [ExecutionLedger.execute]
    by_cases hx : l.exec ∈ l.log ∧ ¬ l.exec ≥ stop
    · have hc : ¬ (b + 1 = 0 ∨ l.exec ∉ l.log ∨ l.exec ≥ stop) := by simp [hx]
      rw [dite_eq_right hc]
      have e := ExecutionLedger.executeOne_fields wf size l
      have h2 := ih (ExecutionLedger.executeOne wf size l).1
      simp only [Nat.add_sub_cancel] at h2 ⊢
      generalize ExecutionLedger.executeOne wf size l = e1 at e h2
      obtain ⟨l1, cs1, ks1⟩ := e1
      simp only at e h2 ⊢
      generalize ExecutionLedger.execute wf size l1 b stop = e2 at h2
      obtain ⟨l2, cs2, ks2⟩ := e2
      simp only at h2 ⊢
      obtain ⟨a, c, d, -⟩ := h2
      refine ⟨a.trans e.1, c.trans e.2.2.2.2, ?_, fun _ _ _ => ?_⟩ <;> lmfomega
    · have hc : b + 1 = 0 ∨ l.exec ∉ l.log ∨ l.exec ≥ stop := by
        by_cases h : l.exec ∈ l.log <;> simp_all
      rw [dite_eq_left hc]
      exact ⟨rfl, rfl, le_refl _, fun _ h1 h2 => absurd ⟨h1, Nat.not_le.mpr h2⟩ hx⟩

theorem record_facts (l : ExecutionLedger.Ledger) (d : ExecutionLedger.Decision) :
    (∀ m, m ∈ l.log → m ∈ (ExecutionLedger.record l d).log) ∧
    (ExecutionLedger.record l d).low = l.low ∧
    (ExecutionLedger.record l d).exec = l.exec ∧
    (∀ m v, d = some (m, v) → m ≥ l.low → m ∉ l.log →
      m ∈ (ExecutionLedger.record l d).log) := by
  unfold ExecutionLedger.record
  split
  next hc =>
    refine ⟨fun m hm => ?_, rfl, rfl, fun m v hd _ _ => ?_⟩
    · simp [Dafny.Map.mem_insert, hm]
    · subst hd; simp [Dafny.Map.mem_insert]
  next hc =>
    refine ⟨fun m hm => hm, rfl, rfl, fun m v hd hlo hn => ?_⟩
    exfalso
    apply hc
    subst hd
    have : l.log.contains m = false := by
      cases h : l.log.contains m
      · rfl
      · exact absurd ((Dafny.Map.mem_iff_contains _ _).2 h) hn
    simp [this, hlo]

theorem step_facts (wf : Runtime.Message → Bool) (size : NodeID) (period : SeqNum)
    (l : ExecutionLedger.Ledger) (d : ExecutionLedger.Decision) (run : Bool) :
    (∀ m, m ∈ l.log → m ∈ (ExecutionLedger.step wf size period l d run).1.log) ∧
    (ExecutionLedger.step wf size period l d run).1.low = l.low ∧
    (ExecutionLedger.step wf size period l d run).1.exec ≥ l.exec ∧
    (run = true → l.exec ∈ (ExecutionLedger.record l d).log →
      (ExecutionLedger.step wf size period l d run).1.exec > l.exec) := by
  obtain ⟨r1, r2, r3, -⟩ := record_facts l d
  unfold ExecutionLedger.step
  cases run with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨r1, r2, le_of_eq r3.symm, fun h => absurd h (by simp)⟩
  | true =>
    simp only [↓reduceIte, ExecutionLedger.run]
    generalize ExecutionLedger.record l d = L at r1 r2 r3 ⊢
    obtain ⟨e1, e2, e3, e4⟩ := execute_facts wf size L L.log.size
      (ExecutionLedger.boundary L.exec period L.log.size)
    refine ⟨fun m hm => by rw [e1]; exact r1 m hm, e2.trans r2, by rw [← r3]; exact e3,
      fun _ hin => ?_⟩
    have hin' : L.exec ∈ L.log := r3 ▸ hin
    have hpos : L.log.size > 0 := by
      rw [Dafny.Map.size_eq_card_keys]
      exact Finset.card_pos.2 ⟨_, by rw [Dafny.Map.mem_keys]; exact hin'⟩
    have := e4 hpos hin' (boundary_gt L.exec period L.log.size)
    rw [← r3]; exact this

theorem install_facts (l : ExecutionLedger.Ledger) (h : SeqNum)
    (c : List ProtocolDefinitions.Counter) (hh : h > l.low) :
    (ExecutionLedger.install l h c).low = h ∧
    (ExecutionLedger.install l h c).exec ≥ l.exec ∧
    (ExecutionLedger.install l h c).exec ≥ h ∧
    (∀ m, m ∈ l.log → m ≥ h → m ∈ (ExecutionLedger.install l h c).log) := by
  unfold ExecutionLedger.install ExecutionLedger.compact
  by_cases h1 : h > l.exec
  · rw [ite_eq_left h1]
    have h2 : h > ({ l with exec := h, cnts := ExecutionLedger.ofCounters c } :
        ExecutionLedger.Ledger).low := hh
    rw [ite_eq_left h2]
    refine ⟨rfl, le_of_lt h1, le_refl _, fun m hm hge => ?_⟩
    simp only [Dafny.Map.mem_filter, decide_eq_true_eq]
    exact ⟨hm, hge⟩
  · rw [ite_eq_right h1, ite_eq_left hh]
    refine ⟨rfl, le_refl _, Nat.le_of_not_lt h1, fun m hm hge => ?_⟩
    simp only [Dafny.Map.mem_filter, decide_eq_true_eq]
    exact ⟨hm, hge⟩

noncomputable def stabLedger (pcall : PrivateCall Private) (priv : Private)
    (l : ExecutionLedger.Ledger)
    (stable : Option (SeqNum × Runtime.Message × Runtime.Message)) : ExecutionLedger.Ledger :=
  match stable with
  | some sv =>
    if sv.1 > l.low ∧ pcall.ckcheck priv sv.1 sv.2.1 = some sv.2.2 then
      ExecutionLedger.install l sv.1 (CheckpointCodec.decodeState sv.2.2).cnts
    else l
  | none => l

theorem stabilize_ledger (pcall : PrivateCall Private) (priv : Private) (node : Node)
    (stable : Option (SeqNum × Runtime.Message × Runtime.Message)) :
    (stabilize pcall priv node stable).ledger = stabLedger pcall priv node.ledger stable := by
  unfold stabilize stabLedger
  rcases stable with _ | sv
  · rfl
  · simp only
    split_ifs <;> rfl

theorem stab_facts (pcall : PrivateCall Private) (priv : Private)
    (L : ExecutionLedger.Ledger)
    (stable : Option (SeqNum × Runtime.Message × Runtime.Message)) :
    (stabLedger pcall priv L stable).low ≥ L.low ∧
    (stabLedger pcall priv L stable).exec ≥ L.exec ∧
    (∀ m, m ∈ L.log → m ∉ (stabLedger pcall priv L stable).log →
      m < (stabLedger pcall priv L stable).low ∧ m < (stabLedger pcall priv L stable).exec) ∧
    (∀ sv, stable = some sv → sv.1 > L.low → pcall.ckcheck priv sv.1 sv.2.1 = some sv.2.2 →
      (stabLedger pcall priv L stable).exec ≥ sv.1) := by
  rcases stable with _ | sv
  · exact ⟨le_refl _, le_refl _, fun m hm hn => absurd hm hn, fun _ h => by cases h⟩
  · unfold stabLedger
    simp only
    by_cases hc : sv.1 > L.low ∧ pcall.ckcheck priv sv.1 sv.2.1 = some sv.2.2
    · rw [ite_eq_left hc]
      obtain ⟨i1, i2, i3, i4⟩ := install_facts L sv.1 (CheckpointCodec.decodeState sv.2.2).cnts hc.1
      refine ⟨by rw [i1]; exact le_of_lt hc.1, i2, fun m hm hn => ?_, fun sv' he _ _ => ?_⟩
      · have : m < sv.1 := by
          by_contra hge
          exact hn (i4 m hm (Nat.le_of_not_lt hge))
        rw [i1]
        exact ⟨this, lt_of_lt_of_le this i3⟩
      · cases he; exact i3
    · rw [ite_eq_right hc]
      refine ⟨le_refl _, le_refl _, fun m hm hn => absurd hm hn, fun sv' he h1 h2 => ?_⟩
      cases he
      exact absurd ⟨h1, h2⟩ hc

theorem snapshot_ledger (params : Parameters) (size : NodeID) (before : ExecutionLedger.Ledger)
    (node : Node) (tr : Transition Private Nonce) :
    (snapshot params size before node tr).ledger = node.ledger := by
  unfold snapshot
  split
  · split_ifs <;> rfl
  · rfl

theorem ledger_next (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (S : State Private) (T : Transition Private Nonce)
    (i : NodeID) (n : Node) :
    (nextNode pcall crypto codec S T i n).ledger = n.ledger ∨
    (∃ ctx l, T.base = .local_ i ctx l ∧ ¬ IsTimeout l ∧
      (nextNode pcall crypto codec S T i n).ledger =
        stabLedger pcall S.extra.priv
          (ExecutionLedger.step ctx.wellformed S.extra.params.issuers S.extra.params.period
            n.ledger (ctx.record) (ctx.run)).1 (ctx.stable)) := by
  obtain ⟨base, abs⟩ := T
  cases base with
  | global g => left; rfl
  | local_ d ctx l =>
    by_cases hi : i = d
    · subst hi
      cases l with
      | timeout t =>
        left
        simp only [nextNode, ↓reduceIte, nextNodeLocal]
        split_ifs <;> rfl
      | interrupt =>
        right
        refine ⟨ctx, .interrupt, rfl, id, ?_⟩
        simp only [nextNode, ↓reduceIte, nextNodeLocal]
        rw [stabilize_ledger, snapshot_ledger]
      | message a b m s =>
        right
        refine ⟨ctx, .message a b m s, rfl, id, ?_⟩
        simp only [nextNode, ↓reduceIte, nextNodeLocal]
        rw [stabilize_ledger, snapshot_ledger]
    · left
      simp only [nextNode, hi, ↓reduceIte]

theorem honest_next (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (S : State Private) (T : Transition Private Nonce)
    (i : NodeID) (n : Node) (h : HonestNode S.nodes i n) :
    HonestNode (nextS pcall crypto codec S T).nodes i (nextNode pcall crypto codec S T i n) := by
  obtain ⟨base, abs⟩ := T
  cases base with
  | global g =>
    simp only [nextS, ProofBuilder.next]
    split_ifs
    · exact h
    · cases g <;> exact h
  | local_ d ctx l =>
    exact (next_local pcall crypto codec S d ctx l abs).2.2.2.2 i n h

theorem exec_next (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (S : State Private) (T : Transition Private Nonce)
    (i : NodeID) (n : Node) :
    (nextNode pcall crypto codec S T i n).ledger.exec ≥ n.ledger.exec := by
  rcases ledger_next pcall crypto codec S T i n with h | ⟨ctx, l, -, -, h⟩
  · rw [h]
  · rw [h]
    exact le_trans (step_facts _ _ _ _ _ _).2.2.1 (stab_facts _ _ _ _).2.1

theorem hasSlot_next (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (S : State Private) (T : Transition Private Nonce)
    (i : NodeID) (n : Node) (m : SeqNum) (hs : HasSlotL n m) :
    HasSlotL (nextNode pcall crypto codec S T i n) m := by
  unfold HasSlotL at hs ⊢
  rcases ledger_next pcall crypto codec S T i n with h | ⟨ctx, l, -, -, h⟩
  · rw [h]; exact hs
  · rw [h]
    obtain ⟨k1, k2, -, -⟩ := step_facts ctx.wellformed S.extra.params.issuers
      S.extra.params.period n.ledger (ctx.record) (ctx.run)
    obtain ⟨g1, -, g3, -⟩ := stab_facts pcall S.extra.priv _ (ctx.stable)
    rcases hs with hm | hm
    · have hm' := k1 m hm
      by_cases hk : m ∈ (stabLedger pcall S.extra.priv
          (ExecutionLedger.step ctx.wellformed S.extra.params.issuers S.extra.params.period
            n.ledger (ctx.record) (ctx.run)).1 (ctx.stable)).log
      · exact Or.inl hk
      · exact Or.inr (g3 m hm' hk).1
    · right
      rw [← k2] at hm
      exact lt_of_lt_of_le hm g1

theorem log_next (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (S : State Private) (T : Transition Private Nonce)
    (i : NodeID) (n : Node) (m : SeqNum) (hm : m ∈ n.ledger.log)
    (hn : m ∉ (nextNode pcall crypto codec S T i n).ledger.log) :
    m < (nextNode pcall crypto codec S T i n).ledger.exec := by
  rcases ledger_next pcall crypto codec S T i n with h | ⟨ctx, l, -, -, h⟩
  · rw [h] at hn; exact absurd hm hn
  · rw [h] at hn ⊢
    exact ((stab_facts _ _ _ _).2.2.1 m ((step_facts _ _ _ _ _ _).1 m hm) hn).2

theorem run_next (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (S : State Private) (T : Transition Private Nonce)
    (ctx : LogManagerAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (i : NodeID) (n : Node) (hb : T.base = .local_ i ctx l) (hl : ¬ IsTimeout l)
    (hrun : ctx.run = true)
    (hin : n.ledger.exec ∈ (ExecutionLedger.record n.ledger (ctx.record)).log) :
    (nextNode pcall crypto codec S T i n).ledger.exec > n.ledger.exec := by
  obtain ⟨base, abs⟩ := T
  simp only at hb
  subst hb
  have key : (stabLedger pcall S.extra.priv
      (ExecutionLedger.step ctx.wellformed S.extra.params.issuers S.extra.params.period
        n.ledger (ctx.record) (ctx.run)).1 (ctx.stable)).exec > n.ledger.exec :=
    lt_of_lt_of_le ((step_facts _ _ _ _ _ _).2.2.2 hrun hin) (stab_facts _ _ _ _).2.1
  cases l with
  | timeout t => exact absurd trivial hl
  | interrupt =>
    simp only [nextNode, ↓reduceIte, nextNodeLocal]
    rw [stabilize_ledger, snapshot_ledger]
    exact key
  | message a b m s =>
    simp only [nextNode, ↓reduceIte, nextNodeLocal]
    rw [stabilize_ledger, snapshot_ledger]
    exact key

theorem stable_next (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (S : State Private) (T : Transition Private Nonce)
    (ctx : LogManagerAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (i : NodeID) (n : Node) (hb : T.base = .local_ i ctx l) (hl : ¬ IsTimeout l)
    (sv : SeqNum × Runtime.Message × Runtime.Message) (hsv : ctx.stable = some sv)
    (hgt : sv.1 > n.ledger.low)
    (hck : pcall.ckcheck S.extra.priv sv.1 sv.2.1 = some sv.2.2) :
    (nextNode pcall crypto codec S T i n).ledger.exec ≥ sv.1 := by
  obtain ⟨base, abs⟩ := T
  simp only at hb
  subst hb
  have key : (stabLedger pcall S.extra.priv
      (ExecutionLedger.step ctx.wellformed S.extra.params.issuers S.extra.params.period
        n.ledger (ctx.record) (ctx.run)).1 (ctx.stable)).exec ≥ sv.1 := by
    apply (stab_facts _ _ _ _).2.2.2 sv hsv _ hck
    rw [(step_facts _ _ _ _ _ _).2.1]; exact hgt
  cases l with
  | timeout t => exact absurd trivial hl
  | interrupt =>
    simp only [nextNode, ↓reduceIte, nextNodeLocal]
    rw [stabilize_ledger, snapshot_ledger]
    exact key
  | message a b m s =>
    simp only [nextNode, ↓reduceIte, nextNodeLocal]
    rw [stabilize_ledger, snapshot_ledger]
    exact key

theorem holder_spec (S : State Private) (m : SeqNum) (h : RecordedL S m) :
    ∃ n, HonestNode S.nodes (holderL S m) n ∧ HasSlotL n m := by
  unfold holderL
  rw [dite_eq_left h]
  exact Nat.find_spec h

theorem holder_le (S : State Private) (m : SeqNum) (i : NodeID) (n : Node)
    (hi : HonestNode S.nodes i n) (hs : HasSlotL n m) : holderL S m ≤ i := by
  unfold holderL
  rw [dite_eq_left ⟨i, n, hi, hs⟩]
  exact Nat.find_min' _ ⟨n, hi, hs⟩

theorem holder_next (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (S S' : State Private) (T : Transition Private Nonce)
    (m : SeqNum) (hS : S'.nodes = (nextS pcall crypto codec S T).nodes) (h : RecordedL S m) :
    RecordedL S' m ∧ holderL S' m ≤ holderL S m := by
  obtain ⟨n, hn, hs⟩ := holder_spec S m h
  have hn' := honest_next pcall crypto codec S T (holderL S m) n hn
  rw [← hS] at hn'
  have hs' := hasSlot_next pcall crypto codec S T (holderL S m) n m hs
  exact ⟨⟨_, _, hn', hs'⟩, holder_le S' m _ _ hn' hs'⟩

end LMSync

namespace LogManagerRemoveNetwork

open LMFetch LMSync

theorem hbMeasure_head (codec : Codec.Bytes Message) (st : LogManagerNetwork.State)
    (h : NodeID) : (hbMeasure codec st h).1.1 ≤ 3 := by
  unfold hbMeasure
  dsimp only
  split_ifs <;> first
    | (simp; done)
    | (unfold timerMeasure CoreTimer.measure; dsimp only; split_ifs <;> simp)

theorem fetchMeasure_head (S : AbstractLogManager.State Private) (a h : NodeID) (n : SeqNum) :
    (fetchMeasure S a h n).1.1 ≤ 7 := by
  unfold fetchMeasure fkey
  split_ifs <;> (try split) <;> (try split) <;> simp

theorem sync_task {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message) (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (tr : LogManagerNetwork.Transition Nonce)
    (x : NodeID) (num : SeqNum) (hc : Codec.Invertible codec)
    (hinv : InvarHelper crypto addr codec cparams st)
    (h1 : ParamsFull cparams)
    (hD : ProofBuilder.Params.DirectoryAt CoreAPI.Parameters.dir
      (crypto.directory addr) cparams)
    (hen : AbstractLogManager.SyncEnabled (privateCall crypto codec)
      (aState crypto codec cparams st) (aTrans crypto addr codec cparams st tr) x num)
    (hnf : ¬ AbstractLogManager.SyncFair (privateCall crypto codec) crypto codec x num
      (aState crypto codec cparams st) (aTrans crypto addr codec cparams st tr)) :
    let st' := nextSt crypto addr codec st tr
    let (amu, ctask) := measure_ crypto codec cparams (.syncF x num) st
    let (amu', ctask') := measure_ crypto codec cparams (.syncF x num) st'
    Orders.NatNat amu' amu ∨
      (¬ SimpleNetwork.Fair ctask st tr ∧ amu = amu' ∧ ctask = ctask') := by
  intro st'
  simp only [st', measure_]
  clear st'
  have hAeq : ∀ s, ProofBuilder.interpretStateExtra codec cparams (interpretExtra crypto)
      (interpretNode crypto) s = aState crypto codec cparams s := fun _ => rfl
  rw [hAeq, hAeq]
  set A := aState crypto codec cparams st with hAdef
  set A' := aState crypto codec cparams (nextSt crypto addr codec st tr) with hA'def
  set R := aTrans crypto addr codec cparams st tr with hRdef
  set pc := privateCall crypto codec with hpc
  have hN : A'.nodes = (nextS pc crypto codec A R).nodes :=
    nodes_next crypto (addr := addr) codec cparams st tr hinv
  obtain ⟨xn, hxn, haw, hexe, hrec, hstab, hf, hctx⟩ := hen
  have hle : ¬ num < (AbstractLogManager.nextNode pc crypto codec A R x xn).ledger.exec := by
    intro h; apply hnf; intro _; rw [get!_of_honest hxn]; exact h
  have hxn' : HonestNode A'.nodes x (AbstractLogManager.nextNode pc crypto codec A R x xn) := by
    rw [hN]; exact honest_next pc crypto codec A R x xn hxn
  have hge := exec_next pc crypto codec A R x xn
  have hck : xn.ledger.low ≤ xn.ledger.exec ∧ (∀ n, n ∈ xn.snaps → n ≤ xn.ledger.exec) := by
    obtain ⟨hl, hs, rfl⟩ := honestNode_iff_get!.1 hxn
    have hA := a_nodeAt (crypto := crypto) codec cparams st x
    rw [hA.1] at hl
    have hs' : st.nodes[x]!.isSome = true := by rw [← hA.2.1 hl]; exact hs
    have hck := (hinv.nodes x ⟨hl, hs'⟩).ck
    rw [hA.2.2 ⟨hl, hs'⟩]
    exact ⟨hck.low_le, fun n hn => (hck.snaps n hn).2.1⟩
  simp only [syncMeasure, get!_of_honest hxn, get!_of_honest hxn']
  by_cases hin : num ∈ xn.ledger.log
  ·
    have hin' : num ∈ (AbstractLogManager.nextNode pc crypto codec A R x xn).ledger.log := by
      by_contra hn
      have := log_next pc crypto codec A R x xn num hin hn
      exact hle this
    rw [ite_eq_left hin, ite_eq_left hin']
    have hHE : AbstractLogManager.HeartbeatEnabled A R x := by
      refine ⟨xn, hxn, haw, ?_, hstab⟩
      rcases hb : R.base with g | ⟨d, ctx, l⟩
      · trivial
      · rw [hb] at hctx
        intro hd; exact (hctx hd).1
    have hHF : ¬ AbstractLogManager.HeartbeatFair pc crypto x A R := by
      intro hF
      have hF' := hF hHE
      rcases hb : R.base with g | ⟨d, ctx, l⟩
      · rw [hb] at hF'; exact (hF' : False).elim
      · rw [hb] at hF' hctx
        cases l with
        | message a b m s =>
          simp only [EnumeratedNetwork.transitionEvent] at hF'
          obtain ⟨hd, -⟩ := hF'
          obtain ⟨-, -, hrun, -, -⟩ := hctx hd
          rw [hd] at hb
          apply hle
          have := run_next pc crypto codec A R ctx _ x xn hb (by simp [IsTimeout]) hrun
            (by rw [hexe]; exact (record_facts xn.ledger (ctx.record)).1 _ hin)
          lmfomega
        | timeout t => simp [EnumeratedNetwork.transitionEvent] at hF'
        | interrupt => simp [EnumeratedNetwork.transitionEvent] at hF'
    exact hb_task crypto (addr := addr) codec cparams st tr x hc hinv hHE hHF
  · rw [ite_eq_right hin]
    obtain ⟨Hn, hHn, hHs⟩ := LMSync.holder_spec A num hrec
    obtain ⟨-, hmono⟩ := holder_next pc crypto codec A A' R num hN hrec
    by_cases hin' : num ∈ (AbstractLogManager.nextNode pc crypto codec A R x xn).ledger.log
    ·
      rw [ite_eq_left hin']
      have h3 := hbMeasure_head codec (nextSt crypto addr codec st tr) x
      exact Or.inl (Or.inl (by dsimp only; lmfomega))
    rw [ite_eq_right hin']
    rcases Nat.lt_or_eq_of_le hmono with hlt | heq
    ·
      have h3 := fetchMeasure_head A' x (AbstractLogManager.holderL A' num) num
      exact Or.inl (Or.inl (by dsimp only; lmfomega))
    rw [heq]
    have hFE : AbstractLogManager.FetchEnabled A R x (AbstractLogManager.holderL A num) num := by
      refine ⟨xn, Hn, hxn, hHn, ?_, ?_, hstab⟩
      · rcases hHs with hl | hl
        · rcases hf _ Hn hHn hl with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl hl)
      · rcases hb : R.base with g | ⟨d, ctx, l⟩
        · trivial
        · rw [hb] at hctx
          intro hd
          obtain ⟨hho, hba, -⟩ := hctx hd
          exact ⟨hba, ⟨haw, Or.inl hho⟩, Or.inr hho⟩
    have hFF : ¬ AbstractLogManager.FetchFair pc crypto x (AbstractLogManager.holderL A num) num A R := by
      intro hF
      have hF' := hF hFE
      rcases hb : R.base with g | ⟨d, ctx, l⟩
      · rw [hb] at hF'; exact (hF' : False).elim
      · rw [hb] at hF' hctx
        cases l with
        | message a b m s =>
          obtain ⟨hd, hrest⟩ := hF'
          obtain ⟨-, -, hrun, hdec, hstb⟩ := hctx hd
          rw [hd] at hb
          rw [get!_of_honest hHn, get!_of_honest hxn] at hrest
          simp only [EnumeratedNetwork.transitionEvent] at hrest
          apply hle
          split_ifs at hrest with hlo
          · obtain ⟨hs1, hs2, hdel⟩ := hrest
            obtain ⟨sv, hsv⟩ := Option.isSome_iff_exists.1 hs1
            rw [hsv] at hs2 hdel
            simp only [Option.get!_some] at hs2 hdel
            have hU : AbstractLogManager.StableUsable pc A.extra.priv xn sv := by
              obtain ⟨v, hv, hor⟩ := hdel
              refine ⟨v, hv, ?_⟩
              rcases hor with h | ⟨-, h | h⟩
              · exact Or.inl h
              · exfalso; lmfomega
              · exfalso; have := hck.2 _ h; lmfomega
            obtain ⟨sv', hsv', hge', hck'⟩ := hstb sv hsv (by lmfomega) hU
            have := stable_next pc crypto codec A R ctx _ x xn hb (by simp [IsTimeout]) sv'
              hsv' (by lmfomega) hck'
            lmfomega
          · obtain ⟨hfet, hdc⟩ := hrest
            have hr := hdec _ Hn hHn hfet hdc
            obtain ⟨v, hv⟩ : ∃ v, ctx.record = some (num, v) := by
              revert hr
              cases ctx.record with
              | none => intro hr; cases hr
              | some p =>
                intro hr
                simp only [Option.map_some, Option.some.injEq] at hr
                exact ⟨p.2, by rw [← hr]⟩
            have hrin := (record_facts xn.ledger (ctx.record)).2.2.2 num v hv
              (by lmfomega) hin
            have := run_next pc crypto codec A R ctx _ x xn hb (by simp [IsTimeout]) hrun
              (by rw [hexe]; exact hrin)
            lmfomega
        | timeout t => exact (hF' : False).elim
        | interrupt => exact (hF' : False).elim
    have hT := fetch_task crypto (addr := addr) codec cparams st tr x (AbstractLogManager.holderL A num) num hc hinv h1
      hD hFE hFF
    dsimp only at hT
    simp only [← hAdef, ← hA'def] at hT
    revert hT
    generalize fetchMeasure A x (AbstractLogManager.holderL A num) num = a
    generalize fetchMeasure A' x (AbstractLogManager.holderL A num) num = a'
    obtain ⟨⟨p, c⟩, t⟩ := a
    obtain ⟨⟨p', c'⟩, t'⟩ := a'
    intro hT
    simp only at hT ⊢
    rcases hT with h | ⟨h2, h3, h4⟩
    · left
      rcases h with h | ⟨h5, h6⟩
      · exact Or.inl (by lmfomega)
      · exact Or.inr ⟨by lmfomega, h6⟩
    · right
      simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      exact ⟨h2, rfl, h4⟩

theorem task_ok {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message) (cparams : List (Option CoreAPI.Parameters))
    (h1 : ParamsFull cparams)
    (hD : ProofBuilder.Params.DirectoryAt CoreAPI.Parameters.dir
      (crypto.directory addr) cparams)
    (task : AbstractLogManager.Task) (st : LogManagerNetwork.State)
    (tr : LogManagerNetwork.Transition Nonce) (hc : Codec.Invertible codec) :
    ProofBuilder.ReducedConditionsTaskAt crypto addr codec cparams
      Orders.NatNat (interpretExtra crypto) (interpretNode crypto)
      (fun _ => interpretTransition crypto addr) measure_ (Invar crypto addr)
      LogManagerImplementation.program
      (AbstractLogManager.Fair (privateCall crypto codec) crypto codec)
      (fun _ _ => True) task st tr := by
  simp only [ProofBuilder.ReducedConditionsTaskAt]
  intro ⟨hinv, _⟩
  by_cases hf : AbstractLogManager.Fair (privateCall crypto codec) crypto codec task
      (aState crypto codec cparams st) (aTrans crypto addr codec cparams st tr)
  · left; exact hf
  right
  cases task with
  | syncF x num =>
    have hen : AbstractLogManager.SyncEnabled (privateCall crypto codec)
        (aState crypto codec cparams st) (aTrans crypto addr codec cparams st tr) x num := by
      by_contra hn; exact hf (fun h' => absurd h' hn)
    exact sync_task crypto (addr := addr) codec cparams st tr x num hc hinv h1 hD hen hf
  | heartbeatF h =>
    have hen : AbstractLogManager.HeartbeatEnabled (aState crypto codec cparams st)
        (aTrans crypto addr codec cparams st tr) h := by
      by_contra hn; exact hf (fun h' => absurd h' hn)
    have := hb_task crypto (addr := addr) codec cparams st tr h hc hinv hen hf
    simp only [measure_]
    exact this

end LogManagerRemoveNetwork
