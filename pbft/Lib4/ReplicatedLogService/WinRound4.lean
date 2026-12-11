import Lib4.ReplicatedLogService.Invar

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum ValueCertificate Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical
open CoreStep
open CoreWindow (dueBoundOf)
open CoreKept

namespace ReplicatedLogServiceRestriction

theorem max2_core (a b : Nat) : max2 a b = CoreSH.max2 a b := rfl
theorem min2_core (a b : Nat) : min2 a b = CoreSH.min2 a b := rfl
theorem gMin_core (xs : Finset Nat) : gMin xs = CoreSH.gMin xs := rfl
theorem cands_core {P1 P2 P4 : Type} (st : State P1 P2 P4) (th : Nat) :
    cands st th = CoreSH.cands (lsView st) th := rfl
theorem AnsAny_core {P1 P2 P4 : Type} (st : State P1 P2 P4) (th : Nat) :
    AnsAny st th = CoreSH.AnsAny (lsView st) (gLeader st) th := rfl
theorem ans_core {P1 P2 P4 : Type} (st : State P1 P2 P4) (th : Nat) :
    ans st th = CoreSH.ans (lsView st) (gLeader st) th := rfl
theorem ts_core {P1 P2 P4 : Type} (st : State P1 P2 P4) (src h : NodeID) :
    ts st src h = CoreSH.ts (lsView st) (gLeader st) (gn st src) h := rfl
theorem vh_core {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4) (h : NodeID) :
    vh pcall0 codec st h =
      CoreSH.vh (lsView st) (gLeader st) (DecOk pcall0 codec st) h := rfl
theorem trvb_core {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4) :
    trvb pcall0 codec st =
      CoreSH.trvb (lsView st) (gLeader st) (DecOk pcall0 codec st) := rfl
theorem tbmax_core {P1 P2 P4 : Type} (st : State P1 P2 P4) :
    tbmax st = CoreSH.tbmax (lsView st) := rfl
theorem tsh_core {P1 P2 P4 : Type} (st : State P1 P2 P4) (src : NodeID)
    (th : Nat) :
    tsh st src th = CoreSH.tsh (lsView st) (gLeader st) (gn st src) th := rfl

theorem fetch_kept {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (k : NodeID × NodeID × SeqNum)
    (h1 : match mtr.base with
      | .local_ dest _ _ => dest < mst.nodes.length ∧
          mst.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : k.2.1 < mst.nodes.length ∧ mst.nodes[k.2.1]!.isSome = true)
    (h3 : ¬ (match mtr.base, EnumeratedNetwork.transitionEvent crypto mtr.base with
      | .local_ dest _ _, .message msg _ => dest = k.2.1 ∧
          pcall.fetch msg = some (k.1, k.2.2)
      | _, _ => False)) :
    let m := mst.extra.fetchreach
    let m' := AbstractCore.nextFetchreach pcall crypto codec mst mtr
    (Dafny.IMap.Mem m k → Dafny.IMap.Mem m' k ∧ (m' k).get! ≤ (m k).get!) ∧
    (Dafny.IMap.Mem m' k ∧ ¬ Dafny.IMap.Mem m k →
        (m' k).get! = mst.time + mst.delay) ∧
    (mst.stable = true ∧ AbstractCore.SendsFetch pcall crypto mst mtr k →
        Dafny.IMap.Mem m' k ∧ (m' k).get! ≤ mst.time + mst.delay) :=
  CoreWindow.hb_fetch_kept pcall crypto codec mst mtr k h2 h3

theorem gBase_lOk {P1 P2 P4 : Type} (st : State P1 P2 P4) (src at_ : NodeID)
    (h1 : GBase st src at_) : LOk st := by
  obtain ⟨_, _, h3, h4, _⟩ := h1
  exact ⟨h3, h4⟩

private theorem least_exists {α : Type} (p : α → Prop) (f : α → Nat)
    (h : ∃ a, p a) : ∃ v, (∃ a, p a ∧ f a = v) ∧ ∀ a, p a → v ≤ f a := by
  have hex : ∃ n, ∃ a, p a ∧ f a = n := by
    obtain ⟨a, ha⟩ := h; exact ⟨f a, a, ha, rfl⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, fun a ha => ?_⟩
  exact Nat.find_min' hex ⟨a, ha, rfl⟩

theorem ans_exists {P1 P2 P4 : Type} (st : State P1 P2 P4) (th x : Nat)
    (h1 : LOk st)
    (h2 : x ≥ th ∧ Dafny.IMap.Mem st.extra.first.second.first.stablereach
        (gLeader st, x)) : ∃ v : Nat, AnsIs st th v := by
  obtain ⟨v, ⟨y, hy, hv⟩, hmin⟩ := least_exists (fun y => y ≥ th ∧
    Dafny.IMap.Mem st.extra.first.second.first.stablereach (gLeader st, y))
    (fun y => (st.extra.first.second.first.stablereach (gLeader st, y)).get!) ⟨x, h2⟩
  exact ⟨v, ⟨y, hy.1, hy.2, hv⟩, hmin⟩

theorem ansH_exists {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (h : NodeID) (x : Nat) (h1 : LOk st)
    (h2 : x ≥ rLo st ∧ Dafny.IMap.Mem st.extra.first.second.first.stablereach
        (h, x)) : ∃ v : Nat, AnsHIs st h v := by
  exact CoreSH.ansH_exists (lsView st) (gLeader st) h x h2

theorem dAns_exists {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (h : NodeID) (s : Nat) (k : NodeID × SeqNum × Nat × ValueCertificate)
    (h1 : Dafny.IMap.Mem st.extra.first.second.first.decreach k ∧ k.1 = h ∧
        k.2.1 = s ∧ DecOk pcall0 codec st k) :
    ∃ v : Nat, DAnsIs pcall0 codec st h s v := by
  exact CoreSH.dAns_exists (lsView st) (DecOk pcall0 codec st) h s k h1

theorem dueBound_in {P1 P2 P4 : Type} (st : State P1 P2 P4) (x : NodeID)
    (h1 : GoodInvar st ∧ ClocksFresh st)
    (h2 : x < st.nodes.length ∧ st.nodes[x]!.isSome = true) :
    st.time ≤ dueBound st x + 1 ∧
    dueBound st x ≤ st.time + st.extra.first.second.second.params.duration +
      st.delay := by
  obtain ⟨⟨_, hn, hc, _⟩, hf⟩ := h1
  obtain ⟨hx, hxc⟩ := hf x h2
  exact CoreSH.dueBound_in (lsView st) x hx hxc (hc x hx) (hn x h2).2.1

theorem cop_in {P1 P2 P4 : Type} (st : State P1 P2 P4) (h : NodeID)
    (h1 : GoodInvar st ∧ ClocksFresh st ∧ TimeInvar st) (h2 : LOk st) :
    st.time ≤ cop st h ∧ cop st h ≤ st.time + cm st := by
  obtain ⟨hg, hf, ht⟩ := h1
  exact CoreSH.cop_in (lsView st) (gLeader st) h
    (dueBound_in st (gLeader st) ⟨hg, hf⟩ h2) (fun hm => ht.1 _ hm)

theorem vCop_in {P1 P2 P4 : Type} (st : State P1 P2 P4) (h : NodeID)
    (h1 : GoodInvar st ∧ ClocksFresh st ∧ TimeInvar st) (h2 : LOk st)
    (h3 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true) :
    st.time ≤ vCop st h ∧ vCop st h ≤ st.time + cm st := by
  obtain ⟨hg, hf, ht⟩ := h1
  exact CoreSH.vCop_in (lsView st) (gLeader st) h
    (dueBound_in st h ⟨hg, hf⟩ h3) (fun hm => ht.1 _ hm)

private theorem rfsh_facts {M P1 P2 P4 : Type} {wf : Runtime.Message → Bool}
    {pcall0 : PrePrivateCall M P1 P2 P4} {codec : Codec.Bytes (Message M)}
    {st : State P1 P2 P4} {src at_ : NodeID}
    (h : RoundFactsSH wf pcall0 codec st src at_) :
    GoodInvar st ∧ ClocksFresh st ∧ TimeInvar st ∧ NodesOk wf st ∧
      GBase st src at_ ∧ LOk st := by
  obtain ⟨hi, hb, hf⟩ := h
  obtain ⟨_, _, _, hn, _, _, _, _, _, _, _, _, _, _, hg, _, _, ht, -⟩ := hi
  exact ⟨hg, hf, ht, hn, hb, hb.2.2.1, hb.2.2.2.1⟩

theorem bounds_n {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (src : NodeID)
    (h : GoodInvar st ∧ ClocksFresh st ∧ TimeInvar st ∧ LOk st) :
    st.time ≤ gn st src ∧ gn st src ≤ st.time + gp st := by
  obtain ⟨hg, hf, ht, hl⟩ := h
  obtain ⟨-, -, hn⟩ := nodes_honest_m st
  have hmn := (hn _ hl).2.1
  obtain ⟨hc, hcf⟩ := hf _ hl
  have hN := CoreWindow.hbNextC_in (mSt st) (gLeader st) hc hcf (hg.2.2.1 _ hc)
    (by rw [hmn]; exact (hg.2.1 _ hl).2.1) (fun b hm => ht.2.1 _ hm)
  have he : hbNext st (gLeader st) = CoreWindow.hbNextC (mSt st) (gLeader st) := by
    unfold hbNext CoreWindow.hbNextC; rw [dueBound_core st _ hl]; rfl
  simp only [gn, gp, he]
  exact hN

private theorem l_exec_ge {P1 P2 P4 : Type} {wf : Runtime.Message → Bool}
    {st : State P1 P2 P4} (hn : NodesOk wf st) (hl : LOk st) :
    rLo st ≤ st.nodes[gLeader st]!.get!.first.second.first.ledger.exec :=
  ((hn (gLeader st) hl).1).2.2.2.1

theorem nextAskA_in {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (src at_ : NodeID)
    (h1 : RoundFactsSH wf pcall0 codec st src at_) : st.time ≤ nextAskA st src ∧
    nextAskA st src + 1 ≤ st.time + askmax st := by
  obtain ⟨hg, hf, hti, hn, hb, hl⟩ := rfsh_facts h1
  exact CoreSH.nextAskA_in (lsView st) (gLeader st) (gn st src) (l_exec_ge hn hl)
    (dueBound_in st (gLeader st) ⟨hg, hf⟩ hl) (bounds_n st src ⟨hg, hf, hti, hl⟩)

private theorem max2_eq (a b : Nat) : max2 a b = max a b := by
  simp only [max2]; split <;> omega

private theorem min2_eq (a b : Nat) : min2 a b = min a b := by
  simp only [min2]; split <;> omega

private theorem gMin_ge (xs : Finset Nat) (t : Nat) (hne : xs ≠ ∅)
    (h : ∀ y, y ∈ xs → t ≤ y) : t ≤ gMin xs :=
  h _ ((gMin_spec xs).2 hne).1

private theorem max_image_ge {α : Type} [DecidableEq α] (s : Finset α)
    (f : α → Nat) (t : Nat) :
    ∀ y, y ∈ s.image (fun a => max2 (f a) t) → t ≤ y := by
  intro y hy
  simp only [Finset.mem_image] at hy
  obtain ⟨a, -, rfl⟩ := hy
  simp only [max2]; split <;> omega

theorem askX_in {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (src at_ : NodeID) (h : NodeID)
    (h1 : RoundFactsSH wf pcall0 codec st src at_)
    (h2 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true) :
    st.time ≤ askX st src h ∧ askX st src h ≤ st.time + askmax st := by
  obtain ⟨hg, hf, ht, -, -, hl⟩ := rfsh_facts h1
  exact CoreSH.askX_in (lsView st) (gLeader st) (gn st src) h
    (cop_in st h ⟨hg, hf, ht⟩ hl) (nextAskA_in wf pcall0 codec st src at_ h1)

theorem ts_in {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (src at_ : NodeID) (h : NodeID)
    (h1 : RoundFactsSH wf pcall0 codec st src at_)
    (h2 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true) :
    st.time + st.delay + 1 ≤ ts st src h ∧
      ts st src h ≤ st.time + tshmax st := by
  obtain ⟨-, -, ht, -, -, -⟩ := rfsh_facts h1
  exact CoreSH.ts_in (lsView st) (gLeader st) (gn st src) h
    (askX_in wf pcall0 codec st src at_ h h1 h2)
    ((ht.2.2.2.2.2.2 h h2).1 (gLeader st))

theorem tsh_in {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (src at_ : NodeID) (th : Nat)
    (h1 : RoundFactsSH wf pcall0 codec st src at_) (h2 : cands st th ≠ ∅) :
    st.time ≤ tsh st src th ∧ tsh st src th ≤ st.time + tshmax st :=
  CoreSH.tsh_in (lsView st) (gLeader st) (gn st src) th
    (fun x hx => by
      simp only [CoreSH.cands, Finset.mem_filter, Finset.mem_range] at hx
      exact ts_in wf pcall0 codec st src at_ x h1 ⟨hx.1, hx.2.1⟩) h2

theorem cat_in {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (src at_ : NodeID) (h : NodeID)
    (h1 : RoundFactsSH wf pcall0 codec st src at_)
    (h2 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true) :
    st.time ≤ cat pcall0 codec st h ∧
      cat pcall0 codec st h ≤ st.time + cf2 st := by
  obtain ⟨hg, hf, ht, -, -, hl⟩ := rfsh_facts h1
  exact CoreSH.cat_in (lsView st) (gLeader st) (DecOk pcall0 codec st) h
    (cop_in st h ⟨hg, hf, ht⟩ hl) ((ht.2.2.2.2.2.2 (gLeader st) hl).1 h)

theorem vh_in {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (src at_ : NodeID) (h : NodeID)
    (h1 : RoundFactsSH wf pcall0 codec st src at_)
    (h2 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true) :
    vh pcall0 codec st h ≤ st.time + tbmax st ∧
    (h ∉ AbstractLogManager.votes st.nodes[gLeader st]!.get!.first.second.first
        (rb st) → st.time ≤ vh pcall0 codec st h) := by
  obtain ⟨hg, hf, ht, -, -, hl⟩ := rfsh_facts h1
  exact CoreSH.vh_in (lsView st) (gLeader st) (DecOk pcall0 codec st) h
    (vCop_in st h ⟨hg, hf, ht⟩ hl h2) (cat_in wf pcall0 codec st src at_ h h1 h2)

private theorem gMax_le (xs : Finset Nat) (b : Nat) (h : ∀ y, y ∈ xs → y ≤ b) :
    gMax xs ≤ b := by
  by_cases he : xs = ∅
  · rw [(gMax_spec xs).1 he]; omega
  · exact h _ ((gMax_spec xs).2 he).1

private theorem gMax_ge (xs : Finset Nat) (y : Nat) (h : y ∈ xs) :
    y ≤ gMax xs := by
  have he : xs ≠ ∅ := by rintro rfl; simp at h
  exact ((gMax_spec xs).2 he).2 y h

theorem trvb_in {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (src at_ : NodeID)
    (h1 : RoundFactsSH wf pcall0 codec st src at_) :
    trvb pcall0 codec st ≤ st.time + tbmax st ∧
    ((∃ h : NodeID, h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
        h ∉ AbstractLogManager.votes st.nodes[gLeader st]!.get!.first.second.first
        (rb st)) → st.time ≤ trvb pcall0 codec st) := by
  rw [trvb_core, tbmax_core]
  exact CoreSH.trvb_in (lsView st) (gLeader st) (DecOk pcall0 codec st)
    (fun x hx => by
      have := vh_in wf pcall0 codec st src at_ x h1 hx
      rw [vh_core, tbmax_core] at this
      exact this)

private theorem range_card (a b : Nat) :
    ((Finset.range b).filter (fun s => a ≤ s)).card = b - a := by
  induction b with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hn : a ≤ n
    · simp only [hn, ↓reduceIte]; rw
          [Finset.card_insert_of_notMem (by simp), ih]; omega
    · simp only [hn, ↓reduceIte]; rw [ih]; omega

theorem ta_in {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (src at_ : NodeID)
    (h1 : RoundFacts wf pcall0 codec st src at_) (h2 : maxLow st ≤ rLo st)
    (h3 : st.nodes[gLeader st]!.get!.first.second.first.ledger.exec < rb st) :
    st.time ≤ ta st src ∧ ta st src ≤ st.time + tamax st := by
  obtain ⟨h1, hw⟩ := h1
  obtain ⟨hg, hf, hti, hn, hb, hl⟩ := rfsh_facts h1
  have hN := bounds_n st src ⟨hg, hf, hti, hl⟩
  have hx := l_exec_ge hn hl
  have hnl := hn (gLeader st) hl
  have hdl : ∀ s, st.nodes[gLeader st]!.get!.first.second.first.ledger.exec ≤ s →
      s ∉ st.nodes[gLeader st]!.get!.first.second.first.ledger.log →
      Dafny.IMap.Mem st.extra.first.first.sent (s, maxEpoch st) →
      Dafny.IMap.Mem st.extra.first.first.deadlines (s, maxEpoch st) ∧
      st.time ≤ (st.extra.first.first.deadlines (s, maxEpoch st)).get! + 1 ∧
      (st.extra.first.first.deadlines (s, maxEpoch st)).get! ≤ st.time +
        5 * st.delay + 6 := by
    intro s hs hsl hse
    apply hw s
    refine ⟨hse, fun had => ?_, ?_⟩
    · have := hnl.2 s (had (gLeader st) hl)
      have hlow := hnl.1.2.2.2.1
      rcases this with h | h
      · exact hsl h
      · exact absurd (lt_of_lt_of_le h (le_trans hlow hs)) (lt_irrefl _)
    · exact le_trans h2 (le_trans hx hs)
  have hADl : aDl st ≤ st.time + k5 st := by
    apply gMax_le
    intro y hy
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hy
    obtain ⟨s, ⟨-, hs, hsl, hse, -⟩, rfl⟩ := hy
    have := hdl s hs hsl hse
    simp only [max2_eq, k5]; unfold Time at *; omega
  have hfree : aFree st ≤ period st := by
    have hsub : (Finset.range (rb st)).filter (fun s =>
        st.nodes[gLeader st]!.get!.first.second.first.ledger.exec ≤ s ∧
        s ∉ st.nodes[gLeader st]!.get!.first.second.first.ledger.log ∧
        ¬ Dafny.IMap.Mem st.extra.first.first.sent (s, maxEpoch st)) ⊆
        (Finset.range (rb st)).filter
            (fun s => st.nodes[gLeader st]!.get!.first.second.first.ledger.exec ≤
            s) := by
      intro s; simp only [Finset.mem_filter]; tauto
    have := Finset.card_le_card hsub
    rw [range_card] at this
    have hRB : rb st = rLo st + period st := rfl
    simp only [aFree]; omega
  have hm := mul_le_mono _ _ (gp st) hfree
  simp only [ta, tamax, max2_eq]
  unfold Time at *
  refine ⟨?_, ?_⟩
  · by_cases hg : aFree st > 0 ∨
        st.nodes[gLeader st]!.get!.first.second.first.ledger.exec ∈
        st.nodes[gLeader st]!.get!.first.second.first.ledger.log
    · simp only [hg, ↓reduceIte]; omega
    ·
      simp only [hg, ↓reduceIte]
      simp only [not_or, gt_iff_lt, Nat.not_lt, Nat.le_zero] at hg
      obtain ⟨hf0, hsl⟩ := hg
      have hse : Dafny.IMap.Mem st.extra.first.first.sent
          (st.nodes[gLeader st]!.get!.first.second.first.ledger.exec,
              maxEpoch st) := by
        by_contra hne
        have : st.nodes[gLeader st]!.get!.first.second.first.ledger.exec ∈
            (Finset.range (rb st)).filter
            (fun s => st.nodes[gLeader st]!.get!.first.second.first.ledger.exec ≤ s ∧
              s ∉ st.nodes[gLeader st]!.get!.first.second.first.ledger.log ∧
              ¬ Dafny.IMap.Mem st.extra.first.first.sent (s, maxEpoch st)) := by
          simp only [Finset.mem_filter, Finset.mem_range]; exact
              ⟨h3, le_refl _, hsl, hne⟩
        have := Finset.card_pos.mpr ⟨_, this⟩
        simp only [aFree] at hf0; omega
      have hd := hdl _ (le_refl _) hsl hse
      have hin : max2 ((st.extra.first.first.deadlines
          (st.nodes[gLeader st]!.get!.first.second.first.ledger.exec,
              maxEpoch st)).get! + 1) st.time ∈
          ((Finset.range (rb st)).filter (fun s =>
            st.nodes[gLeader st]!.get!.first.second.first.ledger.exec ≤ s ∧
            s ∉ st.nodes[gLeader st]!.get!.first.second.first.ledger.log ∧
            Dafny.IMap.Mem st.extra.first.first.sent (s, maxEpoch st) ∧
            Dafny.IMap.Mem st.extra.first.first.deadlines
                (s, maxEpoch st))).image
          (fun s => max2
              ((st.extra.first.first.deadlines (s, maxEpoch st)).get! + 1)
              st.time) := by
        apply Finset.mem_image_of_mem
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨h3, le_refl _, hsl, hse, hd.1⟩
      have := gMax_ge _ _ hin
      simp only [aDl, max2_eq] at this ⊢
      omega
  · split <;> omega

theorem round_in {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (src at_ : NodeID)
    (h1 : RoundFacts wf pcall0 codec st src at_)
    (h2 : cands st (rb st) = ∅ → maxLow st ≤ rLo st ∧ SomeUncounted st) :
    st.time ≤ roundD pcall0 codec st src ∧
      roundD pcall0 codec st src ≤ st.time + tr st - 1 := by
  have hf := h1
  obtain ⟨h1', -⟩ := h1
  simp only [roundD, tr]
  by_cases hc : cands st (rb st) = ∅
  · simp only [hc, ne_eq, not_true_eq_false, ↓reduceIte]
    obtain ⟨hml, ⟨h, hh, hs, hn⟩⟩ := h2 hc
    have hB := trvb_in wf pcall0 codec st src at_ h1'
    have hB2 := hB.2 ⟨h, hh, hs, hn⟩
    simp only [trv]
    by_cases hx : st.nodes[gLeader st]!.get!.first.second.first.ledger.exec < rb st
    · have hA := ta_in wf pcall0 codec st src at_ hf hml hx
      simp only [hx, ↓reduceIte]; unfold Time at *; omega
    · simp only [hx, ↓reduceIte]; unfold Time at *; omega
  · simp only [hc, ne_eq, not_false_eq_true, ↓reduceIte]
    have := tsh_in wf pcall0 codec st src at_ (rb st) h1' hc
    unfold Time at *; omega

theorem gMin_mono (xs ys : Finset Nat) (h1 : xs ≠ ∅)
    (h2 : ∀ x, x ∈ xs → ∃ y, y ∈ ys ∧ y ≤ x) : ys ≠ ∅ ∧ gMin ys ≤ gMin xs := by
  obtain ⟨hxm, hxl⟩ := (gMin_spec xs).2 h1
  obtain ⟨y, hy, hyx⟩ := h2 _ hxm
  have hne : ys ≠ ∅ := by rintro rfl; simp at hy
  exact ⟨hne, le_trans (((gMin_spec ys).2 hne).2 y hy) hyx⟩

theorem ts_mono_pure {P1 P2 P4 : Type} (st st' : State P1 P2 P4)
    (src at_ h : NodeID)
    (h1 : GBase st src at_ ∧ GBase st' src at_ ∧ gLeader st' = gLeader st)
    (h2 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧ st'.nodes.length =
        st.nodes.length ∧ st'.nodes[h]!.isSome = true)
    (h3 : st'.nodes[gLeader st]!.get!.first.second.first.ledger =
        st.nodes[gLeader st]!.get!.first.second.first.ledger)
    (h4 : st'.nodes[gLeader st]!.get!.first.second.second.held =
        st.nodes[gLeader st]!.get!.first.second.second.held)
    (h5 : st'.time = st.time ∧ st'.delay = st.delay ∧
        st'.extra.first.second.second.params = st.extra.first.second.second.params)
    (h6 : st'.nodes[h]!.get!.first.second.first.ledger.low ≥
        st.nodes[h]!.get!.first.second.first.ledger.low) (h7 : rLh st' h ≤ rLh st h)
    (h8 : st.nodes[gLeader st]!.get!.first.second.first.ledger.exec ≥ rb
      st ∨ LAsks st → dueBound st' (gLeader st) ≤ dueBound st (gLeader st))
    (h9 : gn st' src ≤ gn st src)
    (h10 : let kv := (gLeader st, h, rb st)
      (Dafny.IMap.Mem st.extra.first.second.first.ckreach kv →
            Dafny.IMap.Mem st'.extra.first.second.first.ckreach kv ∧
            (st'.extra.first.second.first.ckreach kv).get! ≤
            (st.extra.first.second.first.ckreach kv).get!) ∧
      (¬ Dafny.IMap.Mem st.extra.first.second.first.ckreach kv ∧
          Dafny.IMap.Mem st'.extra.first.second.first.ckreach kv →
          (st'.extra.first.second.first.ckreach kv).get! ≤ st.time + st.delay))
    (h11 : (∀ s : Nat, s < st.nodes[h]!.get!.first.second.first.ledger.low ∧
      Dafny.IMap.Mem st.extra.first.second.first.fetchreach (gLeader st, h, s) →
      Dafny.IMap.Mem st'.extra.first.second.first.fetchreach (gLeader st, h, s) ∧
        (st'.extra.first.second.first.fetchreach (gLeader st, h, s)).get! ≤
        (st.extra.first.second.first.fetchreach (gLeader st, h, s)).get!))
    (h12 : st.time ≤ dueBound st (gLeader st) + 1) :
    ts st' src h ≤ ts st src h := by
  obtain ⟨-, -, hl⟩ := h1
  exact CoreSH.ts_mono_pure (lsView st) (lsView st') (gLeader st) (gLeader st')
    hl (gn st src) (gn st' src) h h3 h4 h5 h6 h7 h8 h9 h10 h11 h12

theorem ts_maps_other {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h : NodeID)
    (h1 : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False) ∧ qy.isSome = true)
    (h2 : LOk st ∧
        (match tr.base with | .local_ dest _ _ => dest ≠ gLeader st
                             | .global _ => False))
    (h3 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
        (match tr.base with | .local_ dest _ _ => h ≠ dest | .global _ => True))
    (hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok)
        :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let kv := (gLeader st, h, rb st)
    (Dafny.IMap.Mem st.extra.first.second.first.ckreach kv →
      Dafny.IMap.Mem st'.extra.first.second.first.ckreach kv ∧
      (st'.extra.first.second.first.ckreach kv).get! ≤
      (st.extra.first.second.first.ckreach kv).get!) ∧
      (¬ Dafny.IMap.Mem st.extra.first.second.first.ckreach kv ∧
          Dafny.IMap.Mem st'.extra.first.second.first.ckreach kv →
          (st'.extra.first.second.first.ckreach kv).get! ≤ st.time + st.delay) ∧
    (∀ s : Nat, s < st.nodes[h]!.get!.first.second.first.ledger.low ∧
      Dafny.IMap.Mem st.extra.first.second.first.fetchreach (gLeader st, h, s) →
      Dafny.IMap.Mem st'.extra.first.second.first.fetchreach (gLeader st, h, s) ∧
        (st'.extra.first.second.first.fetchreach (gLeader st, h, s)).get! ≤
        (st.extra.first.second.first.fetchreach (gLeader st, h, s)).get!) := by
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h1.1.elim
  | local_ d ctx l =>
  cases qy with
  | none => simp at h1
  | some q =>
  have hs := lm_step_is wf pcall0 cparams crypto codec st
      ⟨.local_ d ctx l, ab⟩ q h1.1
  obtain ⟨⟨hme, hmt, hmdl, -⟩, hmlen, hmn, hs⟩ := hs
  have hhd : h ≠ d := h3.2.2
  have hdv : d < st.nodes.length ∧ st.nodes[d]!.isSome = true := h1.1
  revert hs
  generalize hmb : (lmTr wf crypto codec ⟨.local_ d ctx l, ab⟩
      q).base = mb
  intro hs
  cases mb with
  | global g => exact hs.elim
  | local_ md mctx ml =>
  obtain ⟨hdd, -, hck, hfr, -⟩ := hs
  intro st' kv
  set mst := lmSt st
  set mtr :=
      lmTr wf crypto codec ⟨.local_ d ctx l, ab⟩ q
  have hm1 : match mtr.base with
      | .local_ dest _ _ => dest < mst.nodes.length ∧
                             mst.nodes[dest]!.isSome = true
      | .global _ => False := by
    rw [hmb]; simp only [hmlen, hdd]
    exact ⟨hdv.1, by rw [(hmn d hdv.1).1]; exact hdv.2⟩
  have hhm : h < mst.nodes.length ∧ mst.nodes[h]!.isSome = true :=
    ⟨by rw [hmlen]; exact h3.1, by rw [(hmn h h3.1).1]; exact h3.2.1⟩
  have hck' := LeafStep.lm_ck_kept (lpc pcall0 codec) crypto
    (AbstractProtocol2Sum.codec1 (coreCodec codec)) mst mtr kv hm1 hhm
      (by simp only [AbstractLogManager.DeliversVote, hmb, kv]; intro
           ⟨he, _⟩; exact hhd (by
      rw [← he, hdd]))
  simp only [st', hck, ← hme, hmt, hmdl] at hck' ⊢
  refine ⟨hck'.1, fun ⟨hn, hm⟩ => le_of_eq (hck'.2.1 ⟨hm, hn⟩), fun s hs => ?_⟩
  have hf := LeafStep.lm_fetch_kept (lpc pcall0 codec) crypto
    (AbstractProtocol2Sum.codec1 (coreCodec codec)) mst mtr
    (gLeader st, h, s) hm1 hhm (by
      rw [hmb]; intro hx
      generalize EnumeratedNetwork.transitionEvent crypto
          (EnumeratedNetwork.Transition.local_ md mctx ml) = e at hx
      cases e <;> simp_all)
  simp only [hfr] at hf ⊢
  exact hf.1 hs.2

theorem mcNow_fresh {P1 P2 P4 Nonce : Type} (st : State P1 P2 P4)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node) (h1 : ClocksFresh st)
    (h2 : match mtr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h3 : mst.extra = mergeX st.extra.first.second ∧ mst.time = st.time) :
    st.time ≤ mcNow mst mtr node + st.delay + 1 := by
  obtain ⟨base, ab⟩ := mtr
  cases base with
  | global g => exact h2.elim
  | local_ d ctx l =>
  obtain ⟨hme, hmt⟩ := h3
  obtain ⟨hin, hfr⟩ := h1 d h2
  have hc : AbstractCore.clockAt mst d =
      st.extra.first.second.second.clocks.get! d := by
    simp only [AbstractCore.clockAt, hme, mergeX_clocks, hin, ↓reduceDIte,
      Dafny.Map.get!, Dafny.Map.get_eq_get? _ _ hin, Option.get!_some]
  simp only [mcNow, hc, hmt]
  unfold Time at *
  split_ifs <;> omega

theorem mc_not_both_at {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False) ∧ qy.isSome = true)
    (h2 : (match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False))
    (hci : CoreInvar codec st := by core_invar) :
    let evt := EnumeratedNetwork.transitionEvent crypto tr.base
    let mpcall := mpc pcall0 codec
    match evt with
    | .message msg sigs =>
      (mpcall.ckvote (mSt st).extra.priv msg sigs).isSome = true →
          (mpcall.fetch msg).isNone = true
    | _ => True := by
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h1.1.elim
  | local_ d ctx l =>
  cases qy with
  | none => simp at h1
  | some q =>
  intro evt mpcall
  have hq := (gd_qy_unfold wf pcall0 cparams crypto codec st d _ q h2).2.1
  have hd : d < (mSt st).nodes.length ∧ (mSt st).nodes[d]!.isSome = true := by
    have hn := nodes_honest_m st
    exact
        ⟨by rw [hn.1.2.1]; exact h1.1.1, by
             rw [(hn.2.1 d h1.1.1).2.1]; exact h1.1.2⟩
  show match evt with
    | .message msg sigs => _ → _
    | _ => True
  cases he : evt with
  | message msg sigs =>
     exact mcqv_not_both (fun _ => mpc pcall0 codec) crypto (coreCodec codec) (mSt st)
      d _ _ msg sigs hq hd
  | _ => trivial

theorem ts_limited {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st st' : State P1 P2 P4) (src at_ h : NodeID)
    (h1 : RoundFactsSH wf pcall0 codec st' src at_ ∧ GBase st src at_)
    (h2 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧ st'.nodes.length =
        st.nodes.length ∧ st'.nodes[h]!.isSome = true)
    (h3 : st'.time = st.time ∧ st'.delay = st.delay ∧
        st'.extra.first.second.second.params = st.extra.first.second.second.params)
    (h4 : st.time < rLh st h ∧ rLh st' h ≤ rLh st h) :
    ts st' src h ≤ ts st src h := by
  obtain ⟨h1, -⟩ := h1
  exact CoreSH.ts_limited (lsView st) (lsView st') (gLeader st) (gLeader st')
    (gn st src) (gn st' src) h h3 h4
    (askX_in wf pcall0 codec st' src at_ h h1
      ⟨by rw [h2.2.2.1]; exact h2.1, h2.2.2.2⟩)

private theorem ans_spec {P1 P2 P4 : Type} (st : State P1 P2 P4) (th : Nat)
    (h : AnsAny st th) : AnsIs st th (ans st th) := by
  exact CoreSH.ans_spec (lsView st) (gLeader st) th h

theorem ans_mono {P1 P2 P4 : Type} (st st' : State P1 P2 P4) (th : Nat)
    (h1 : LOk st ∧ LOk st' ∧ gLeader st' = gLeader st)
    (h2 : ∀ x : Nat, x ≥ th ∧ Dafny.IMap.Mem st.extra.first.second.first.stablereach
      (gLeader st, x) →
      Dafny.IMap.Mem st'.extra.first.second.first.stablereach (gLeader st, x) ∧
      (st'.extra.first.second.first.stablereach (gLeader st, x)).get! ≤
        (st.extra.first.second.first.stablereach (gLeader st, x)).get!)
    (h3 : AnsAny st th) : AnsAny st' th ∧ ans st' th ≤ ans st th := by
  exact CoreSH.ans_mono (lsView st) (lsView st') (gLeader st) (gLeader st')
    h1.2.2 th h2 h3

theorem tsh_combine {P1 P2 P4 : Type} (st st' : State P1 P2 P4)
    (src at_ : NodeID) (th : Nat)
    (h1 : GBase st src at_ ∧ GBase st' src at_ ∧ gLeader st' = gLeader st)
    (h2 : st'.time = st.time)
    (h3 : cands st th ≠ ∅ ∧ cands st th ⊆ cands st' th)
    (h4 : ∀ h, h ∈ cands st th → ts st' src h ≤ ts st src h ∨
        (AnsAny st' th ∧ max2 (ans st' th + 1) st'.time ≤ ts st src h))
    (h5 : AnsAny st th → AnsAny st' th ∧ ans st' th ≤ ans st th) :
    tsh st' src th ≤ tsh st src th := by
  simp only [tsh_core, ts_core, cands_core, AnsAny_core, ans_core,
    max2_core] at h3 h4 h5 ⊢
  exact CoreSH.tsh_combine (lsView st) (lsView st') (gLeader st) (gLeader st')
    (gn st src) (gn st' src) th h2 h3 h4 h5

theorem good_l_holds {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h2 :
        (match tr.base with | .local_ dest _ _ => dest =
                             gLeader st | .global _ => False))
    (h3 : DeliversKey0At wf pcall0 cparams crypto codec st tr qy
      (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
          src) (gLeader st))
    (h4 : st.nodes[gLeader st]!.get!.first.second.second.held.size = 0) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    st'.nodes.length = st.nodes.length ∧ st'.nodes[gLeader st]!.isSome = true ∧
    (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
      src) ∈ st'.nodes[gLeader st]!.get!.first.second.second.held := by
  exfalso
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h2.elim
  | local_ d ctx l =>
  simp only at h2; subst h2
  have hloc : gLeader st < st.nodes.length ∧ st.nodes[gLeader st]!.isSome =
      true := h1.2.2.1
  have hk := (h1.1.1.2.2.2.2.2.2.1 (gLeader st) hloc).2
  have := held_pos_bs st (gLeader st) _ hk
  omega

theorem l_stable_delivery {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (x : Nat)
    (h1 : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False) ∧ qy.isSome = true)
    (h2 : (match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False))
    (h3 : match tr.base with
      | .local_ dest _ _ =>
        x > st.nodes[dest]!.get!.first.second.first.ledger.low ∧
        DeliversStable (mpc pcall0 codec) crypto (mSt st)
          (mTr wf pcall0 cparams crypto codec st tr qy) (dest, x)
      | .global _ => False)
    (h4 : CastsAgreeR st ∧ CastsCanon st)
    (hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    match tr.base with
    | .local_ dest _ _ =>
      st'.nodes.length = st.nodes.length ∧ st'.nodes[dest]!.isSome = true ∧
      st'.nodes[dest]!.get!.first.second.first.ledger.low ≥ x
    | .global _ => True := by
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h1.1.elim
  | local_ d ctx l =>
  cases qy with
  | none => simp at h1
  | some q =>
  intro st'
  obtain ⟨hx, hds⟩ := h3
  have hdv : d < st.nodes.length ∧ st.nodes[d]!.isSome = true := h1.1
  have hsh :=
      mTr_shape wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩ (some q)
  obtain ⟨-, hmd, hev⟩ := hsh
  have hS : ∃ msg sigs, EnumeratedNetwork.transitionEvent crypto
      (EnumeratedNetwork.Transition.local_ d ctx l) = Runtime.Event.message msg sigs ∧
      ((mpc pcall0 codec).stablemsg msg).isSome = true ∧
      ((mpc pcall0 codec).stablemsg msg).get!.1 ≥ x ∧
      AbstractCore.StableDelivered (mpc pcall0 codec) (mSt st).extra.priv
        (mSt st).nodes[d]!.get! ((mpc pcall0 codec).stablemsg msg).get! := by
    simp only [DeliversStable] at hds
    revert hds hmd hev
    generalize (mTr wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩
        (some q)).base = mb
    intro hds hmd hev
    cases mb with
    | global g => exact hds.elim
    | local_ md mctx ml =>
      cases ml with
      | message cr sr msg ps =>
        cases l with
        | message cr' sr' msg' ps' =>
          obtain ⟨-, hev⟩ := hev
          rw [← hev]
          simp only [EnumeratedNetwork.transitionEvent] at hds ⊢
          exact ⟨msg, _, rfl, hds.2⟩
        | _ => exact hev.elim
      | _ => simp [EnumeratedNetwork.transitionEvent] at hds
  obtain ⟨msg, sigs, hevt, hs1, hs2, hs3⟩ := hS
  have hqp := (query_parts_m wf pcall0 cparams crypto codec st d _ q h2 hdv).2
  obtain ⟨-, -, -, -, -, hqv, -, -⟩ := hqp
  have hnow := hqv.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1.2.1
  simp only [hevt] at hnow
  have hU := stableUsable_of_delivered pcall0 codec st d
    (CoreView.mergeNode st.nodes[d]!.get!.first.second) _ h4
    hqv.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1
    hqv.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1
    (lt_of_lt_of_le hx hs2) (by rw [← mSt_get! st d hdv.2]; exact hs3)
  obtain ⟨hns, hnge⟩ := hnow hs1 ⟨lt_of_lt_of_le hx hs2, hU⟩
  have hsf := stepStable_from wf pcall0 cparams crypto codec st d _ q ctx.checkRequest
    h2 hdv
  obtain ⟨hss, hsge⟩ := hsf.2 ⟨by
    intro hh; split at hh
    · rename_i heq _; rw [hevt] at heq; cases heq
    · exact hh, hns⟩
  have hstab := hsf.1 hss
  have hvx :=
      stepViewsX_at (hcore := hcore) wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩
      (some q) hdv rfl
  obtain ⟨hlen, hsome, hled, -⟩ := hvx
  refine ⟨hlen, by rw [hsome d hdv.1]; exact hdv.2, ?_⟩
  show (nextState wf pcall0 cparams crypto codec st _
      (some q)).nodes[d]!.get!.first.second.first.ledger.low ≥ x
  rw [hled]
  dsimp only at hstab hsge ⊢
  rw [hevt] at hstab hsge ⊢
  simp only [Bool.not_false, ↓reduceIte, stepLedger, LeafStep.ledgerAfter]
  have hl0 :
      (stepLedger0 wf codec st d (Runtime.Event.message msg sigs) q ctx.checkRequest).low =
      st.nodes[d]!.get!.first.second.first.ledger.low := LeafStep.step_low _ _ _ _ _ _
  unfold StepStabilizes at hstab
  rw [← hl0] at hstab
  rw [LeafStep.gd_ite_t _ _ hstab, install_low' _ _ _ hstab.2.1]
  unfold SeqNum at *
  leaf_norm at *
  omega

theorem execute_fixed (wf : Runtime.Message → Bool) (size : Nat)
    (l : ExecutionLedger.Ledger) (budget : Nat) (stop : SeqNum) :
    let r := ExecutionLedger.execute wf size l budget stop
    r.1.exec = l.exec → r.2.2 = [] ∧ r.1 = l := by
  intro r hr
  by_cases hc : budget = 0 ∨ l.exec ∉ l.log ∨ l.exec ≥ stop
  · have : r = (l, [], []) := by
      simp only [r]; rw [ExecutionLedger.execute]; simp only [hc, ↓reduceDIte]
    rw [this]; exact ⟨rfl, rfl⟩
  · exfalso
    have he : r.1 = (ExecutionLedger.execute wf size
        (ExecutionLedger.executeOne wf size l).1 (budget - 1) stop).1 := by
      simp only [r]; rw [ExecutionLedger.execute]; simp only [hc, ↓reduceDIte]
    have h1 : (ExecutionLedger.executeOne wf size l).1.exec = l.exec + 1 :=
      (ExecutionLedger.executeOne_fields wf size l).2.2.1
    have := (execute_exec wf size 0 (ExecutionLedger.executeOne wf size l).1
        (budget - 1) stop).1
    rw [he] at hr; rw [hr, h1]
                at this; exact absurd this (Nat.not_le.mpr (Nat.lt_succ_self _))

private theorem exec_hi_aux (wf : Runtime.Message → Bool) (size : Nat)
    (l : ExecutionLedger.Ledger) (budget : Nat) (stop : SeqNum) :
    (ExecutionLedger.execute wf size l budget stop).1.hi = l.hi := by
  induction budget generalizing l with
  | zero => rw [ExecutionLedger.execute]; simp
  | succ n ih =>
    rw [ExecutionLedger.execute]
    by_cases hc : n + 1 = 0 ∨ l.exec ∉ l.log ∨ l.exec ≥ stop
    · simp only [hc, ↓reduceDIte]
    · simp only [hc, ↓reduceDIte, Nat.add_sub_cancel]
      rw [ih]
      exact (ExecutionLedger.executeOne_fields wf size l).2.2.2.1

theorem step_fixed (wf : Runtime.Message → Bool) (size : Nat) (period : SeqNum)
    (l : ExecutionLedger.Ledger) (d : ExecutionLedger.Decision) (run : Bool) :
    let r := ExecutionLedger.step wf size period l d run
    r.1.hi ≥ l.hi ∧
    (r.1.exec = l.exec → r.2.2 = [] ∧ r.1 = ExecutionLedger.record l d) := by
  intro r
  have hR : (ExecutionLedger.record l d).hi ≥ l.hi ∧
      (ExecutionLedger.record l d).exec = l.exec := by
    simp only [ExecutionLedger.record]; split
    · refine ⟨?_, rfl⟩; dsimp only; unfold SeqNum at *; split <;> omega
    · exact ⟨le_refl _, rfl⟩
  cases run with
  | false =>
    simp only [r, ExecutionLedger.step, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hR.1, fun _ => by simp⟩
  | true =>
    simp only [r, ExecutionLedger.step, ↓reduceIte, ExecutionLedger.run]
    refine ⟨by rw [exec_hi_aux]; exact hR.1, fun he => ?_⟩
    rw [← hR.2] at he
    exact execute_fixed wf size _ _ _ he

private theorem record_expected (xn : ExecutionLedger.Ledger)
    (d : ExecutionLedger.Decision) (c : NodeID) :
    ExecutionLedger.expected (ExecutionLedger.record xn d) c =
      ExecutionLedger.expected xn c := by
  simp only [ExecutionLedger.record]; split <;> rfl

theorem lAsks_ledger {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (c : NodeID)
    (h1 : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False) ∧ qy.isSome = true)
    (h2 : (match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False))
    (h3 : (match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False))
    (h4 : match tr.base with
      | .local_ dest _ _ =>
        let st' := nextState wf pcall0 cparams crypto codec st tr qy
        st'.nodes.length = st.nodes.length ∧ st'.nodes[dest]!.isSome = true ∧
        st'.nodes[dest]!.get!.first.second.first.ledger.exec =
            st.nodes[dest]!.get!.first.second.first.ledger.exec ∧
        st'.nodes[dest]!.get!.first.second.first.ledger.low =
            st.nodes[dest]!.get!.first.second.first.ledger.low
      | .global _ => False)
    (hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    match tr.base, (mTr wf pcall0 cparams crypto codec st tr qy).base with
    | .local_ dest _ _, .local_ _ mctx _ =>
      let xn := st.nodes[dest]!.get!.first.second.first.ledger
      let xl' := st'.nodes[dest]!.get!.first.second.first.ledger
      xl'.hi ≥ xn.hi ∧
      ExecutionLedger.expected xl' c = ExecutionLedger.expected xn c ∧
      mctx.executed = []
    | _, _ => False := by
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h1.1.elim
  | local_ d ctx l =>
  cases qy with
  | none => simp at h1
  | some q =>
  intro st'
  have hdv : d < st.nodes.length ∧ st.nodes[d]!.isSome = true := h1.1
  obtain ⟨-, hmtr, -⟩ :=
    child_labels wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩
    (some q) trivial h1.1 rfl
  rw [hmtr]
  obtain ⟨-, hexe, -⟩ := cCtx_shape3 wf crypto codec
    (⟨.local_ d ctx l, ab⟩ : Transition P1 P2 P4 Nonce) q trivial
  obtain ⟨-, -, -, -, -, -, hlq, -⟩ :=
      (query_parts wf pcall0 cparams crypto codec st d _ q h2 hdv).2
  obtain ⟨-, hlqe, -⟩ := hlq
  obtain ⟨-, -, hled, -⟩ :=
    stepViewsX_at (hcore := hcore) wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩
    (some q) hdv rfl
  obtain ⟨-, -, hx4, hl4⟩ := h4
  have hnt : (match EnumeratedNetwork.transitionEvent crypto
      (EnumeratedNetwork.Transition.local_ d ctx l) with
      | .timeout _ => true | _ => false) = false := by
    cases l <;> simp_all [EnumeratedNetwork.transitionEvent]
  dsimp only at hled hexe hx4 hl4 ⊢
  simp only [st'] at hx4 hl4 ⊢
  rw [hled] at hx4 hl4 ⊢
  rw [hexe]
  revert hx4 hl4 hnt
  generalize EnumeratedNetwork.transitionEvent crypto
      (EnumeratedNetwork.Transition.local_ d ctx l) = e
  intro hx4 hl4 hnt
  have hl0 : (stepLedger0 wf codec st d e q ctx.checkRequest).low =
      st.nodes[d]!.get!.first.second.first.ledger.low := LeafStep.step_low _ _ _ _ _ _
  have hf := step_fixed wf (issuers st) (period st)
    st.nodes[d]!.get!.first.second.first.ledger
    (decision codec e q ctx.checkRequest) (match e with | .message _ _ => true | _ => false)
  cases e with
  | timeout t => simp at hnt
  | interrupt =>
    simp only [Bool.not_false, ↓reduceIte, stepLedger, LeafStep.ledgerAfter,
        Bool.false_eq_true] at hx4 hl4 ⊢
    have hns : ¬ LeafStep.Stabilizes (lpc pcall0 codec)
        st.extra.first.second.first.priv (stepLedger0 wf codec st d .interrupt q ctx.checkRequest).low
          (stepStable codec .interrupt q ctx.checkRequest) := by
      intro hs
      rw [LeafStep.gd_ite_t _ _ hs, install_low' _ _ _ hs.2.1] at hl4
      have := hs.2.1; rw [hl0, ← hl4] at this; exact absurd this (lt_irrefl _)
    rw [LeafStep.gd_ite_f _ _ hns] at hx4 ⊢
    simp only [stepLedger0] at hx4 ⊢
    obtain ⟨hfn, hfr⟩ := hf.2 hx4
    refine ⟨hf.1, by rw [hfr, record_expected], ?_⟩
    simp
  | message msg sigs =>
    simp only [Bool.not_false, ↓reduceIte, stepLedger, LeafStep.ledgerAfter] at hx4 hl4 ⊢
    have hns : ¬ LeafStep.Stabilizes (lpc pcall0 codec)
        st.extra.first.second.first.priv
        (stepLedger0 wf codec st d (.message msg sigs) q ctx.checkRequest).low
          (stepStable codec (.message msg sigs) q ctx.checkRequest) := by
      intro hs
      rw [LeafStep.gd_ite_t _ _ hs, install_low' _ _ _ hs.2.1] at hl4
      have := hs.2.1; rw [hl0, ← hl4] at this; exact absurd this (lt_irrefl _)
    rw [LeafStep.gd_ite_f _ _ hns] at hx4 ⊢
    simp only [stepLedger0] at hx4 ⊢
    obtain ⟨hfn, hfr⟩ := hf.2 hx4
    refine ⟨hf.1, by rw [hfr, record_expected], ?_⟩
    simp only at hfn ⊢; rw [hlqe]; exact hfn

private theorem lAsks_held_aux {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (k : CoreAPI.Key) (h1 : InvarHelper wf pcall0 codec st)
    (h2 : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False) ∧ qy.isSome = true)
    (h3 : (match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False))
    (h4 : match tr.base with
      | .local_ dest _ _ => k ∈ st.nodes[dest]!.get!.first.second.second.held
      | .global _ => False)
    (h5 : match tr.base, (mTr wf pcall0 cparams crypto codec st tr qy).base with
      | .local_ dest _ _, .local_ _ mctx _ =>
        let st' := nextState wf pcall0 cparams crypto codec st tr qy
        st'.nodes.length = st.nodes.length ∧ st'.nodes[dest]!.isSome = true ∧
        ExecutionLedger.expected st'.nodes[dest]!.get!.first.second.first.ledger k.1 =
          ExecutionLedger.expected st.nodes[dest]!.get!.first.second.first.ledger
            k.1 ∧
        mctx.executed = []
      | _, _ => False)
    (hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    match tr.base with
    | .local_ dest _ _ => k ∈ st'.nodes[dest]!.get!.first.second.second.held
    | .global _ => True := by
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h2.1.elim
  | local_ d ctx l =>
  cases qy with
  | none => simp at h2
  | some q =>
  intro st'
  have hdv : d < st.nodes.length ∧ st.nodes[d]!.isSome = true := h2.1
  have hk : k ∈ st.nodes[d]!.get!.first.second.second.held := h4
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hlive, -⟩ := h1
  have hlv := liveInvar_at pcall0 codec st d hlive hdv
  obtain ⟨halloc, hheld, -⟩ := hlv
  have hs := mc_step_is (hcore := hcore) wf pcall0 cparams crypto codec st
      ⟨.local_ d ctx l, ab⟩ (some q) h2
  obtain ⟨⟨-, -, -, -⟩, hmlen, -, hs⟩ := hs
  have htm := (mTr_timeout_is wf pcall0 cparams crypto codec st
      ⟨.local_ d ctx l, ab⟩ (some q) h2).2
  set mst := mSt st with hmst
  set mtr := mTr wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩
      (some q) with hmtr
  set mn := st.nodes[d]!.get!.first.second with hmn
  have hal : AllocOk (CoreView.mergeNode mn) mst.extra.params.issuers mst.extra.params.allotment := by
    exact halloc
  have h3' := mc_live3 mst mtr (CoreView.mergeNode mn)
  have h4' :=
      mc_live4 (mpc pcall0 codec) crypto mst mtr (CoreView.mergeNode mn)
  have hkeep := mc_held_keep (mpc pcall0 codec) crypto
      (coreCodec codec) mst mtr (CoreView.mergeNode mn) k
  rcases hmb : mtr.base with g | ⟨md, mctx, ml⟩
  · simp only [hmb] at hs
  simp only [hmb] at hs h3' h4' hkeep htm h5
  obtain ⟨-, -, -, -, -, -, -, -, -, hnode, -, -⟩ := hs
  obtain ⟨-, -, hexp, hex⟩ := h5
  obtain ⟨hal2, -, -, -, hex2, -⟩ := h3' trivial hal
  have hk2 : k ∈ (mcNode2 mst mtr (CoreView.mergeNode mn)).held := by rw [(hex2 hex).1]; exact hk
  obtain ⟨-, -, hk4, -⟩ := h4' trivial hal2
  have := (hkeep (by revert htm h3; cases ml <;> cases l <;> simp) (hk4 k hk2)
    (by rw [← hnode]; leaf_norm; rw [hexp]; exact hheld k hk)).1
  show k ∈ (nextState wf pcall0 cparams crypto codec st _
      (some q)).nodes[d]!.get!.first.second.second.held
  merge_norm
  rw [hnode]; exact this

theorem lAsks_kept {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      (match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False) ∧ LOk st)
    (h3 : LAsks st)
    (h4 : let st' := nextState wf pcall0 cparams crypto codec st tr qy
      gLeader st' = gLeader st ∧
      st'.nodes.length = st.nodes.length ∧
        st'.nodes[gLeader st]!.isSome = true ∧
      st'.nodes[gLeader st]!.get!.first.second.first.ledger.exec =
        st.nodes[gLeader st]!.get!.first.second.first.ledger.exec ∧
      st'.nodes[gLeader st]!.get!.first.second.first.ledger.low =
        st.nodes[gLeader st]!.get!.first.second.first.ledger.low) :
    LAsks (nextState wf pcall0 cparams crypto codec st tr qy) := by
  have hcore : CoreStepOk wf pcall0 crypto codec st tr qy := by core_step_ok
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h2.1.elim
  | local_ d ctx l =>
  obtain ⟨hd, hnt, hl⟩ := h2
  simp only at hd hnt
  subst hd
  have hinv := h1.1.1.1
  have hloc := h1.2.2.1
  have hQ := query_at_local wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx l, ab⟩ qy h1.1.1.2.1 hloc
  cases qy with
  | none => simp at hQ
  | some q =>
  have hq := hQ.2
  obtain ⟨hgl, hlen, hsome, hex, hlow⟩ := h4
  have hL := fun c => lAsks_ledger (hcore := hcore) wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx l, ab⟩
    (some q) c ⟨hloc, rfl⟩ hq hnt ⟨hlen, hsome, hex, hlow⟩
  simp only [LAsks, hgl] at h3 ⊢
  rcases h3 with hh | hh
  · obtain ⟨k, hk⟩ : ∃ k, k ∈ st.nodes[gLeader st]!.get!.first.second.second.held := by
      rw [Dafny.Map.size_eq_card_keys] at hh
      obtain ⟨k, hk⟩ := Finset.card_pos.mp hh
      exact ⟨k, (Dafny.Map.mem_keys _ _).mp hk⟩
    have hLk := hL k.1
    have hH := lAsks_held_aux (hcore := hcore) wf pcall0 cparams crypto codec st
      ⟨.local_ (gLeader st) ctx l, ab⟩ (some q) k hinv ⟨hloc, rfl⟩ hnt hk
    rcases hmb : (mTr wf pcall0 cparams crypto codec st
      ⟨.local_ (gLeader st) ctx l, ab⟩ (some q)).base with g | ⟨md, mctx, ml⟩
    · simp only [hmb] at hLk
    simp only [hmb] at hLk hH
    obtain ⟨-, hexp, hexe⟩ := hLk
    have := hH ⟨hlen, hsome, hexp, hexe⟩
    left
    rw [Dafny.Map.size_eq_card_keys]
    exact Finset.card_pos.mpr ⟨k, (Dafny.Map.mem_keys _ _).mpr this⟩
  · have hLk := hL 0
    rcases hmb : (mTr wf pcall0 cparams crypto codec st
      ⟨.local_ (gLeader st) ctx l, ab⟩ (some q)).base with g | ⟨md, mctx, ml⟩
    · simp only [hmb] at hLk
    simp only [hmb] at hLk
    obtain ⟨hhi, -, -⟩ := hLk
    right
    simp only [hex]
    unfold SeqNum at *
    leaf_norm at *
    omega

theorem l_node_time {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (id : NodeID) (h1 : TimeInvar st)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    TimeNodeOk st.nodes[id]!.get!.first.second.first (period st) st.time ∧
    (period st > 0 → st.nodes[id]!.get!.first.second.first.ledger.low %
        period st = 0) :=
  ⟨h1.2.2.2.2.2.2 id h2, fun hp => h1.2.2.2.2.2.1 id h2 hp⟩

theorem rb_mod {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (h1 : TimeInvar st ∧ LOk st ∧ period st > 0) :
    rLo st % period st = 0 ∧ rb st % period st = 0 := by
  obtain ⟨ht, hl, hp⟩ := h1
  have := (l_node_time st (gLeader st) ht hl).2 hp
  exact ⟨this, LeafStep.boundary_mod (rLo st) (period st) ⟨hp, this⟩⟩

theorem snaps_at_rb {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (h1 : TimeInvar st ∧ LOk st ∧ period st > 0)
    (h2 : st.nodes[gLeader st]!.get!.first.second.first.ledger.exec ≥ rb st) :
    rb st ∈ st.nodes[gLeader st]!.get!.first.second.first.snaps := by
  have hc := (l_node_time st (gLeader st) h1.1 h1.2.1).1.2
  have hm := (rb_mod st h1).2
  have hp := h1.2.2
  apply hc
  refine ⟨?_, h2, hp, hm⟩
  exact Nat.lt_add_of_pos_right hp

theorem ctx_base_at {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (h1 : (match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False) ∧ qy.isSome = true)
    (h2 : (match tr.base, qy with
      | .local_ dest _ _, some q =>
        ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st
          dest (EnumeratedNetwork.transitionEvent crypto tr.base) q
      | _, _ => False))
    (hci : CoreInvar codec st := by core_invar) :
    match tr.base, qy, (mTr wf pcall0 cparams crypto codec st tr qy).base with
    | .local_ dest _ _, some q, .local_ _ mctx _ =>
      let xl := st.nodes[dest]!.get!.first.second.first.ledger
      mctx.base = xl.exec ∧
      (xl.hi > xl.exec → mctx.behind = true) ∧
      mctx.behind =
          stepBehind codec (EnumeratedNetwork.transitionEvent crypto tr.base) q
    | _, _, _ => False := by
  obtain ⟨base, ab⟩ := tr
  cases base with
  | global g => exact h1.1.elim
  | local_ d ctx l =>
  cases qy with
  | none => simp at h1
  | some q =>
  have hl :=
    child_labels wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, ab⟩
    (some q) trivial h1.1 rfl
  obtain ⟨-, hmtr, -⟩ := hl
  have hc := cCtx_shape3 wf crypto codec
      (⟨.local_ d ctx l, ab⟩ : Transition P1 P2 P4 Nonce) q trivial
  obtain ⟨-, -, -, -, -, hbase, hbeh, -, -⟩ := hc
  have hp := (query_parts wf pcall0 cparams crypto codec st d _ q h2 h1.1).2
  obtain ⟨-, -, -, -, -, -, hlq, -⟩ := hp
  obtain ⟨-, -, -, -, -, hprog, -, -, hhi⟩ := hlq
  rw [hmtr]
  simp only
  refine ⟨by rw [hbase, hprog], fun hgt => ?_, hbeh⟩
  rw [hbeh]
  apply stepBehind_hi
  rw [hhi, hprog]; exact hgt

private theorem fAsks_mono_aux {P1 P2 P4 : Type} (st st' : State P1 P2 P4)
    (h : NodeID) (h1 : LOk st ∧ LOk st' ∧ gLeader st' = gLeader st)
    (h2 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧ st'.nodes.length =
        st.nodes.length ∧ st'.nodes[h]!.isSome = true) (h3 : st'.time = st.time)
    (h4 : st'.nodes[h]!.get!.first.second.first.ledger.low ≥
        st.nodes[h]!.get!.first.second.first.ledger.low)
    (h5 : (∀ s : Nat, s < st.nodes[h]!.get!.first.second.first.ledger.low ∧
      Dafny.IMap.Mem st.extra.first.second.first.fetchreach (gLeader st, h, s) →
      Dafny.IMap.Mem st'.extra.first.second.first.fetchreach (gLeader st, h, s) ∧
        (st'.extra.first.second.first.fetchreach (gLeader st, h, s)).get! ≤
        (st.extra.first.second.first.fetchreach (gLeader st, h, s)).get!)) :
    fAsks st h ≠ ∅ → fAsks st' h ≠ ∅ ∧
      gMin (fAsks st' h) ≤ gMin (fAsks st h) := by
  exact CoreSH.fAsks_mono (lsView st) (lsView st') (gLeader st) (gLeader st')
    h1.2.2 h h3 h4 h5

theorem ts_tick_pure {P1 P2 P4 : Type} (st st' : State P1 P2 P4)
    (src at_ h : NodeID)
    (h1 : GBase st src at_ ∧ GBase st' src at_ ∧ gLeader st' = gLeader st)
    (h2 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧ st'.nodes.length =
        st.nodes.length ∧ st'.nodes[h]!.isSome = true)
    (h3 : st'.nodes[gLeader st]!.get!.first.second.first.ledger =
        st.nodes[gLeader st]!.get!.first.second.first.ledger)
    (h4 : st'.nodes[gLeader st]!.get!.first.second.second.held =
        st.nodes[gLeader st]!.get!.first.second.second.held)
    (h5 : st'.time = st.time ∧ st'.delay = st.delay ∧
        st'.extra.first.second.second.params = st.extra.first.second.second.params)
    (h6 : st'.nodes[h]!.get!.first.second.first.ledger.low ≥
        st.nodes[h]!.get!.first.second.first.ledger.low)
    (h7 : rLh st' h ≤ rLh st h) (h8 : gn st' src ≤ gn st src)
    (h9 : let kv := (gLeader st, h, rb st)
      (Dafny.IMap.Mem st.extra.first.second.first.ckreach kv →
           Dafny.IMap.Mem st'.extra.first.second.first.ckreach kv ∧
           (st'.extra.first.second.first.ckreach kv).get! ≤
           (st.extra.first.second.first.ckreach kv).get!) ∧
      (¬ Dafny.IMap.Mem st.extra.first.second.first.ckreach kv ∧
          Dafny.IMap.Mem st'.extra.first.second.first.ckreach kv →
          (st'.extra.first.second.first.ckreach kv).get! ≤ st.time + st.delay))
    (h10 : (∀ s : Nat, s < st.nodes[h]!.get!.first.second.first.ledger.low ∧
      Dafny.IMap.Mem st.extra.first.second.first.fetchreach (gLeader st, h, s) →
      Dafny.IMap.Mem st'.extra.first.second.first.fetchreach (gLeader st, h, s) ∧
        (st'.extra.first.second.first.fetchreach (gLeader st, h, s)).get! ≤
        (st.extra.first.second.first.fetchreach (gLeader st, h, s)).get!))
    (h11 : st.time ≤ dueBound st (gLeader st) + 1)
    (h12 : let xl := st.nodes[gLeader st]!.get!.first.second.first.ledger
      let kv := (gLeader st, h, rb st)
      xl.exec ≥ rb st → Dafny.IMap.Mem st'.extra.first.second.first.ckreach kv ∧
        (st'.extra.first.second.first.ckreach kv).get! ≤ st.time + st.delay)
    (h13 : let xl := st.nodes[gLeader st]!.get!.first.second.first.ledger
      let kf := (gLeader st, h, xl.exec)
      xl.exec < rb st ∧ LAsks st →
        xl.exec < st.nodes[h]!.get!.first.second.first.ledger.low ∧
        Dafny.IMap.Mem st'.extra.first.second.first.fetchreach kf ∧
          (st'.extra.first.second.first.fetchreach kf).get! ≤ st.time + st.delay) :
    ts st' src h ≤ ts st src h := by
  obtain ⟨-, -, hl⟩ := h1
  exact CoreSH.ts_tick_pure (lsView st) (lsView st') (gLeader st) (gLeader st')
    hl (gn st src) (gn st' src) h h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13

theorem mul_pred (a c : Nat) (h1 : a > 0) : (a - 1) * c + c = a * c := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  simp [Nat.add_mul]

theorem fAsks_mono {P1 P2 P4 : Type} (st st' : State P1 P2 P4)
    (h : NodeID) (h1 : LOk st ∧ LOk st' ∧ gLeader st' = gLeader st)
    (h2 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧ st'.nodes.length =
        st.nodes.length ∧ st'.nodes[h]!.isSome = true) (h3 : st'.time = st.time)
    (h4 : st'.nodes[h]!.get!.first.second.first.ledger.low ≥
        st.nodes[h]!.get!.first.second.first.ledger.low)
    (h5 : (∀ s : Nat, s < st.nodes[h]!.get!.first.second.first.ledger.low ∧
      Dafny.IMap.Mem st.extra.first.second.first.fetchreach (gLeader st, h, s) →
      Dafny.IMap.Mem st'.extra.first.second.first.fetchreach (gLeader st, h, s) ∧
        (st'.extra.first.second.first.fetchreach (gLeader st, h, s)).get! ≤
        (st.extra.first.second.first.fetchreach (gLeader st, h, s)).get!)) :
    fAsks st h ≠ ∅ → fAsks st' h ≠ ∅ ∧ gMin (fAsks st' h) ≤ gMin (fAsks st h) :=
  fAsks_mono_aux st st' h h1 h2 h3 h4 h5

theorem mc_castAt_b {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node) (k : NodeID × NodeID × SeqNum)
    (h1 : match mtr.base with
      | .local_ dest _ l => ¬ (match l with | .timeout _ => True | _ => False) ∧
        dest < mst.nodes.length ∧ mst.nodes[dest]! = some node
      | .global _ => False)
    (h2 : mst.extra.params.period > 0 ∧
        node.ledger.low % mst.extra.params.period = 0)
    (h3 : node.ledger.low ≤ node.ledger.exec ∧
      node.ledger.exec < node.ledger.low + mst.extra.params.period)
    (h4 :
      (match mtr.base with | .local_ dest _ _ => k.1 =
                            dest | .global _ => False) ∧
      k.2.2 = node.ledger.low + mst.extra.params.period)
    (h5 : (AbstractCore.nextNodeLocal pcall crypto codec mst mtr
        node).ledger.low = node.ledger.low)
    (h6 : (AbstractCore.nextNodeLocal pcall crypto codec mst mtr
        node).ledger.exec ≥ k.2.2) :
    AbstractCore.SendsVote mst mtr k := by
  obtain ⟨base, ab⟩ := mtr
  cases base with
  | global g => exact h1.elim
  | local_ d ctx l =>
  obtain ⟨hnt, hdl, hnd⟩ := h1
  have hN :=
      mcl_step_no_stab pcall crypto codec mst ⟨.local_ d ctx l, ab⟩ node hnt h5
  simp only at hN h4
  obtain ⟨hle, hlow, hge, hbd⟩ := hN
  obtain ⟨hp, hlo⟩ := h2
  obtain ⟨hk1, hk2⟩ := h4
  have hma :=
      mod_aligned node.ledger.low mst.extra.params.period node.ledger.exec
      ⟨hp, hlo, h3.1, h3.2⟩
  have hbm := LeafStep.boundary_mod node.ledger.low mst.extra.params.period ⟨hp, hlo⟩
  set l1 := (ExecutionLedger.step ctx.wellformed mst.extra.params.issuers
    mst.extra.params.period node.ledger (ctx.record) (ctx.run)).1 with hl1
  rw [hle] at h6
  have hb := hbd hp
  have heq : l1.exec = node.ledger.low + mst.extra.params.period := by
    unfold SeqNum at *; omega
  simp only [AbstractCore.SendsVote, hnd, Option.get!_some]
  refine ⟨hk1, Or.inl ?_⟩
  cases l with
  | timeout t => exact absurd trivial hnt
  | _ =>
    simp only [AbstractCore.castAt, ← hl1, ExecutionLedger.reaches]
    have hc : (decide (mst.extra.params.period > 0) && decide
        (l1.exec > node.ledger.exec) &&
        l1.exec % mst.extra.params.period == 0) = true ∧ l1.exec > l1.low := by
      rw [heq]; simp only [hbm, hlow]
      unfold SeqNum at *
      simp only [Bool.and_eq_true, decide_eq_true_eq,
          beq_self_eq_true, and_true]
      omega
    rw [LeafStep.gd_ite_t _ _ hc]
    simp only [Option.isSome_some, Option.get!_some, true_and, heq, hk2]

theorem nextAskA_pure {P1 P2 P4 : Type} (st st' : State P1 P2 P4) (src at_ : NodeID)
    (h1 : GBase st src at_ ∧ GBase st' src at_ ∧ gLeader st' = gLeader st)
    (h2 : st'.time = st.time ∧ st'.delay = st.delay ∧
        st'.extra.first.second.second.params = st.extra.first.second.second.params)
    (h3 : st'.nodes[gLeader st]!.get!.first.second.first.ledger.low =
        st.nodes[gLeader st]!.get!.first.second.first.ledger.low)
    (h4 : st.nodes[gLeader st]!.get!.first.second.first.ledger.exec ≤
        st'.nodes[gLeader st]!.get!.first.second.first.ledger.exec ∧
        st'.nodes[gLeader st]!.get!.first.second.first.ledger.exec < rb st)
    (h5 : dueBound st' (gLeader st) = dueBound st (gLeader st))
    (h6 : st.time ≤ dueBound st (gLeader st) + 1)
    (h7 : dueBound st (gLeader st) ≤ st.time +
        st.extra.first.second.second.params.duration + st.delay)
    (h8 : st.time ≤ gn st src ∧ gn st' src ≤ st.time + gp st)
    (h9 : LAsks st ∧ ¬ LAsks st' →
        st'.nodes[gLeader st]!.get!.first.second.first.ledger.exec >
        st.nodes[gLeader st]!.get!.first.second.first.ledger.exec)
    (h10 : ¬ LAsks st ∧ ¬ LAsks st' → gn st' src ≤ gn st src) :
    nextAskA st' src ≤ nextAskA st src := by
  obtain ⟨-, -, hl⟩ := h1
  exact CoreSH.nextAskA_pure (lsView st) (lsView st') (gLeader st) (gLeader st')
    hl (gn st src) (gn st' src) h2 h3 h4 h5 h6 h7 h8 h9 h10

theorem askX_msg_pure {P1 P2 P4 : Type} (st st' : State P1 P2 P4)
    (src at_ h : NodeID)
    (h1 : GBase st src at_ ∧ GBase st' src at_ ∧ gLeader st' = gLeader st)
    (h2 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧ st'.nodes.length =
        st.nodes.length ∧ st'.nodes[h]!.isSome = true)
    (h3 : st'.nodes[h]!.get!.first.second = st.nodes[h]!.get!.first.second)
    (h4 : st'.time = st.time ∧ st'.delay = st.delay ∧
        st'.extra.first.second.second.params = st.extra.first.second.second.params)
    (h5 : st'.nodes[gLeader st]!.get!.first.second.first.ledger.low =
        st.nodes[gLeader st]!.get!.first.second.first.ledger.low)
    (h6 : st.nodes[gLeader st]!.get!.first.second.first.ledger.exec ≤
        st'.nodes[gLeader st]!.get!.first.second.first.ledger.exec)
    (h7 : dueBound st' (gLeader st) = dueBound st (gLeader st))
    (h8 : st.time ≤ dueBound st (gLeader st) + 1)
    (h9 : let kv := (gLeader st, h, rb st)
      (Dafny.IMap.Mem st.extra.first.second.first.ckreach kv →
           Dafny.IMap.Mem st'.extra.first.second.first.ckreach kv ∧
           (st'.extra.first.second.first.ckreach kv).get! ≤
           (st.extra.first.second.first.ckreach kv).get!) ∧
      (¬ Dafny.IMap.Mem st.extra.first.second.first.ckreach kv ∧
          Dafny.IMap.Mem st'.extra.first.second.first.ckreach kv →
          (st'.extra.first.second.first.ckreach kv).get! ≤ st.time + st.delay))
    (h10 : (fAsks st h ≠ ∅ → fAsks st' h ≠ ∅ ∧ gMin (fAsks st' h) ≤
        gMin (fAsks st h)))
    (h11 : let kv := (gLeader st, h, rb st)
      st.nodes[gLeader st]!.get!.first.second.first.ledger.exec < rb st ∧
            rb st ≤ st'.nodes[gLeader st]!.get!.first.second.first.ledger.exec →
        Dafny.IMap.Mem st'.extra.first.second.first.ckreach kv ∧
          (st'.extra.first.second.first.ckreach kv).get! ≤ st.time + st.delay)
    (h12 : st'.nodes[gLeader st]!.get!.first.second.first.ledger.exec < rb st →
        nextAskA st' src ≤ nextAskA st src) :
    ts st' src h ≤ ts st src h := by
  obtain ⟨-, -, hl⟩ := h1
  have hGN : st.time ≤ gn st src := by
    have hr : ∀ raw : Nat, st.time ≤ (if raw > st.time then raw else st.time) :=
        fun raw => by
      split
      · rename_i hh; exact Nat.le_of_lt hh
      · exact Nat.le_refl _
    simp only [gn]; exact hr _
  exact CoreSH.askX_msg_pure (lsView st) (lsView st') (gLeader st) (gLeader st')
    hl (gn st src) (gn st' src) h (by simp only [lsView, h3]) h4 h5 h6 h7 h8 h9 h10 h11 h12 hGN

theorem ts_tick {P1 P2 P4 : Type} (st st' : State P1 P2 P4) (src at_ h : NodeID)
    (h1 : GoodTickRel st st') (h2 : GBase st src at_ ∧ GBase st' src at_)
    (h3 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true)
    (h4 : gLeader st' = gLeader st ∧ rb st' = rb st)
    (h5 : st.time ≤ dueBound st (gLeader st) + 1)
    (h6 : dueBound st' (gLeader st) = dueBound st (gLeader st))
    (h7 : gn st' src = gn st src) : ts st' src h = ts st src h := by
  obtain ⟨hn, hv, -, -, hd, ht, -, -, hck, hfr, -, -, -⟩ := h1
  have hc : st'.extra.first.second = st.extra.first.second := by rw [hv]
  rw [ts_core, ts_core]
  have hnd : (lsView st').nd = (lsView st).nd := by simp only [lsView, hn]
  exact CoreSH.ts_tick (lsView st) (lsView st') (gLeader st) (gLeader st') h4.1
    (gn st src) (gn st' src) h hnd (by simp only [lsView, hc]) hd ht hck hfr h5 h6 h7

theorem tsh_tick {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st st' : State P1 P2 P4) (src at_ : NodeID) (th : Nat)
    (h1 : RoundFactsSH wf pcall0 codec st src at_) (h2 : GoodTickRel st st')
    (h3 : GBase st' src at_) : tsh st' src th = tsh st src th := by
  have hrel := h2
  obtain ⟨hn, hv, -, -, hd, ht, -, -, -, -, -, hsr, -⟩ := h2
  obtain ⟨hg, hf, -, -, hb, hlok⟩ := rfsh_facts h1
  have hc : st'.extra.first.second = st.extra.first.second := by rw [hv]
  have hp : st'.extra.first.second.second.params =
      st.extra.first.second.second.params := by rw [hc]
  have hME : maxEpoch st' = maxEpoch st := by
    simp only [maxEpoch, hn]; exact maxEpoch_same_nodes st st' _ hn
  have hl : gLeader st' = gLeader st := by simp only [gLeader, hp, hn, hME]
  have hRB : rb st' = rb st := by simp only [rb, rLo, period, hl, hn, hp]
  have hDB : dueBound st' (gLeader st) = dueBound st (gLeader st) := by
    simp only [dueBound, hn, hc, hd]
  have hdb := dueBound_in st (gLeader st) ⟨hg, hf⟩ hlok
  have hGN : gn st' src = gn st src := by
    have hfr := hrel.2.2.2.2.2.2.2.2.2.1
    have hraw : hbNext st' (gLeader st) = hbNext st (gLeader st) := by
      simp only [hbNext, HbArmed, hbDl, hc, hDB, hd]; rfl
    have hge : hbNext st (gLeader st) ≥ st.time + 1 := by
      unfold hbNext
      split_ifs with ha
      · obtain ⟨⟨b, hm, hv⟩, -⟩ := hbDl_spec st (gLeader st) ha
        have := hfr _ hm
        rw [hv] at this
        unfold Time at *
        omega
      · have := hdb.1
        unfold Time at *
        omega
    simp only [gn, hl, hraw, ht]
    unfold Time at *
    split_ifs <;> omega
  have hTS : ∀ h, h ∈ cands st th → ts st' src h = ts st src h := by
    intro h hh
    simp only [cands, Finset.mem_filter, Finset.mem_range] at hh
    exact ts_tick st st' src at_ h hrel ⟨hb, h3⟩ ⟨hh.1, hh.2.1⟩
        ⟨hl, hRB⟩ hdb.1 hDB hGN
  simp only [ts_core, cands_core] at hTS
  rw [tsh_core, tsh_core]
  have hnd : (lsView st').nd = (lsView st).nd := by simp only [lsView, hn]
  have hal : (lsView st').alive = (lsView st).alive := by simp only [lsView, hn]
  have hsz : (lsView st').size = (lsView st).size := by simp only [lsView, hn]
  exact CoreSH.tsh_tick (lsView st) (lsView st') (gLeader st) (gLeader st') hl
    (gn st src) (gn st' src) th hnd hal hsz (by simp only [lsView, hc]) ht hsr hTS

open ProtocolDefinitions (View ViewProof)

set_option linter.unnecessarySeqFocus false

open Lean Elab Tactic Meta in
elab "gsh_natify" : tactic => do
  let names : List Name := [``Time, ``NodeID, ``SeqNum, ``Counter, ``View]
  let fix (e : Expr) : Expr := e.replace fun x =>
    match x with
    | .const n _ => if names.contains n then some (mkConst ``Nat) else none
    | _ => none
  liftMetaTactic fun g => do
    let mut g := g
    g ← g.replaceTargetDefEq (fix (← instantiateMVars (← g.getType)))
    for d in (← g.getDecl).lctx do
      if d.isImplementationDetail then continue
      let t := fix (← instantiateMVars d.type)
      if t != d.type then
        g ← g.replaceLocalDeclDefEq d.fvarId t
    return [g]

macro "gsh_omega" : tactic => `(tactic| (gsh_natify; omega))

theorem gsh_max2_le (a b c : Nat) (h1 : a ≤ c) (h2 : b ≤ c) : max2 a b ≤ c := by
  unfold max2; split_ifs <;> omega

theorem gsh_min2_le_left (a b : Nat) : min2 a b ≤ a := by
  unfold min2; split_ifs <;> omega

theorem gsh_min2_le_right (a b : Nat) : min2 a b ≤ b := by
  unfold min2; split_ifs <;> omega

theorem gsh_min2_ge (a b c : Nat) (h1 : c ≤ a) (h2 : c ≤ b) : c ≤ min2 a b := by
  unfold min2; split_ifs <;> omega

private theorem tick_eq {P1 P2 P4 : Type} (st st' : State P1 P2 P4)
    (h : GoodTickRel st st') : st' = { st with time := st.time + 1 } := by
  obtain ⟨hn, hv, hc, hs, hd, ht, -⟩ := h
  obtain ⟨s1, d1, t1, ⟨v1, c1⟩, n1⟩ := st'
  obtain ⟨s0, d0, t0, ⟨v0, c0⟩, n0⟩ := st
  simp only at hn hv hc hs hd ht
  subst hn hv hc hs hd ht
  rfl

private theorem tick_maxEpoch {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (t : Time) : maxEpoch { st with time := t } = maxEpoch st :=
  maxEpoch_same_nodes st { st with time := t } st.nodes.length rfl
private theorem tick_gLeader {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (t : Time) : gLeader { st with time := t } = gLeader st := by
  unfold gLeader; rw [tick_maxEpoch]
private theorem tick_rLo {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (t : Time) : rLo { st with time := t } = rLo st := by
  unfold rLo; rw [tick_gLeader]
private theorem tick_rb {P1 P2 P4 : Type} (st : State P1 P2 P4)
    (t : Time) : rb { st with time := t } = rb st := by
  unfold rb; rw [tick_rLo]; rfl
theorem gsh_max2_tick (x t : Nat) (h : t + 1 ≤ x) :
    max2 x (t + 1) = max2 x t := by
  unfold max2; split_ifs <;> omega

theorem asksKept_at {P2 Nonce P1 P4 : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (st st' : State P1 P2 P4) (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (h : NodeID) (h1 : LOk st ∧ gLeader st < mst.nodes.length)
    (h2 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
        h < mst.nodes.length ∧ mst.nodes[h]!.isSome = true)
    (h3 : match mtr.base with
      | .local_ dest _ _ => dest < mst.nodes.length ∧
          mst.nodes[dest]!.isSome = true
      | .global _ => False)
    (h4 : mst.extra = mergeX st.extra.first.second)
    (h5 : st'.extra.first.second.first.ckreach = AbstractCore.nextCkreach pcall
        crypto codec mst mtr)
    (h6 : st'.extra.first.second.first.fetchreach = AbstractCore.nextFetchreach
        pcall crypto codec mst mtr)
    (h7 : let l := gLeader st
      let lo := st.nodes[h]!.get!.first.second.first.ledger.low
      let evt := EnumeratedNetwork.transitionEvent crypto mtr.base
      (∀ c : Nat, 0 < c ∧ c ≤ lo → ¬ AbstractCore.DeliversVote pcall
          crypto mst mtr (l, h, c)) ∧
      ¬ (match mtr.base with
         | .local_ dest _ _ =>
           dest = h ∧
           (match evt with
            | .message msg _ => ∃ s : Nat, s < lo ∧
                pcall.fetch msg = some (l, s)
            | _ => False)
         | .global _ => False)) :
    AsksKept st st' h := by
  obtain ⟨hh, hhs, hhm, hhms⟩ := h2
  dsimp only at h7
  obtain ⟨hv, hf⟩ := h7
  constructor
  · rintro c ⟨hc0, hcl, hm⟩
    have :=
      (ck_kept pcall crypto codec mst mtr (gLeader st, h, c) h3 ⟨hhm, hhms⟩
      (hv c ⟨hc0, hcl⟩)).1
    simp only [h4, mergeX_ckreach] at this
    rw [h5]
    exact this hm
  · rintro s ⟨hsl, hm⟩
    have hn : ¬ (match mtr.base, EnumeratedNetwork.transitionEvent crypto mtr.base with
        | .local_ dest _ _, .message msg _ =>
          dest = (gLeader st, h, s).2.1 ∧ pcall.fetch msg =
              some ((gLeader st, h, s).1, (gLeader st, h, s).2.2)
        | _, _ => False) := by
      intro hc
      apply hf
      obtain ⟨base, ext⟩ := mtr
      cases base with
      | global g => exact hc.elim
      | local_ dest ctx lt =>
        cases lt <;> simp only [EnumeratedNetwork.transitionEvent] at hc ⊢
        exact ⟨hc.1, s, hsl, hc.2⟩
    have := (fetch_kept pcall crypto codec mst mtr (gLeader st, h, s) h3
        ⟨hhm, hhms⟩ hn).1
    simp only [h4, mergeX_fetchreach] at this
    rw [h6]
    exact this hm

theorem gsh_answered_insert_keep (ans : Dafny.Map NodeID (SeqNum × Time))
    (av l : NodeID) (v : SeqNum × Time) (hne : av ≠ l) :
    l ∈ ans.insert av v → l ∈ ans ∧ (ans.insert av v).get! l = ans.get! l := by
  intro hm
  rw [Dafny.Map.mem_insert] at hm
  refine ⟨hm.resolve_left (fun e => hne e.symm), ?_⟩
  unfold Dafny.Map.get!
  rw [Dafny.Map.get?_insert_of_ne _ _ _ _ (fun e => hne e.symm)]

theorem gsh_timeout_answered {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2) (dest : Nat)
    (c : CoreAPI.Context)
    (t : Time) (abs : AbstractCore.ExtraTransition P2)
    (node : AbstractCore.Node) :
    (AbstractCore.nextNodeLocal pcall crypto codec mst
      ⟨.local_ dest c (.timeout t), abs⟩ node).answered = node.answered := by
  simp only [AbstractCore.nextNodeLocal]
  split
  · rfl
  · simp only [AbstractCore.suspect]
    split_ifs <;> rfl

theorem aligned_above (a b p : Nat)
    (h1 : p > 0 ∧ a % p = 0 ∧ b % p = 0 ∧ a > b) : a ≥ b + p := by
  obtain ⟨hp, ha, hb, hab⟩ := h1
  have h1 := Nat.div_add_mod a p
  have h2 := Nat.div_add_mod b p
  rw [ha] at h1; rw [hb] at h2
  have hq : b / p < a / p := by
    by_contra hc
    have := Nat.mul_le_mul_left p (Nat.le_of_not_lt hc)
    omega
  have := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hq)
  rw [Nat.mul_succ] at this
  omega

theorem good_no_stop {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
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
    (h5 : CGVote st) :
    match qy with
    | some q =>
      let evt := EnumeratedNetwork.transitionEvent crypto tr.base
      ¬ ReplicatedLogServiceImplementation.stop q.second (stepTop codec evt q)
        (voting codec evt q) (maxEpoch st) = true
    | none => True := by
  rcases tr with ⟨base, abs⟩
  cases base with
  | global g => exact h1.elim
  | local_ d ctx l =>
  cases qy with
  | none => simp at h2
  | some q =>
  have hVK := good_voted_kept wf pcall0 cparams crypto codec st
    ⟨.local_ d ctx l, abs⟩ (some q) h4 h1 h2 h3 h5
  have hEP := ep_step wf pcall0 cparams crypto codec st ⟨.local_ d ctx l, abs⟩
    (some q) h1 h2 h3
  obtain ⟨-, ⟨-, -, -, -, -, qvh, -, eqv⟩⟩ :=
    query_parts wf pcall0 cparams crypto codec st d _ q h3 h1
  obtain ⟨⟨hlL, hlM, hlE⟩, hsome, hget⟩ := nodes_honest st
  obtain ⟨hmax, -⟩ := maxEpoch_is st d h1
  have hCV := h4.2.2.2.2.1.2.2.1
  have hEI : EpInvar pcall0 codec st := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := h4; exact h
  dsimp only at hEP hVK ⊢
  generalize hev :
      EnumeratedNetwork.transitionEvent crypto (EnumeratedNetwork.Transition.local_ d ctx l) =
      evt at hEP ⊢
  have hEcond : d < (eSt st).nodes.length ∧ (eSt st).nodes[d]!.isSome = true :=
    ⟨by rw [hlE]; exact h1.1, by rw [(hsome d h1.1).2.2]; exact h1.2⟩
  simp only [AbstractEpochs.QueryValid, ifHonest_eq_ite_get!, hEcond, and_self,
      ↓reduceIte] at eqv
  obtain ⟨-, hmv, -, -, -, -, hamp, hnow, -⟩ := eqv
  simp only [(hget d h1).2.2] at hmv
  have hvoted : ∀ v, v ∈ st.nodes[d]!.get!.second.voted → v < maxEpoch st := by
    intro v hv
    have := hEI.2.2.1 v d ⟨(hCV d v h1).2 hv, h1⟩
    have hne : v ≠ maxEpoch st := fun h => (h5 d h1).2 (by rw [← h]; exact hv)
    omega
  simp only [ReplicatedLogServiceImplementation.stop, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, not_or, not_and, not_le]
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · rw [hmv] at hs ⊢
    exact hvoted _ (good_maxVoted_in _ _ hs)
  · have hne : (voting codec evt q).get! ≠ maxEpoch st := by
      intro heq
      obtain ⟨hlen', hsome', -, hvot, -⟩ := hEP
      have hd' : d < (nextState wf pcall0 cparams crypto codec st
          ⟨.local_ d ctx l, abs⟩ (some q)).nodes.length ∧
          (nextState wf pcall0 cparams crypto codec st
          ⟨.local_ d ctx l, abs⟩ (some q)).nodes[d]!.isSome = true :=
        ⟨by rw [hlen']; exact h1.1, by rw [hsome' d h1.1]; exact h1.2⟩
      apply hVK.2 d hd'
      rw [hvot, hs]
      simp [heq]
    have hle : (voting codec evt q).get! ≤ maxEpoch st := by
      by_contra hgt
      simp only [not_le] at hgt
      revert hs hgt
      simp only [voting]
      split
      · next hw =>
        intro hs hgt
        simp only [Bool.and_eq_true] at hw
        have hw1 := hw.1
        simp only [wake] at hw1 hgt
        split_ifs at hgt hw1 with hc
        · simp only [Option.get!_some] at hgt
          have := hmax d h1
          have hq : q.first.second.second.epoch () =
              st.nodes[d]!.get!.first.second.second.epoch := qvh.1
          omega
        · simp at hw1
      · intro hs hgt
        rw [hnow] at hs hgt
        rw [hev] at hs hgt
        split at hs
        · split at hs
          · obtain ⟨h2, h2l, h2s, h2c⟩ :=
                (AbstractEpochs.honestCastAt_iff _ _).1 (hamp _ _ _ hs)
            simp only [↓reduceIte, *] at hgt
            rw [hlE] at h2l
            rw [(hsome h2 h2l).2.2] at h2s
            have := hEI.2.2.1 _ h2 ⟨h2c, h2l, h2s⟩
            omega
          · simp at hs
        · simp at hs
    omega

theorem cop_tick {P1 P2 P4 : Type} (st st' : State P1 P2 P4) (h : NodeID)
    (h1 : GoodTickRel st st' ∧ LOk st ∧ LOk st' ∧ gLeader st' = gLeader st) :
    cop st' h = cop st h := by
  obtain ⟨hT, hLOk, -, -⟩ := h1
  have hck := hT.2.2.2.2.2.2.2.2.1
  have hcl := hT.2.2.2.2.2.2.2.2.2.2.2.2
  obtain rfl := tick_eq st st' hT
  show CoreSH.cop (lsView { st with time := st.time + 1 })
      (gLeader { st with time := st.time + 1 }) h =
    CoreSH.cop (lsView st) (gLeader st) h
  rw [tick_gLeader]
  exact CoreSH.cop_tick (lsView st) (gLeader st) h hck (hcl (gLeader st) hLOk)

theorem vh_tick {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st st' : State P1 P2 P4) (h : NodeID)
    (h1 : GoodTickRel st st' ∧ LOk st ∧ LOk st' ∧ gLeader st' = gLeader st)
    (h2 : h < st.nodes.length ∧ st.nodes[h]!.isSome = true) :
    vh pcall0 codec st' h = vh pcall0 codec st h := by
  obtain ⟨hT, hLOk, -, -⟩ := h1
  have hck := hT.2.2.2.2.2.2.2.2.1
  have hfr := hT.2.2.2.2.2.2.2.2.2.1
  have hdr := hT.2.2.2.2.2.2.2.2.2.2.1
  have hsr := hT.2.2.2.2.2.2.2.2.2.2.2.1
  have hcl := hT.2.2.2.2.2.2.2.2.2.2.2.2
  obtain rfl := tick_eq st st' hT
  show CoreSH.vh (lsView { st with time := st.time + 1 })
      (gLeader { st with time := st.time + 1 })
      (DecOk pcall0 codec { st with time := st.time + 1 }) h =
    CoreSH.vh (lsView st) (gLeader st) (DecOk pcall0 codec st) h
  rw [tick_gLeader]
  exact CoreSH.vh_tick (lsView st) (gLeader st) (DecOk pcall0 codec st) h hck hfr
    hdr hsr (hcl (gLeader st) hLOk) (hcl h h2)

theorem trvb_tick {M P1 P2 P4 : Type} (pcall0 : PrePrivateCall M P1 P2 P4)
    (codec : Codec.Bytes (Message M)) (st st' : State P1 P2 P4)
    (h1 : GoodTickRel st st' ∧ LOk st ∧ LOk st' ∧ gLeader st' = gLeader st) :
    trvb pcall0 codec st' = trvb pcall0 codec st := by
  obtain ⟨hT, hLOk, hLOk', hL⟩ := h1
  have hV : ∀ h, h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
      vh pcall0 codec st' h = vh pcall0 codec st h :=
    fun h hh => vh_tick pcall0 codec st st' h ⟨hT, hLOk, hLOk', hL⟩ hh
  obtain rfl := tick_eq st st' hT
  unfold trvb
  congr 1
  apply Finset.image_congr
  intro h hh
  have := Finset.mem_filter.mp hh
  exact hV h ⟨Finset.mem_range.mp this.1, this.2⟩

theorem ta_tick {P1 P2 P4 : Type} (st st' : State P1 P2 P4) (src at_ : NodeID)
    (h1 : GoodTickRel st st' ∧ GBase st src at_ ∧ GBase st' src at_ ∧
        gLeader st' = gLeader st)
    (h2 : gn st' src = gn st src) : ta st' src = ta st src := by
  obtain ⟨hT, -, -, -⟩ := h1
  have hdl := hT.2.2.2.2.2.2.1
  obtain rfl := tick_eq st st' hT
  have hADl : aDl { st with time := st.time + 1 } = aDl st := by
    unfold aDl
    simp only [tick_gLeader, tick_rb, tick_maxEpoch]
    congr 1
    apply Finset.image_congr
    intro s hs
    have := hdl _ (Finset.mem_filter.mp hs).2.2.2.2
    exact gsh_max2_tick _ _ (by gsh_omega)
  have hAF : aFree { st with time := st.time + 1 } = aFree st := by
    unfold aFree; simp only [tick_gLeader, tick_rb, tick_maxEpoch]
  unfold ta
  simp only [hADl, hAF, h2, tick_gLeader]
  rfl

theorem round_tick {M P1 P2 P4 : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st st' : State P1 P2 P4) (src at_ : NodeID)
    (h1 : RoundFactsSH wf pcall0 codec st src at_)
    (h2 : GoodTickRel st st' ∧ GBase st' src at_) (h3 : gn st' src = gn st src) :
    roundD pcall0 codec st' src = roundD pcall0 codec st src := by
  obtain ⟨hT, hB'⟩ := h2
  have hTSH := fun th => tsh_tick wf pcall0 codec st st' src at_ th h1 hT hB'
  have hLOk : LOk st := gBase_lOk st src at_ h1.2.1
  have hLOk' : LOk st' := gBase_lOk st' src at_ hB'
  have hTRVB := trvb_tick pcall0 codec st st' ⟨hT, hLOk,
        hLOk', by obtain rfl := tick_eq st st' hT; exact tick_gLeader _ _⟩
  have hTA := ta_tick st st' src at_ ⟨hT, h1.2.1,
        hB', by obtain rfl := tick_eq st st' hT; exact tick_gLeader _ _⟩ h3
  obtain rfl := tick_eq st st' hT
  unfold roundD trv
  simp only [tick_rb, tick_gLeader, hTSH, hTRVB, hTA]
  rfl

end ReplicatedLogServiceRestriction
