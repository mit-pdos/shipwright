import Framework.Netaux.NetworkSimplification
import Framework.Principle.SimpleInductiveProof

open Runtime (NodeID Time)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)

namespace NetworkSimplification

theorem waitingDelay_spec {Node : Type} (st : EnumeratedNetwork.State Node) :
    (waitingDelay st).length = st.nodes.length := by
  simp [waitingDelay]

theorem waitingInit_spec {Node : Type} (st : EnumeratedNetwork.State Node) :
    (waitingInit st).length = st.nodes.length := by
  simp [waitingInit]

theorem donet_insert_mono (m : Dafny.Map NodeID Time)
    (dest time i : Nat) (hgt : dest ∉ m ∨ time > m.get! dest) (hi : i ∈ m) :
    i ∈ m.insert dest time ∧ m.get! i ≤ (m.insert dest time).get! i := by
  refine ⟨(Dafny.Map.mem_insert _ _ _ _).2 (Or.inr hi), ?_⟩
  simp only [Dafny.Map.get!, Dafny.Map.get?_insert_eq]
  split
  · subst_vars
    rcases hgt with h | h
    · exact absurd hi h
    · simp only [Dafny.Map.get!] at h
      simp only [Option.get!_some]
      exact le_of_lt h
  · exact le_refl _

theorem schedHandle_facts {Argument Nonce : Type} (sched : EnumeratedNetwork.Schedule)
    (trans : EnumeratedNetwork.Transition Argument Nonce) :
    (EnumeratedNetwork.schedHandle sched trans).time = sched.time ∧
    (EnumeratedNetwork.schedHandle sched trans).delay = sched.delay ∧
    (EnumeratedNetwork.schedHandle sched trans).pendingm ⊆ sched.pendingm ∧
    (∀ i ∈ sched.donet, i ∈ (EnumeratedNetwork.schedHandle sched trans).donet ∧
      sched.donet.get! i ≤ (EnumeratedNetwork.schedHandle sched trans).donet.get! i) := by
  unfold EnumeratedNetwork.schedHandle
  split
  · exact ⟨rfl, rfl, Finset.sdiff_subset, fun i hi => ⟨hi, le_refl _⟩⟩
  · split
    · split
      next hgt =>
        exact ⟨rfl, rfl, subset_refl _, fun i hi => donet_insert_mono
            _ _ _ _ hgt hi⟩
      · exact ⟨rfl, rfl, subset_refl _, fun i hi => ⟨hi, le_refl _⟩⟩
    · exact ⟨rfl, rfl, subset_refl _, fun i hi => ⟨hi, le_refl _⟩⟩
  · exact ⟨rfl, rfl, subset_refl _, fun i hi => ⟨hi, le_refl _⟩⟩

theorem schedTransmit_facts {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (sched : EnumeratedNetwork.Schedule)
    (transmits : Finset EnumeratedNetwork.Transmission) (src : Nat) :
    (EnumeratedNetwork.schedTransmit crypto addr sched transmits src).time = sched.time ∧
    (EnumeratedNetwork.schedTransmit crypto addr sched transmits src).delay = sched.delay ∧
    (EnumeratedNetwork.schedTransmit crypto addr sched transmits src).donet = sched.donet ∧
    (∀ evt ∈ (EnumeratedNetwork.schedTransmit crypto addr sched transmits src).pendingm,
      evt ∈ sched.pendingm ∨ evt.created = sched.time) := by
  unfold EnumeratedNetwork.schedTransmit
  split
  · refine ⟨rfl, rfl, rfl, fun evt hevt => ?_⟩
    simp only [Finset.mem_union] at hevt
    rcases hevt with h | h
    · exact Or.inl h
    · right
      simp only [EnumeratedNetwork.transmitMessages, Finset.mem_biUnion] at h
      obtain ⟨x, -, h⟩ := h
      split at h
      · simp only [Finset.mem_singleton] at h; subst h; rfl
      · simp at h
  · exact ⟨rfl, rfl, rfl, fun evt hevt => Or.inl hevt⟩

theorem nextState_facts {Node Context Nonce : Type}
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (handle : EnumeratedNetwork.Handler Node Context Nonce) (st : EnumeratedNetwork.State Node)
    (trans : EnumeratedNetwork.Transition Context Nonce) :
    (¬ (trans = .global .tick ∧ EnumeratedNetwork.TickOk st.sched st.nodes.length) →
      (EnumeratedNetwork.nextState crypto addr handle st trans).sched.time = st.sched.time) ∧
    (EnumeratedNetwork.nextState crypto addr handle st trans).sched.delay = st.sched.delay ∧
    (EnumeratedNetwork.nextState crypto addr handle st trans).nodes.length = st.nodes.length ∧
    (∀ i ∈ st.sched.donet,
      i ∈ (EnumeratedNetwork.nextState crypto addr handle st trans).sched.donet ∧
      st.sched.donet.get! i ≤
        (EnumeratedNetwork.nextState crypto addr handle st trans).sched.donet.get! i) ∧
    (∀ evt ∈ (EnumeratedNetwork.nextState crypto addr handle st trans).sched.pendingm,
      evt ∈ st.sched.pendingm ∨ evt.created = st.sched.time) := by
  unfold EnumeratedNetwork.nextState
  split
  next hnok =>
    split
    · obtain ⟨h1, h2, h3, h4⟩ := schedHandle_facts st.sched _
      exact ⟨fun _ => h1, h2, rfl, h4, fun evt hevt => Or.inl (h3 hevt)⟩
    · obtain ⟨h1, h2, h3, h4⟩ := schedHandle_facts st.sched _
      exact ⟨fun _ => h1, h2, rfl, h4, fun evt hevt => Or.inl (h3 hevt)⟩
    · exact ⟨fun _ => rfl, rfl, rfl, fun i hi => ⟨hi, le_refl _⟩,
          fun evt hevt => Or.inl hevt⟩
  next hok =>
    split
    next g _ _ =>
      cases g with
      | stabilize =>
        exact ⟨fun _ => rfl, rfl, rfl, fun i hi => ⟨hi, le_refl _⟩,
            fun evt hevt => Or.inl hevt⟩
      | tick =>
        refine ⟨fun h => ?_, rfl, rfl, fun i hi => ⟨hi, le_refl _⟩,
            fun evt hevt => Or.inl hevt⟩
        exfalso
        apply h
        refine ⟨rfl, ?_⟩
        have hok' := ‹EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.global .tick)›
        simpa [EnumeratedNetwork.TransitionOk] using hok'
      | noop =>
        exact ⟨fun _ => rfl, rfl, rfl, fun i hi => ⟨hi, le_refl _⟩,
            fun evt hevt => Or.inl hevt⟩
    next dest ctx l _ _ =>
      obtain ⟨h1, h2, h3, h4⟩ :=
          schedHandle_facts st.sched (EnumeratedNetwork.Transition.local_ dest ctx l)
      dsimp only
      generalize (handle _ _) = r
      obtain ⟨t1, t2, t3, t4⟩ := schedTransmit_facts crypto
        addr (EnumeratedNetwork.schedHandle st.sched (EnumeratedNetwork.Transition.local_ dest ctx l))
          r.2 dest
      refine ⟨fun _ => t1.trans h1, t2.trans h2, List.length_set ..,
        fun i hi => ?_, fun evt hevt => ?_⟩
      · rw [t3]; exact h4 i hi
      · rcases t4 evt hevt with h | h
        · exact Or.inl (h3 h)
        · exact Or.inr (h.trans h1)

theorem waitingInit_monotonic {Parameters Node Context Nonce : Type}
    (prog : EnumeratedNetwork.Program Parameters Node Context)
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (params : List (Option Parameters)) (st : EnumeratedNetwork.State Node)
    (trans : EnumeratedNetwork.Transition Context Nonce) : Partition.sub_
      (waitingInit ((EnumeratedNetwork.spec prog crypto addr params).next st trans))
      (waitingInit st) := by
  obtain ⟨-, -, hlen, hdon, -⟩ := nextState_facts crypto addr prog.handle st trans
  simp only [EnumeratedNetwork.spec, EnumeratedNetwork.next]
  rw [Partition.sub_iff]
  refine ⟨by simp [waitingInit, hlen], fun i h h' hi => ?_⟩
  simp only [waitingInit, Dafny.Seq.getElem_gen, decide_eq_true_eq] at hi ⊢
  exact fun hm => hi (hdon i hm).1

theorem waitingInit_none {Node : Type} (st : EnumeratedNetwork.State Node)
    (h : Partition.count (waitingInit st) = 0) (i : Nat)
    (hi : i < st.nodes.length) : i ∈ st.sched.donet := by
  by_contra hn
  have : Partition.count (waitingInit st) > 0 := (Partition.count1 _).2
      ⟨i, by simpa [waitingInit] using hi, by simp [waitingInit, hn]⟩
  omega

theorem waitingDelay_monotonic {Parameters Node Context Nonce : Type}
    (prog : EnumeratedNetwork.Program Parameters Node Context)
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (params : List (Option Parameters)) (st : EnumeratedNetwork.State Node)
    (trans : EnumeratedNetwork.Transition Context Nonce)
    (h1 : Partition.count (waitingInit st) = 0)
    (h2 : ¬ (trans = .global .tick ∧ EnumeratedNetwork.TickOk st.sched st.nodes.length)) :
    Partition.sub_
      (waitingDelay ((EnumeratedNetwork.spec prog crypto addr params).next st trans))
      (waitingDelay st) := by
  obtain ⟨htime, hdelay, hlen, hdon, -⟩ :=
      nextState_facts crypto addr prog.handle st trans
  have htime := htime h2
  simp only [EnumeratedNetwork.spec, EnumeratedNetwork.next]
  rw [Partition.sub_iff]
  refine ⟨by simp [waitingDelay, hlen], fun i h h' hi => ?_⟩
  simp only [waitingDelay, Dafny.Seq.getElem_gen, decide_eq_true_eq] at hi ⊢
  have hm := waitingInit_none st h1 i (by simpa [waitingDelay] using h')
  obtain ⟨-, hle⟩ := hdon i hm
  refine ⟨hm, ?_⟩
  rw [htime, hdelay] at hi
  exact lt_of_le_of_lt (Nat.add_le_add_right hle _) hi.2

theorem pendingDelay_monotonic {Parameters Node Context Nonce : Type}
    (prog : EnumeratedNetwork.Program Parameters Node Context)
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (params : List (Option Parameters)) (st : EnumeratedNetwork.State Node)
    (trans : EnumeratedNetwork.Transition Context Nonce)
    (h : ¬ (trans = .global .tick ∧ EnumeratedNetwork.TickOk st.sched st.nodes.length)) :
    pendingDelay ((EnumeratedNetwork.spec prog crypto addr params).next st trans) ⊆
      pendingDelay st := by
  obtain ⟨htime, hdelay, hlen, -, hpend⟩ :=
      nextState_facts crypto addr prog.handle st trans
  have htime := htime h
  simp only [EnumeratedNetwork.spec, EnumeratedNetwork.next]
  intro evt hevt
  simp only [pendingDelay, Finset.mem_filter] at hevt ⊢
  obtain ⟨hp, hd, hc⟩ := hevt
  rw [htime, hdelay] at hc
  rw [hlen] at hd
  rcases hpend evt hp with hp' | hp'
  · exact ⟨hp', hd, hc⟩
  · omega

theorem waiting_empty_tickOk {Node : Type} (st : EnumeratedNetwork.State Node)
    (h1 : (pendingDelay st).card = 0)
    (h2 : Partition.count (waitingInit st) = 0)
    (h3 : Partition.count (waitingDelay st) = 0) :
    EnumeratedNetwork.TickOk st.sched st.nodes.length := by
  constructor
  · intro evt ⟨hp, hd⟩
    by_contra hlt
    have hin : evt ∈ pendingDelay st := by
      simp only [pendingDelay, Finset.mem_filter]
      exact ⟨hp, hd, Nat.lt_of_not_le hlt⟩
    rw [Finset.card_eq_zero] at h1
    simp [h1] at hin
  · rintro id ⟨-, hid⟩
    have hm := waitingInit_none st h2 id hid
    refine ⟨hm, ?_⟩
    by_contra hlt
    have : Partition.count (waitingDelay st) > 0 :=
      (Partition.count1 _).2 ⟨id, by simpa [waitingDelay] using hid,
        by simp only [waitingDelay, Dafny.Seq.getElem_gen,
                      decide_eq_true_eq]; exact ⟨hm, Nat.lt_of_not_le hlt⟩⟩
    omega

theorem next_sched {Node Context Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (handle : EnumeratedNetwork.Handler Node Context Nonce) (st : EnumeratedNetwork.State Node)
    (trans : EnumeratedNetwork.Transition Context Nonce) :
    (EnumeratedNetwork.next crypto addr handle st trans).sched =
      EnumeratedNetwork.schedHandle st.sched trans ∨
    (∃ buf src, (EnumeratedNetwork.next crypto addr handle st trans).sched =
      EnumeratedNetwork.schedTransmit crypto addr (EnumeratedNetwork.schedHandle st.sched trans) buf src) ∨
    (trans = .global .stabilize ∧ (EnumeratedNetwork.next crypto addr handle st trans).sched =
        { st.sched with stable := true }) ∨
    (trans = .global .tick ∧ EnumeratedNetwork.TickOk st.sched st.nodes.length ∧
      (EnumeratedNetwork.next crypto addr handle st trans).sched =
        { st.sched with time := st.sched.time + 1 }) := by
  rcases trans with g | ⟨dest, ctx, l⟩
  · cases g
    · by_cases h : EnumeratedNetwork.TransitionOk st
          (EnumeratedNetwork.Transition.global (Context := Context)
              (Nonce := Nonce) .stabilize)
      · simp [EnumeratedNetwork.next, EnumeratedNetwork.nextState, h]
      · simp [EnumeratedNetwork.next, EnumeratedNetwork.nextState, h, EnumeratedNetwork.schedHandle]
    · by_cases h : EnumeratedNetwork.TransitionOk st
          (EnumeratedNetwork.Transition.global (Context := Context)
              (Nonce := Nonce) .tick)
      · simp only [EnumeratedNetwork.TransitionOk] at h
        simp [EnumeratedNetwork.next, EnumeratedNetwork.nextState, EnumeratedNetwork.TransitionOk, h]
      · simp [EnumeratedNetwork.next, EnumeratedNetwork.nextState, h, EnumeratedNetwork.schedHandle]
    · by_cases h : EnumeratedNetwork.TransitionOk st
          (EnumeratedNetwork.Transition.global (Context := Context)
              (Nonce := Nonce) .noop)
      · simp [EnumeratedNetwork.next, EnumeratedNetwork.nextState, h, EnumeratedNetwork.schedHandle]
      · simp [EnumeratedNetwork.next, EnumeratedNetwork.nextState, h, EnumeratedNetwork.schedHandle]
  · by_cases h : EnumeratedNetwork.TransitionOk st
        (EnumeratedNetwork.Transition.local_ (Nonce := Nonce) dest ctx l)
    · right; left
      simp only [EnumeratedNetwork.next, EnumeratedNetwork.nextState, h,
          not_true_eq_false, dite_false]
      exact ⟨_, _, rfl⟩
    · left
      cases l <;> simp [EnumeratedNetwork.next, EnumeratedNetwork.nextState, h, EnumeratedNetwork.schedHandle]

theorem schedHandle_time {Context Nonce : Type} (s : EnumeratedNetwork.Schedule)
    (trans : EnumeratedNetwork.Transition Context Nonce) :
      (EnumeratedNetwork.schedHandle s trans).time = s.time := by
  unfold EnumeratedNetwork.schedHandle
  split
  · rfl
  · split
    · split <;> rfl
    · rfl
  · rfl

theorem schedTransmit_time {Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (s : EnumeratedNetwork.Schedule) (buf : Buffer) (src : Nat) :
    (EnumeratedNetwork.schedTransmit crypto addr s buf src).time = s.time ∧
    (EnumeratedNetwork.schedTransmit crypto addr s buf src).donet = s.donet := by
  unfold EnumeratedNetwork.schedTransmit; split <;> exact ⟨rfl, rfl⟩

theorem next_time {Node Context Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (handle : EnumeratedNetwork.Handler Node Context Nonce) (st : EnumeratedNetwork.State Node)
    (trans : EnumeratedNetwork.Transition Context Nonce)
    (h : ¬ (trans = .global .tick ∧ EnumeratedNetwork.TickOk st.sched st.nodes.length)) :
    (EnumeratedNetwork.next crypto addr handle st trans).sched.time = st.sched.time := by
  rcases next_sched crypto addr handle st
      trans with h1 | ⟨buf, src, h1⟩ | ⟨_, h1⟩ | ⟨h2, h3, _⟩
  · rw [h1, schedHandle_time]
  · rw [h1, (schedTransmit_time _ _ _ _ _).1, schedHandle_time]
  · rw [h1]
  · exact absurd ⟨h2, h3⟩ h

theorem next_donet {Node Context Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (handle : EnumeratedNetwork.Handler Node Context Nonce) (st : EnumeratedNetwork.State Node)
    (trans : EnumeratedNetwork.Transition Context Nonce) :
    (EnumeratedNetwork.next crypto addr handle st trans).sched.donet =
      (EnumeratedNetwork.schedHandle st.sched trans).donet := by
  rcases next_sched crypto addr handle st
      trans with h1 | ⟨buf, src, h1⟩ | ⟨h2, h1⟩ | ⟨h2, _, h1⟩
  · rw [h1]
  · rw [h1, (schedTransmit_time _ _ _ _ _).2]
  · subst h2; rw [h1]; rfl
  · subst h2; rw [h1]; rfl

theorem next_pendingm {Node Context Nonce : Type} (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (handle : EnumeratedNetwork.Handler Node Context Nonce) (st : EnumeratedNetwork.State Node)
    (trans : EnumeratedNetwork.Transition Context Nonce) (e : EnumeratedNetwork.MessageEvent)
    (he : e ∈ (EnumeratedNetwork.next crypto addr handle st trans).sched.pendingm) :
    e ∈ (EnumeratedNetwork.schedHandle st.sched trans).pendingm ∨
      e.created = st.sched.time := by
  rcases next_sched crypto addr handle st
      trans with h1 | ⟨buf, src, h1⟩ | ⟨h2, h1⟩ | ⟨h2, _, h1⟩
  · rw [h1] at he; exact Or.inl he
  · rw [h1] at he
    unfold EnumeratedNetwork.schedTransmit at he
    split at he
    · simp only [Finset.mem_union] at he
      rcases he with he | he
      · exact Or.inl he
      · right
        simp only [EnumeratedNetwork.transmitMessages, Finset.mem_biUnion] at he
        obtain ⟨x, -, he⟩ := he
        split at he
        · simp only [Finset.mem_singleton] at he; subst he
          exact schedHandle_time _ _
        · simp at he

    · exact Or.inl he
  · subst h2; rw [h1] at he; exact Or.inl he
  · subst h2; rw [h1] at he; exact Or.inl he

theorem schedHandle_message_fair {Node Context Nonce : Type}
    (st : EnumeratedNetwork.State Node)
    (trans : EnumeratedNetwork.Transition Context Nonce) (mevt : EnumeratedNetwork.MessageEvent)
    (h : EnumeratedNetwork.Fair (.messageF mevt) st trans) :
    mevt ∉ (EnumeratedNetwork.schedHandle st.sched trans).pendingm := by
  rcases trans with g | ⟨dest, ctx, l⟩
  · exact h.elim
  · cases l with
    | message created src msg presigs =>
      obtain ⟨_, h1, h2, h3, h4, h5⟩ := h
      simp only [EnumeratedNetwork.schedHandle, Finset.mem_sdiff, Finset.mem_singleton,
          not_and, not_not]
      intro _
      subst h1 h2 h3 h4
      rw [h5]
    | _ => exact h.elim

theorem schedHandle_timeout_fair {Node Context Nonce : Type}
    (st : EnumeratedNetwork.State Node)
    (trans : EnumeratedNetwork.Transition Context Nonce) (d : Nat)
    (h : EnumeratedNetwork.Fair (.timeoutF d) st trans) :
    ∃ t, trans ∈
      { tr | ∃ ctx, tr = EnumeratedNetwork.Transition.local_ d ctx (.timeout t) } ∧
      t ≤ st.sched.time ∧ (d ∈ st.sched.donet → t > st.sched.donet.get! d) ∧
      d ∈ (EnumeratedNetwork.schedHandle st.sched trans).donet ∧
      (EnumeratedNetwork.schedHandle st.sched trans).donet.get! d = t := by
  rcases trans with g | ⟨dest, ctx, l⟩
  · exact h.elim
  · cases l with
    | timeout t =>
      obtain ⟨rfl, _, h2, h3⟩ := h
      refine ⟨t, ⟨ctx, rfl⟩, h2, h3, ?_⟩
      have h4 : dest ∉ st.sched.donet ∨ t > st.sched.donet.get! dest := by
        by_cases hd : dest ∈ st.sched.donet
        · exact Or.inr (h3 hd)
        · exact Or.inl hd
      simp only [EnumeratedNetwork.schedHandle, h2, h4, ↓reduceIte]
      simp [Dafny.Map.get!]
    | _ => exact h.elim

theorem schedHandle_timeout_unfair {Node Context Nonce : Type}
    (st : EnumeratedNetwork.State Node)
    (trans : EnumeratedNetwork.Transition Context Nonce) (d : Nat)
    (hd : d < st.nodes.length)
    (hin : d ∈ st.sched.donet) (h : ¬ EnumeratedNetwork.Fair (.timeoutF d) st trans) :
    (EnumeratedNetwork.schedHandle st.sched trans).donet.get! d =
      st.sched.donet.get! d := by
  rcases trans with g | ⟨dest, ctx, l⟩
  · rfl
  · cases l with
    | timeout t =>
      simp only [EnumeratedNetwork.schedHandle]
      split
      · split
        next h1 h2 =>
          by_cases hdd : dest = d
          · subst hdd
            exfalso; apply h
            refine ⟨rfl, hd, h1, fun _ => ?_⟩
            rcases h2 with h2 | h2
            · exact absurd hin h2
            · exact h2
          · simp [Dafny.Map.get!, Dafny.Map.get?_insert_of_ne _ _ _
                _ (Ne.symm hdd)]
        · rfl
      · rfl
    | _ => rfl

theorem less_iff (a b : Nat × Nat × Nat) : Orders.NatNatThen Orders.Nat_ a b ↔
      a.1 < b.1 ∨ a.1 = b.1 ∧
        (a.2.1 < b.2.1 ∨ a.2.1 = b.2.1 ∧ a.2.2 < b.2.2) := by
  simp [Orders.NatNatThen, Orders.NatThenN, Orders.NatThen,
    Orders.NatThenLess, Orders.Nat_, Order.NatLess]

theorem pick_mem {T : Type} [Inhabited T] (xs : Finset T) (h : xs.card > 0) :
    (Set_.pick xs).get! ∈ xs := by
  simp only [Set_.pick, h, dite_true, Option.get!_some]
  exact Classical.choose_spec (Finset.card_pos.mp h)

theorem find_true (w : List Bool) (h : Partition.count w > 0) :
    ∃ hl : SeqUtil.find w < w.length, w[SeqUtil.find w] = true := by
  obtain ⟨i, hi, hv⟩ := (Partition.count1 w).1 h
  have hle : SeqUtil.find w ≤ i := by
    by_contra hc
    have := SeqUtil.find_at w i (by omega)
    simp [hv] at this
  have hl : SeqUtil.find w < w.length := by omega
  exact ⟨hl, (SeqUtil.find_spec w).2 hl⟩

theorem measure_tick3 {Node : Type} (st : EnumeratedNetwork.State Node)
    (h : (pendingDelay st).card > 0) : measure_ .tickF st =
      ((3, (pendingDelay st).card, 0),
          .messageF (Set_.pick (pendingDelay st)).get!) := by
  simp only [measure_, h, ↓reduceIte]

theorem measure_tick2 {Node : Type} (st : EnumeratedNetwork.State Node)
    (h1 : (pendingDelay st).card = 0)
    (h2 : Partition.count (waitingInit st) > 0) : measure_ .tickF st =
      ((2, Partition.count (waitingInit st), 0),
          .timeoutF (SeqUtil.find (waitingInit st))) := by
  simp only [measure_, h1, h2, ↓reduceIte, gt_iff_lt, lt_self_iff_false]

theorem measure_tick1 {Node : Type} (st : EnumeratedNetwork.State Node)
    (h1 : (pendingDelay st).card = 0)
    (h2 : Partition.count (waitingInit st) = 0)
    (h3 : Partition.count (waitingDelay st) > 0) :
    let dest := SeqUtil.find (waitingDelay st)
    let check := dest ∈ st.sched.donet ∧
      st.sched.donet.get! dest < st.sched.time
    let left := if check then st.sched.time - st.sched.donet.get! dest else 0
    measure_ .tickF st =
                                                                             ((1, Partition.count (waitingDelay st), left), .timeoutF dest) := by
  simp only [measure_, h1, h2, h3, ↓reduceIte, gt_iff_lt, lt_self_iff_false]

theorem measure_tick0 {Node : Type} (st : EnumeratedNetwork.State Node)
    (h1 : (pendingDelay st).card = 0)
    (h2 : Partition.count (waitingInit st) = 0)
    (h3 : Partition.count (waitingDelay st) = 0) :
    measure_ .tickF st = ((0, 0, 0), .tickF) := by
  simp only [measure_, h1, h2, h3, ↓reduceIte, gt_iff_lt, lt_self_iff_false]

theorem presigs_of {Nonce : Type} (sigs : List LazySignature) (nonce : Nonce) :
    EnumeratedNetwork.presigsMessages (sigs.map (fun s => (s, nonce))) = sigs := by
  apply List.ext_getElem <;> simp [EnumeratedNetwork.presigsMessages, Dafny.Seq.gen]

theorem terminal_fair_of {Node Context Nonce : Type} (task : EnumeratedNetwork.Task)
    (st : EnumeratedNetwork.State Node) (trans tr0 : EnumeratedNetwork.Transition Context Nonce)
    (h : TerminalSpec.Fair EnumeratedNetwork.Fair task st trans)
    (h0 : EnumeratedNetwork.Fair task st tr0) : EnumeratedNetwork.Fair task st trans := by
  rcases h with h | h
  · exact h
  · exact absurd h0 (h tr0)

theorem timeout_witness {Node Context Nonce : Type} [Nonempty Context]
    (st : EnumeratedNetwork.State Node) (d : Nat) (hd : d < st.nodes.length)
    (ht : d ∈ st.sched.donet → st.sched.time > st.sched.donet.get! d) :
    ∃ tr0 : EnumeratedNetwork.Transition Context Nonce,
      EnumeratedNetwork.Fair (.timeoutF d) st tr0 := by
  by_cases hin : d ∈ st.sched.donet
  · have := ht hin
    refine
        ⟨.local_ d Classical.ofNonempty (.timeout (st.sched.donet.get! d + 1)),
        ?_⟩
    simp only [EnumeratedNetwork.Fair]
    refine ⟨trivial, hd, ?_, fun _ => ?_⟩ <;> unfold Time at * <;> omega
  · refine ⟨.local_ d Classical.ofNonempty (.timeout 0), ?_⟩
    simp only [EnumeratedNetwork.Fair]
    exact ⟨trivial, hd, Nat.zero_le _, fun h => absurd h hin⟩

theorem message_witness {Node Context Nonce : Type} [Nonempty Context]
    [Nonempty Nonce] (st : EnumeratedNetwork.State Node) (e : EnumeratedNetwork.MessageEvent)
    (he : e ∈ st.sched.pendingm) :
    ∃ tr0 : EnumeratedNetwork.Transition Context Nonce,
      EnumeratedNetwork.Fair (.messageF e) st tr0 :=
  ⟨.local_ e.dest Classical.ofNonempty (.message e.created e.src e.msg
      (e.sigs.map (fun s => (s, (Classical.ofNonempty : Nonce))))),
    he, rfl, rfl, rfl, rfl, presigs_of _ _⟩

theorem fair_other {Node Context Nonce : Type} [Nonempty Context]
    [Nonempty Nonce] (atask : EnumeratedNetwork.Task) (st : EnumeratedNetwork.State Node)
    (trans : EnumeratedNetwork.Transition Context Nonce) (htask : atask ≠ .tickF)
    (h : TerminalSpec.Fair EnumeratedNetwork.Fair atask st trans) :
    SimpleNetwork.Fair atask st trans := by
  cases atask with
  | stabilizeF => exact terminal_fair_of _ _ _ (.global .stabilize) h trivial
  | tickF => exact absurd rfl htask
  | timeoutF d =>
    rintro ⟨hd, ht⟩
    obtain ⟨tr0, h0⟩ :=
        timeout_witness (Context := Context) (Nonce := Nonce) st d hd ht
    have hf := terminal_fair_of _ _ _ _ h h0
    rcases trans with g | ⟨dest, ctx, l⟩
    · exact hf.elim
    · cases l with
      | timeout t => exact ⟨hf.1, hf.2.2.1, hf.2.2.2⟩
      | _ => exact hf.elim
  | messageF e =>
    intro he
    obtain ⟨tr0, h0⟩ :=
        message_witness (Context := Context) (Nonce := Nonce) st e he
    have hf := terminal_fair_of _ _ _ _ h h0
    rcases trans with g | ⟨dest, ctx, l⟩
    · exact hf.elim
    · cases l with
      | message created src msg presigs => exact hf.2
      | _ => exact hf.elim

theorem measure_tick_fst {Node : Type} (st : EnumeratedNetwork.State Node) :
    (measure_ .tickF st).1 =
      if (pendingDelay st).card > 0 then (3, (pendingDelay st).card, 0)
      else if Partition.count (waitingInit st) > 0 then (2, Partition.count
                                                         (waitingInit st), 0)
      else if Partition.count (waitingDelay st) > 0 then
        (1, Partition.count (waitingDelay st), (measure_ .tickF st).1.2.2)
      else (0, 0, 0) := by
  simp only [measure_]
  split_ifs <;> rfl

theorem waitingInit_get {Node : Type} (st : EnumeratedNetwork.State Node) (i : Nat) :
    (waitingInit st)[i]? =
      if i <
        st.nodes.length then some (decide (i ∉ st.sched.donet)) else none := by
  simp [waitingInit, Dafny.Seq.gen, List.getElem?_ofFn]
  split_ifs <;> simp

theorem waitingDelay_get {Node : Type} (st : EnumeratedNetwork.State Node) (i : Nat) :
    (waitingDelay st)[i]? =
      if i < st.nodes.length then some (decide (i ∈ st.sched.donet ∧
        st.sched.donet.get! i + st.sched.delay < st.sched.time)) else none := by
  simp [waitingDelay, Dafny.Seq.gen, List.getElem?_ofFn]
  split_ifs <;> simp

theorem pendingDelay_mem {Node : Type} (st : EnumeratedNetwork.State Node)
    (e : EnumeratedNetwork.MessageEvent) :
    e ∈ pendingDelay st ↔ e ∈ st.sched.pendingm ∧ e.dest < st.nodes.length ∧
      e.created + st.sched.delay < st.sched.time := by
  simp [pendingDelay]

theorem soundness_tick {Parameters Node Context Nonce : Type} [Nonempty Context]
    [Nonempty Nonce] (prog : EnumeratedNetwork.Program Parameters Node Context)
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (params : List (Option Parameters)) (st : EnumeratedNetwork.State Node)
    (trans : EnumeratedNetwork.Transition Context Nonce) (htick :
        ¬ (trans = .global .tick ∧ EnumeratedNetwork.TickOk st.sched st.nodes.length)) :
    Orders.NatNatThen Orders.Nat_
        (measure_ .tickF ((EnumeratedNetwork.spec prog crypto addr params).next st trans)).1
        (measure_ .tickF st).1 ∨
      (¬ TerminalSpec.Fair EnumeratedNetwork.Fair (measure_ .tickF st).2 st trans ∧
        (measure_ .tickF st).1 = (measure_ .tickF
              ((EnumeratedNetwork.spec prog crypto addr params).next st trans)).1 ∧
        (measure_ .tickF st).2 = (measure_ .tickF
              ((EnumeratedNetwork.spec prog crypto addr params).next st trans)).2) := by
  have hW0 := waitingInit_monotonic prog crypto addr params st trans
  have hP := pendingDelay_monotonic prog crypto addr params st trans htick
  have hW0c := Partition.less_eq _ _ hW0
  have hPc := Finset.card_le_card hP
  have htime := next_time crypto addr prog.handle st trans htick
  have hdonet := next_donet crypto addr prog.handle st trans
  generalize hst' : (EnumeratedNetwork.spec prog crypto addr params).next st trans = st' at *
  have hst'' : EnumeratedNetwork.next crypto addr prog.handle st trans = st' := hst'
  rw [hst''] at htime hdonet
  by_cases hPpos : (pendingDelay st).card > 0
  ·
    rw [measure_tick3 st hPpos]
    have hevt := pick_mem _ hPpos
    set evt := (Set_.pick (pendingDelay st)).get! with hevtdef
    have hevt' := (pendingDelay_mem st evt).1 hevt
    have hlt : (pendingDelay st').card < (pendingDelay st).card →
        Orders.NatNatThen Orders.Nat_ (measure_ .tickF st').1
          (3, (pendingDelay st).card, 0) := by
      intro hlt
      rw [less_iff, measure_tick_fst st']
      split_ifs <;> simp; omega
    by_cases hf : TerminalSpec.Fair EnumeratedNetwork.Fair (.messageF evt) st trans
    · left
      obtain ⟨tr0, h0⟩ :=
          message_witness (Context := Context) (Nonce := Nonce) st evt hevt'.1
      have hf' := terminal_fair_of _ _ _ _ hf h0
      have hnot : evt ∉ pendingDelay st' := by
        intro hin
        have hin' := ((pendingDelay_mem st' evt).1 hin).1
        rw [← hst''] at hin'
        rcases next_pendingm crypto addr prog.handle st trans evt hin' with h1 | h1
        · exact schedHandle_message_fair st trans evt hf' h1
        · have := hevt'.2.2; unfold Time at *; omega
      apply hlt
      apply Finset.card_lt_card
      exact Finset.ssubset_iff_subset_ne.2 ⟨hP, fun h => hnot (h ▸ hevt)⟩
    · by_cases hPP : pendingDelay st' = pendingDelay st
      · right
        rw [measure_tick3 st' (hPP ▸ hPpos), hPP]
        exact ⟨hf, rfl, rfl⟩
      · left
        exact hlt
            (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hP, hPP⟩))
  have hP0 : (pendingDelay st).card = 0 := by omega
  have hP0' : (pendingDelay st').card = 0 := by omega
  have hW0s := waitingInit_spec st
  have hW0s' := waitingInit_spec st'
  by_cases hW0pos : Partition.count (waitingInit st) > 0
  ·
    rw [measure_tick2 st hP0 hW0pos]
    obtain ⟨hl, hv⟩ := find_true _ hW0pos
    set dest := SeqUtil.find (waitingInit st) with hdestdef
    have hdl : dest < st.nodes.length := by omega
    have hget := waitingInit_get st dest
    rw [List.getElem?_eq_getElem hl, hv] at hget
    simp only [hdl, ↓reduceIte] at hget
    have hnin : dest ∉ st.sched.donet := by simpa using hget
    by_cases hWW : waitingInit st' = waitingInit st
    · right
      rw [measure_tick2 st' hP0' (hWW ▸ hW0pos), hWW]
      refine ⟨fun hf => ?_, rfl, rfl⟩
      obtain ⟨tr0, h0⟩ :=
        timeout_witness (Context := Context) (Nonce := Nonce) st dest hdl
        (fun h => absurd h hnin)
      have hf' := terminal_fair_of _ _ _ _ hf h0
      obtain ⟨t, _, _, _, hin, _⟩ := schedHandle_timeout_fair st trans dest hf'
      rw [← hdonet] at hin
      have hget' := waitingInit_get st' dest
      rw [hWW, List.getElem?_eq_getElem hl, hv] at hget'
      split_ifs at hget' with h
      simp [hin] at hget'
    · left
      have hlt := Partition.less _ _ hW0 hWW
      rw [less_iff, measure_tick_fst st']
      split_ifs <;> simp <;> omega
  have hW00 : Partition.count (waitingInit st) = 0 := by omega
  have hW00' : Partition.count (waitingInit st') = 0 := by omega
  have hW := waitingDelay_monotonic prog crypto addr params st trans hW00 htick
  rw [hst'] at hW
  have hWc := Partition.less_eq _ _ hW
  have hWs := waitingDelay_spec st
  have hWs' := waitingDelay_spec st'
  by_cases hWpos : Partition.count (waitingDelay st) > 0
  ·
    rw [measure_tick1 st hP0 hW00 hWpos]
    obtain ⟨hl, hv⟩ := find_true _ hWpos
    set dest := SeqUtil.find (waitingDelay st) with hdestdef
    have hdl : dest < st.nodes.length := by omega
    have hget := waitingDelay_get st dest
    rw [List.getElem?_eq_getElem hl, hv] at hget
    simp only [hdl, ↓reduceIte] at hget
    have hin : dest ∈ st.sched.donet ∧
        st.sched.donet.get! dest + st.sched.delay <
          st.sched.time := by simpa using hget
    have hcheck : dest ∈ st.sched.donet ∧
        st.sched.donet.get! dest < st.sched.time := by
      refine ⟨hin.1, ?_⟩
      have := hin.2; unfold Time at *; omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcheck)]
    by_cases hWW : waitingDelay st' = waitingDelay st
    · have hget' := waitingDelay_get st' dest
      rw [hWW, List.getElem?_eq_getElem hl, hv] at hget'
      split_ifs at hget' with hdl'
      have hin' : dest ∈ st'.sched.donet ∧
          st'.sched.donet.get! dest + st'.sched.delay <
            st'.sched.time := by simpa using hget'
      have hcheck' : dest ∈ st'.sched.donet ∧
          st'.sched.donet.get! dest < st'.sched.time := by
        refine ⟨hin'.1, ?_⟩
        have := hin'.2; unfold Time at *; omega
      rw [measure_tick1 st' hP0' hW00' (hWW ▸ hWpos)]
      simp only [hWW, ← hdestdef]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcheck')]
      by_cases hf : TerminalSpec.Fair EnumeratedNetwork.Fair (.timeoutF dest) st trans
      · left
        obtain ⟨tr0, h0⟩ :=
          timeout_witness (Context := Context) (Nonce := Nonce) st dest hdl
          (fun _ => hcheck.2)
        have hf' := terminal_fair_of _ _ _ _ hf h0
        obtain ⟨t, _, ht1, ht2, _, ht3⟩ :=
            schedHandle_timeout_fair st trans dest hf'
        rw [← hdonet] at ht3
        have := ht2 hin.1
        have := hcheck.2
        rw [less_iff, ht3, htime]
        simp only [lt_self_iff_false, true_and, false_or]
        unfold Time at *
        omega
      · right
        have hu := schedHandle_timeout_unfair st trans dest hdl hin.1
            (fun h => hf (Or.inl h))
        rw [← hdonet] at hu
        refine ⟨hf, ?_, trivial⟩
        rw [hu, htime]
    · left
      have hlt := Partition.less _ _ hW hWW
      rw [less_iff, measure_tick_fst st']
      split_ifs <;> simp <;> omega
  ·
    have hW0' : Partition.count (waitingDelay st) = 0 := by omega
    have hok := waiting_empty_tickOk st hP0 hW00 hW0'
    rw [measure_tick0 st hP0 hW00 hW0', measure_tick0 st' hP0' hW00' (by omega)]
    right
    refine ⟨fun hf => ?_, rfl, rfl⟩
    have hf' := terminal_fair_of (Context := Context) (Nonce := Nonce) _ _ _
      (.global .tick) hf trivial
    rcases trans with ⟨_ | _ | _⟩ | ⟨dest, ctx, l⟩
    · exact hf'.elim
    · exact htick ⟨rfl, hok⟩
    · exact hf'.elim
    · exact hf'.elim

theorem soundness {Parameters Node Context Nonce : Type} [Nonempty Context]
    [Nonempty Nonce] (prog : EnumeratedNetwork.Program Parameters Node Context)
    (crypto : Cryptosystem Nonce) (addr : EnumeratedNetwork.Addresses crypto.members)
    (params : List (Option Parameters)) : Refines prog crypto addr params := by
  refine ⟨Orders.natNatThen_spec _ Orders.nat_spec, ?_, ?_, ?_⟩
  ·
    intro st h
    exact ⟨trivial, h⟩
  ·
    intro st trans
    dsimp only [SimpleInductive.RefinesLocal]
    exact fun _ => ⟨trivial, rfl⟩
  ·
    intro atask st trans
    dsimp only [SimpleInductive.RefinesTask]
    intro _
    by_cases htask : atask = .tickF
    · subst htask
      by_cases htick : trans = .global .tick ∧
          EnumeratedNetwork.TickOk st.sched st.nodes.length
      · left
        obtain ⟨rfl, hok⟩ := htick
        exact ⟨trivial, hok⟩
      · rcases soundness_tick prog crypto addr params st trans htick with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    · have hm : ∀ st0 : EnumeratedNetwork.State Node, measure_ atask st0 =
          ((0, 0, 0), atask) := by
        intro st0
        cases atask <;> first | exact absurd rfl htask | rfl
      by_cases hf : TerminalSpec.Fair EnumeratedNetwork.Fair atask st trans
      · exact Or.inl (fair_other atask st trans htask hf)
      · right; right
        refine ⟨?_, ?_, ?_⟩ <;> simp only [refinement, hm]
        exact hf

end NetworkSimplification
