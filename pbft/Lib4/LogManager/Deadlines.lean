import Lib4.LogManager.Guards
import Lib4.LogManager.Forms
import Lib4.LogManager.Transition
import Lib4.LogManager.Nudge

open Runtime (NodeID Time)
open ProtocolDefinitions (SeqNum ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace LogManagerRemoveNetwork

variable {NonceC : Type} {crypto : EnumeratedNetwork.Cryptosystem NonceC}

theorem ckCreated_in (codec : Codec.Bytes LogManagerImplementation.Message)
    (pm : Finset EnumeratedNetwork.MessageEvent) (k : NodeID × NodeID × SeqNum)
    (x : Nat) :
    x ∈ ckCreated codec pm k ↔ ∃ e, e ∈ pm ∧ CkEv codec e k ∧
      e.created = x := by
  simp [ckCreated, and_assoc]

theorem fetchCreated_in (codec : Codec.Bytes LogManagerImplementation.Message)
    (pm : Finset EnumeratedNetwork.MessageEvent) (k : NodeID × NodeID × SeqNum)
    (x : Nat) :
    x ∈ fetchCreated codec pm k ↔ ∃ e, e ∈ pm ∧ FetchEv codec e k ∧
      e.created = x := by
  simp [fetchCreated, and_assoc]

theorem decCreated_in (codec : Codec.Bytes LogManagerImplementation.Message)
    (pm : Finset EnumeratedNetwork.MessageEvent) (k : NodeID × SeqNum × Nat ×
        ValueCertificate) (x : Nat) :
    x ∈ decCreated codec pm k ↔ ∃ e, e ∈ pm ∧ DecEv codec e k ∧
      e.created = x := by
  simp [decCreated, and_assoc]

theorem stableCreated_in (codec : Codec.Bytes LogManagerImplementation.Message)
    (pm : Finset EnumeratedNetwork.MessageEvent) (k : NodeID × SeqNum) (x : Nat) :
    x ∈ stableCreated codec pm k ↔ ∃ e, e ∈ pm ∧ StabEv codec e k ∧
      e.created = x := by
  simp [stableCreated, and_assoc]

private theorem dl_min_add (xs : Finset Nat) (ys : Finset Nat) (t : Nat)
    (h : ys = xs ∪ {t}) : Set_.min_ ys =
      (if xs.card > 0 ∧ Set_.min_ xs < t then Set_.min_ xs else t) := by
  subst h
  split
  next hc =>
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hc.1
    have hm := Set_.min_le_and_mem xs x hx
    apply Set_.min_eq_of_forall_le _ _ (by simp [hm.2])
    intro y hy
    simp only [Finset.mem_union, Finset.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact (Set_.min_le_and_mem xs y hy).1
    · omega
  next hc =>
    apply Set_.min_eq_of_forall_le _ _ (by simp)
    intro y hy
    simp only [Finset.mem_union, Finset.mem_singleton] at hy
    rcases hy with hy | rfl
    · have := Set_.min_le_and_mem xs y hy
      have : xs.card > 0 := Finset.card_pos.mpr ⟨y, hy⟩
      omega
    · exact le_refl _

theorem rch_deadline_next (C : Finset Nat) (C' : Finset Nat)
    (sends : Bool) (time : Nat)
    (delay : Nat) (h1 : ∀ x, x ∈ C → x ≤ time) (h2 : C ⊆ C')
    (h3 : ∀ x, x ∈ C' → x ∈ C ∨ (sends = true ∧ x = time))
    (h4 : sends = true → time ∈ C') :
    (C'.card > 0 ↔ (C.card > 0 ∨ sends = true)) ∧ (C'.card > 0 →
      deadlineOf C' delay =
        (if sends = true then
          CoreAPI.rearm
            (if C.card > 0 then some (deadlineOf C delay) else none)
              (time + delay)
        else deadlineOf C delay)) := by
  by_cases hs : sends = true
  · have hC : C' = C ∪ {time} := by
      ext x
      simp only [Finset.mem_union, Finset.mem_singleton]
      constructor
      · intro hx
        rcases h3 x hx with h | h
        · exact Or.inl h
        · exact Or.inr h.2
      · rintro (hx | rfl)
        · exact h2 hx
        · exact h4 hs
    have hpos : C'.card > 0 := Finset.card_pos.mpr ⟨time, h4 hs⟩
    refine ⟨⟨fun _ => Or.inr hs, fun _ => hpos⟩, fun _ => ?_⟩
    rw [ite_eq_left hs]
    unfold deadlineOf CoreAPI.rearm
    rw [dl_min_add C C' time hC]
    by_cases hc : C.card > 0
    · rw [ite_eq_left hc]
      simp only [Option.isSome_some, Option.get!_some, true_and]
      by_cases hlt : Set_.min_ C < time
      · rw [ite_eq_left ⟨hc, hlt⟩, ite_eq_left (Nat.add_lt_add_right hlt delay)]
      · rw [ite_eq_right (fun h => hlt h.2),
          ite_eq_right (fun h => hlt (Nat.lt_of_add_lt_add_right h))]
    · rw [ite_eq_right hc]
      simp only [Option.isSome_none, Bool.false_eq_true, false_and, ↓reduceIte]
      rw [ite_eq_right (fun h => hc h.1)]
  · have hC : C' = C := by
      apply Finset.Subset.antisymm _ h2
      intro x hx
      rcases h3 x hx with h | h
      · exact h
      · exact (hs h.1).elim
    subst hC
    simp only [hs, or_false, Bool.false_eq_true, ↓reduceIte,
        implies_true, and_self]

theorem rch_window (C : Finset Nat) (time : Nat) (delay : Nat) (h1 : C.card > 0)
    (h2 : ∀ x, x ∈ C → x ≤ time ∧ time ≤ x + delay + 1) :
    time ≤ deadlineOf C delay + 1 ∧ deadlineOf C delay ≤ time + delay := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp h1
  have hm := Set_.min_le_and_mem C x hx
  have hb := h2 _ hm.2
  unfold deadlineOf
  exact ⟨hb.2, Nat.add_le_add_right hb.1 _⟩

def removed {Nonce : Type} (tr : LogManagerNetwork.Transition Nonce) :
    EnumeratedNetwork.MessageEvent :=
  match tr with
  | .local_ dest _ (.message created src msg presigs) =>
    { created := created, dest := dest, src := src, msg := msg,
      sigs := EnumeratedNetwork.presigsMessages presigs }
  | _ => default

theorem pending_step {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (st : LogManagerNetwork.State) (tr : LogManagerNetwork.Transition Nonce)
    (hD : NodesAtDir crypto addr st) :
    let st' := nextSt crypto addr codec st tr
    st'.sched.delay = st.sched.delay ∧
    (∀ e, e ∈ st.sched.pendingm ∧
        ¬ ((match tr with | .local_ _ _ (.message ..) => True | _ => False) ∧
            e = removed tr) →
      e ∈ st'.sched.pendingm) ∧
    ((match tr with | .local_ _ _ (.message ..) => True | _ => False) →
      removed tr ∉ st'.sched.pendingm ∨ removed tr ∉ st.sched.pendingm ∨
        (EnumeratedNetwork.TransitionOk st tr ∧ st.sched.stable = true)) ∧
    (¬ ((match tr with | .local_ _ _ _ => True | .global _ => False) ∧
      EnumeratedNetwork.TransitionOk st tr) → st'.sched.pendingm ⊆ st.sched.pendingm) ∧
    (match tr with
     | .local_ dest _ _ =>
       EnumeratedNetwork.TransitionOk st tr → ∀ e, e ∈ st'.sched.pendingm ∧
         e ∉ st.sched.pendingm →
         st.sched.stable = true ∧ ∃ tx, tx ∈ (stepHandle crypto codec st tr).2 ∧
           e = ({ created := st.sched.time, dest := tx.dest, src :=
                   dest, msg := tx.msg,
                  sigs := tx.sigs } : EnumeratedNetwork.MessageEvent)
     | .global _ => True) ∧
    (match tr with
     | .local_ dest _ _ =>
       EnumeratedNetwork.TransitionOk st tr ∧ st.sched.stable = true →
         ∀ tx, tx ∈ (stepHandle crypto codec st tr).2 →
           ({ created := st.sched.time, dest := tx.dest, src :=
               dest, msg := tx.msg,
              sigs := tx.sigs } : EnumeratedNetwork.MessageEvent) ∈ st'.sched.pendingm
     | .global _ => True) ∧
    (match tr with
     | .local_ dest _ (.message ..) => ¬ EnumeratedNetwork.TransitionOk st tr →
         ¬ HonestAt st.nodes dest
     | _ => True) := by
  intro st'
  have hs := nextState_shape crypto (addr := addr) codec st tr hD
  have hh := schedHandle_facts st.sched tr
  simp only at hs hh
  rcases tr with g | ⟨dest, ctx, l⟩
  · simp only at hs
    have hp : st'.sched.pendingm = st.sched.pendingm ∧
        st'.sched.delay = st.sched.delay := by
      split at hs <;> (rw [hs.2]; try (cases g <;> simp))
    refine ⟨hp.2, fun e he => hp.1 ▸ he.1, fun h => h.elim,
      fun _ => hp.1 ▸ subset_refl _, trivial, trivial, trivial⟩
  · simp only at hs hh
    obtain ⟨hh1, hh2, hh3, hh4, hh5, hh6, hh7, -⟩ := hh
    by_cases hok : EnumeratedNetwork.TransitionOk st
        (.local_ dest ctx l : LogManagerNetwork.Transition Nonce)
    · rw [ite_eq_left hok] at hs
      have ht := schedTransmit_facts crypto (addr := addr) (EnumeratedNetwork.schedHandle st.sched
        (.local_ dest ctx l : LogManagerNetwork.Transition Nonce)) _
        (stepHandle crypto codec st (.local_ dest ctx l)).2 dest
        (nodesAtDir_dir hD hok.1 hok.2.1)
        (stepHandle_below_dir codec hD hok.1 hok.2.1 ctx l)
      simp only at ht
      obtain ⟨ht1, ht2, -, ht4, -, ht6, -, -, ht9, -, -, ht11⟩ := ht
      have hsch : st'.sched = _ := hs.2
      have hsub : ∀ e, e ∈ st.sched.pendingm ∧
          ¬ ((match
            (.local_ dest ctx l : LogManagerNetwork.Transition Nonce) with
            | .local_ _ _ (.message ..) => True | _ => False) ∧
            e = removed
              (.local_ dest ctx l : LogManagerNetwork.Transition Nonce)) →
          e ∈
            (EnumeratedNetwork.schedHandle st.sched
              (.local_ dest ctx l : LogManagerNetwork.Transition
              Nonce)).pendingm := by
        intro e ⟨he1, he2⟩
        cases l with
        | message c s m p =>
          rw [hh6]; simp only [Finset.mem_sdiff, Finset.mem_singleton]
          exact ⟨he1, fun h => he2 ⟨trivial, h⟩⟩
        | _ => rw [hh7]; exact he1
      refine ⟨by rw [hsch, ht4, hh3], fun e he => hsch ▸ ht6 (hsub e he), ?_,
                  ?_, ?_, ?_, ?_⟩
      · intro hm
        by_cases hst : st.sched.stable = true
        · exact Or.inr (Or.inr ⟨hok, hst⟩)
        · left
          intro hin
          rw [hsch] at hin
          have hnot : removed
              (.local_ dest ctx l : LogManagerNetwork.Transition Nonce) ∉
              (EnumeratedNetwork.schedHandle st.sched
              (.local_ dest ctx l : LogManagerNetwork.Transition
              Nonce)).pendingm := by
            cases l with
            | message c s m p => rw [hh6]; simp [removed]
            | _ => exact hm.elim
          exact hst (hh1 ▸ (ht11 _ ⟨hin, hnot⟩).1)
      · intro h; exact (h ⟨trivial, hok⟩).elim
      · intro _ e ⟨he1, he2⟩
        rw [hsch] at he1
        have := ht11 e ⟨he1, fun h => he2 (hh5 h)⟩
        rw [hh1, hh2] at this
        exact this
      · intro ⟨_, hst⟩ tx htx
        have := ht9 tx ⟨htx, hh1 ▸ hst⟩
        rw [hh2] at this
        rw [hsch]; exact this
      · cases l <;> first | trivial | exact fun h => (h hok).elim
    · rw [ite_eq_right hok] at hs
      have hsub : st'.sched.pendingm ⊆ st.sched.pendingm := by
        rw [hs.2]; cases l <;> exact hh5
      refine ⟨?_, ?_, ?_, fun _ => hsub, fun h => (hok h).elim, fun h =>
          (hok h.1).elim, ?_⟩
      · rw [hs.2]; cases l <;> exact hh3
      · intro e ⟨he1, he2⟩
        rw [hs.2]
        cases l with
        | message c s m p =>
          simp only []; rw [hh6]; simp
              only [Finset.mem_sdiff, Finset.mem_singleton]
          exact ⟨he1, fun h => he2 ⟨trivial, h⟩⟩
        | timeout t => simp only []; rw [hh7]; exact he1
        | interrupt => exact he1
      · intro hm
        left
        cases l with
        | message c s m p => rw [hs.2]; simp only []; rw [hh6]; simp [removed]
        | _ => exact hm.elim
      · cases l with
        | message c s m p =>
          intro _ hH
          exact hok ⟨hH.1, hH.2, trivial⟩
        | _ => trivial

theorem dl_net_step {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (st : LogManagerNetwork.State) (tr : LogManagerNetwork.Transition Nonce)
    (hD : NodesAtDir crypto addr st) :
    let st' := nextSt crypto addr codec st tr
    (st.sched.stable = true → st'.sched.stable = true) ∧
    st'.sched.time =
      (if tr = .global .tick ∧ EnumeratedNetwork.TickOk st.sched st.nodes.length then st.sched.time + 1
       else st.sched.time) ∧
    (∀ e, e ∈ st'.sched.pendingm ∧ e ∉ st.sched.pendingm → e.created =
        st.sched.time) ∧
    (∀ id : Nat,
      ¬ (match tr with
         | .local_ dest _ (.timeout time) => dest = id ∧ time ≤ st.sched.time
         | _ => False) →
      (id ∈ st'.sched.donet ↔ id ∈ st.sched.donet) ∧
      (id ∈ st.sched.donet → st'.sched.donet.get! id =
          st.sched.donet.get! id)) ∧
    (match tr with
     | .local_ dest _ (.timeout time) =>
       time ≤ st.sched.time → st'.sched.donet =
           (if dest ∉ st.sched.donet ∨ time > st.sched.donet.get! dest then
             st.sched.donet.insert dest time
           else st.sched.donet)
     | _ => True) := by
  intro st'
  have hs := nextState_shape crypto (addr := addr) codec st tr hD
  have hh := schedHandle_facts st.sched tr
  simp only at hs hh
  rcases tr with g | ⟨dest, ctx, l⟩
  · simp only at hs
    have hsc : st'.sched.pendingm = st.sched.pendingm ∧
        st'.sched.donet = st.sched.donet ∧
        (st.sched.stable = true → st'.sched.stable = true) ∧
        st'.sched.time = (if
          (EnumeratedNetwork.Transition.global g : LogManagerNetwork.Transition Nonce) =
          .global .tick ∧ EnumeratedNetwork.TickOk st.sched st.nodes.length then st.sched.time + 1
          else st.sched.time) := by
      split at hs
      next hok =>
        rw [hs.2]
        cases g with
        | stabilize => simp
        | tick =>
          have : EnumeratedNetwork.TickOk st.sched st.nodes.length := hok trivial
          simp [this]
        | noop => simp
      next hok =>
        rw [hs.2]
        cases g with
        | tick =>
          have : ¬ EnumeratedNetwork.TickOk st.sched st.nodes.length :=
              fun h => hok (fun _ => h)
          simp [this]
        | _ => exact (hok (fun h => h.elim)).elim
    refine ⟨hsc.2.2.1, hsc.2.2.2, fun e he => absurd (hsc.1 ▸ he.1) he.2,
      fun id _ => by rw [hsc.2.1]; exact ⟨Iff.rfl, fun _ => rfl⟩, trivial⟩
  · simp only at hs hh
    obtain ⟨hh1, hh2, hh3, hh4, hh5, hh6, hh7, hh8, hh9, hh10⟩ := hh
    have htime : ¬ ((.local_ dest ctx l : LogManagerNetwork.Transition Nonce) =
        .global .tick ∧ EnumeratedNetwork.TickOk st.sched st.nodes.length) :=
          fun h => by cases h.1
    rw [ite_eq_right htime]
    have hS : st'.sched.stable = st.sched.stable ∧
        st'.sched.time = st.sched.time ∧ st'.sched.donet =
          (EnumeratedNetwork.schedHandle st.sched (EnumeratedNetwork.Transition.local_ dest ctx l :
          LogManagerNetwork.Transition Nonce)).donet ∧
        (∀ e, e ∈ st'.sched.pendingm ∧ e ∉ st.sched.pendingm → e.created =
            st.sched.time) := by
      by_cases hok :
          EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.local_ dest ctx l :
          LogManagerNetwork.Transition Nonce)
      · rw [ite_eq_left hok] at hs
        have ht := schedTransmit_facts crypto (addr := addr) (EnumeratedNetwork.schedHandle st.sched
          (.local_ dest ctx l : LogManagerNetwork.Transition Nonce)) _
          (stepHandle crypto codec st (.local_ dest ctx l)).2 dest
          (nodesAtDir_dir hD hok.1 hok.2.1)
          (stepHandle_below_dir codec hD hok.1 hok.2.1 ctx l)
        simp only at ht
        rw [hs.2]
        refine ⟨ht.1.trans hh1, ht.2.1.trans hh2, ht.2.2.1, fun e he => ?_⟩
        rw [← hh2]
        exact (ht.2.2.2.2.2.2.1 e ⟨he.1, fun h => he.2 (hh5 h)⟩).1
      · rw [ite_eq_right hok] at hs
        have hs2 : st'.sched = EnumeratedNetwork.schedHandle st.sched
            (EnumeratedNetwork.Transition.local_ dest ctx l :
            LogManagerNetwork.Transition Nonce) := by
          cases l <;> exact hs.2
        rw [hs2]
        exact ⟨hh1, hh2, rfl, fun e he => absurd (hh5 he.1) he.2⟩
    refine ⟨fun h => hS.1.trans h, hS.2.1, hS.2.2.2, fun id hid => ?_, ?_⟩
    · rw [hS.2.2.1]
      by_cases hc : ∃ t, l = .timeout t ∧ dest = id ∧ t > st.sched.time
      · obtain ⟨t, rfl, -, ht⟩ := hc
        have := hh10 ht
        rw [this]
        exact ⟨Iff.rfl, fun _ => rfl⟩
      · apply hh8
        cases l with
        | timeout t =>
          by_cases hdi : id = dest
          · subst hdi
            exfalso
            by_cases htt : t ≤ st.sched.time
            · exact hid ⟨rfl, htt⟩
            · exact hc ⟨t, rfl, rfl, Nat.lt_of_not_le htt⟩
          · exact Or.inl hdi
        | _ => exact Or.inr (fun h => h.elim)
    · cases l with
      | timeout t => intro ht; rw [hS.2.2.1]; exact hh9 ht
      | _ => trivial

private theorem dl_step_nodes {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (tr : LogManagerNetwork.Transition Nonce)
    (h : InvarHelper crypto addr codec cparams st) :
    let st' := nextSt crypto addr codec st tr
    st'.nodes.length = st.nodes.length ∧
    (∀ i : Nat, i < st.nodes.length → st'.nodes[i]!.isSome =
        st.nodes[i]!.isSome) ∧
    (∀ i : Nat, i < st.nodes.length ∧ st.nodes[i]!.isSome = true →
      st'.nodes[i]!.get!.params = st.nodes[i]!.get!.params) := by
  intro st'
  rcases mc_step_cases crypto (addr := addr) codec st tr h.dir with ⟨hn, -⟩ | hl
  · exact ⟨by simp only [st', hn], fun _ _ => by simp only [st', hn],
      fun _ _ => by simp only [st', hn]⟩
  · rcases tr with g | ⟨dest, ctx, l⟩
    · exact hl.elim
    obtain ⟨hok, hn, -⟩ := hl
    have hSN := stepNode crypto codec st (.local_ dest ctx l) ⟨trivial, hok⟩
      (h.nodes dest ⟨hok.1, hok.2.1⟩) (h.ck dest ⟨hok.1, hok.2.1⟩)
    unfold StepOut at hSN; dsimp only at hSN
    have hpar := hSN.1
    refine
        ⟨by simp only [st', hn, List.length_set], fun i _ => ?_, fun i _ => ?_⟩
    · simp only [st', hn, mc_set_get]
      split
      next hc =>
        obtain ⟨hdi, -⟩ := hc
        subst hdi
        rw [hok.2.1]
        rfl
      · rfl
    · simp only [st', hn, mc_set_get]
      split
      next hc =>
        obtain ⟨hdi, -⟩ := hc
        subst hdi
        simp only [Option.get!_some]
        exact hpar
      · rfl

private theorem dl_local_ok {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (st : LogManagerNetwork.State) (dest : Nat) (ctx : LogManagerAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hok : EnumeratedNetwork.TransitionOk st
        (.local_ dest ctx l : LogManagerNetwork.Transition Nonce))
    (hD : NodesAtDir crypto addr st) :
    let st' := nextSt crypto addr codec st (.local_ dest ctx l)
    st'.nodes = st.nodes.set dest
      (some (stepHandle crypto codec st (.local_ dest ctx l)).1) ∧
    st'.sched = EnumeratedNetwork.schedTransmit crypto addr (EnumeratedNetwork.schedHandle st.sched
      (.local_ dest ctx l : LogManagerNetwork.Transition Nonce))
      (lift st.nodes[dest]!.get!.params.dir
        (stepHandle crypto codec st (.local_ dest ctx l)).2) dest := by
  have hN := nextState_shape crypto (addr := addr) codec st (.local_ dest ctx l) hD
  dsimp only at hN
  simp only [hok, ↓reduceIte] at hN
  exact hN

private theorem dl_step_frame {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (st : LogManagerNetwork.State)
    (tr : LogManagerNetwork.Transition Nonce) (id : Nat)
    (hh : HonestAt st.nodes id)
    (hn : ¬ (match tr with
      | .local_ dest _ _ => EnumeratedNetwork.TransitionOk st tr ∧ id = dest
      | .global _ => False))
    (hD : NodesAtDir crypto addr st) :
    let st' := nextSt crypto addr codec st tr
    st'.nodes[id]! = st.nodes[id]! ∧ stepTime st' id = stepTime st id := by
  intro st'
  have hN := dl_net_step crypto (addr := addr) codec st tr hD
  simp only at hN
  have hd := hN.2.2.2.1 id (by
    rcases tr with g | ⟨dest, ctx, l⟩
    · exact fun h => h
    · cases l with
      | timeout t =>
        rintro ⟨hdi, ht⟩
        subst hdi
        exact hn ⟨⟨hh.1, hh.2, ht⟩, rfl⟩
      | _ => exact fun h => h)
  refine ⟨?_, ?_⟩
  · rcases mc_step_cases crypto (addr := addr) codec st tr hD with ⟨hn', -⟩ | hl
    · simp only [st', hn']
    · rcases tr with g | ⟨dest, ctx, l⟩
      · exact hl.elim
      obtain ⟨hok, hn', -⟩ := hl
      simp only [st', hn', mc_set_get]
      rw [ite_eq_right]
      rintro ⟨hdi, -⟩
      exact hn ⟨hok, hdi.symm⟩
  · simp only [stepTime]
    by_cases hm : id ∈ st.sched.donet
    · rw [ite_eq_left hm, ite_eq_left (hd.1.2 hm), hd.2 hm]
    · rw [ite_eq_right hm, ite_eq_right (fun h => hm (hd.1.1 h))]

private theorem dl_step_time {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (st : LogManagerNetwork.State) (dest : Nat) (ctx : LogManagerAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hok : EnumeratedNetwork.TransitionOk st
      (.local_ dest ctx l : LogManagerNetwork.Transition Nonce))
    (hD : NodesAtDir crypto addr st) (b : Time) (hb : b ≤ stepTime st dest) :
    (match l with
      | .timeout t => if t > b then t else b
      | _ => b) ≤ stepTime (nextSt crypto addr codec st (.local_ dest ctx l)) dest := by
  have hN := dl_net_step crypto (addr := addr) codec st (.local_ dest ctx l) hD
  simp only at hN
  obtain ⟨-, -, -, hD1, hD2⟩ := hN
  cases l with
  | timeout t =>
    have ht : t ≤ st.sched.time := hok.2.2
    have hd := hD2 ht
    simp only [stepTime] at hb ⊢
    rw [hd]
    by_cases hc : dest ∉ st.sched.donet ∨ t > st.sched.donet.get! dest
    · rw [ite_eq_left hc]
      have hgi : (st.sched.donet.insert dest t).get! dest = t := by
        simp only [Dafny.Map.get!, Dafny.Map.get?_insert, Option.get!_some]
      simp only [Dafny.Map.mem_insert, true_or, ↓reduceIte, hgi]
      rcases hc with hc | hc
      · rw [ite_eq_right hc] at hb
        unfold Time at *
        split <;> omega
      · by_cases hm : dest ∈ st.sched.donet
        · rw [ite_eq_left hm] at hb
          unfold Time at *
          split <;> omega
        · rw [ite_eq_right hm] at hb
          unfold Time at *
          split <;> omega
    · rw [ite_eq_right hc]
      simp only [not_or, not_not, not_lt] at hc
      rw [ite_eq_left hc.1] at hb ⊢
      unfold Time at *
      split <;> omega
  | interrupt =>
    have hd := hD1 dest (fun h => h)
    simp only [stepTime] at hb ⊢
    by_cases hm : dest ∈ st.sched.donet
    · rw [ite_eq_left (hd.1.2 hm), hd.2 hm]; rw [ite_eq_left hm] at hb; exact hb
    · rw [ite_eq_right (fun h => hm (hd.1.1 h))]; rw [ite_eq_right hm] at hb; exact hb
  | message c src m p =>
    have hd := hD1 dest (fun h => h)
    simp only [stepTime] at hb ⊢
    by_cases hm : dest ∈ st.sched.donet
    · rw [ite_eq_left (hd.1.2 hm), hd.2 hm]; rw [ite_eq_left hm] at hb; exact hb
    · rw [ite_eq_right (fun h => hm (hd.1.1 h))]; rw [ite_eq_right hm] at hb; exact hb

private theorem dl_signed_new {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (st : LogManagerNetwork.State)
    (tr : LogManagerNetwork.Transition Nonce) (env : EnumeratedNetwork.Envelope)
    (h : env ∈ (nextSt crypto addr codec st tr).sched.signed ∧ env ∉ st.sched.signed)
    (hD : NodesAtDir crypto addr st) :
    match tr with
    | .local_ dest _ _ =>
      EnumeratedNetwork.TransitionOk st tr ∧ env.src = dest ∧
        ∃ tx, ∃ i : Nat, tx ∈ (stepHandle crypto codec st tr).2 ∧
          i < tx.sigs.length ∧ env.msg = tx.sigs[i]!
    | .global _ => False := by
  rcases mc_step_cases crypto (addr := addr) codec st tr hD with ⟨-, hsg⟩ | hl
  · exact absurd (hsg ▸ h.1) h.2
  · rcases tr with g | ⟨dest, ctx, l⟩
    · exact hl.elim
    obtain ⟨hok, -, hsch⟩ := hl
    have ht := schedTransmit_facts crypto (addr := addr) (EnumeratedNetwork.schedHandle st.sched
      (.local_ dest ctx l : LogManagerNetwork.Transition Nonce)) _
      (stepHandle crypto codec st (.local_ dest ctx l)).2 dest
      (nodesAtDir_dir hD hok.1 hok.2.1)
      (stepHandle_below_dir codec hD hok.1 hok.2.1 ctx l)
    have hSHs := (schedHandle_facts st.sched
      (.local_ dest ctx l : LogManagerNetwork.Transition Nonce)).2.2.2.1
    simp only at ht hSHs
    rw [hsch] at h
    exact ⟨hok, ht.2.2.2.2.2.2.2.2.2.1 env ⟨h.1, by rw [hSHs]; exact h.2⟩⟩

theorem stableInvar_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State)
    (tr : LogManagerNetwork.Transition Nonce) (h1 : Codec.Invertible codec)
    (h2 : InvarHelper crypto addr codec cparams st)
    (h3 : PrivLe (Private.mk st.nodes st.sched.signed)
      (Private.mk (nextSt crypto addr codec st tr).nodes
          (nextSt crypto addr codec st tr).sched.signed)) :
    StableInvar crypto codec (nextSt crypto addr codec st tr) := by
  have hP := pending_step crypto (addr := addr) codec st tr h2.dir
  simp only at hP
  obtain ⟨-, -, -, hP4, hP5, -, -⟩ := hP
  have hvA := (mc_ck_view crypto (addr := addr) codec st tr h2.dir).1
  have hsub := h3.2.2
  intro e ⟨he, hso, hpos⟩
  by_cases hold : e ∈ st.sched.pendingm
  · obtain ⟨v, hc, hv⟩ := (h2.pend h1).2.2 e ⟨hold, hso, hpos⟩
    refine ⟨v, ?_, ?_⟩
    · rw [checkStable_mono crypto codec _ _ _ _ h3 (by rw [hc]; rfl)]
      exact hc
    · rcases hv with hv | ⟨he0, hd⟩
      · exact Or.inl hv
      · exact Or.inr ⟨he0, fun hh => (hd ((hvA _).1 hh)).imp
          (fun s hs => hsub hs)⟩
  · rcases tr with g | ⟨dest, ctx, l⟩
    · exact absurd (hP4 (fun h => h.1.elim) he) hold
    by_cases hok : EnumeratedNetwork.TransitionOk st
        (.local_ dest ctx l : LogManagerNetwork.Transition Nonce)
    · obtain ⟨-, tx, htx, rfl⟩ := hP5 hok e ⟨he, hold⟩
      cases l with
      | timeout t =>
        have hN := (step_nudge_forms crypto (addr := addr) codec cparams st
          (.local_ dest ctx (.timeout t)) h1 h2 ⟨trivial, hok⟩).1 tx
            ⟨htx, hso, Nat.pos_iff_ne_zero.mp hpos⟩
        obtain ⟨hm, -, -, hlow, -, recs, hrec, hcs, hd⟩ := hN
        have hw : 0 < ctx.wm () := Nat.lt_of_le_of_lt (Nat.zero_le _) hlow
        obtain ⟨⟨v, hv⟩, hsg⟩ := nudge_stable_ok crypto (addr := addr) codec cparams st h1
          h2 dest ⟨hok.1, hok.2.1⟩ (ctx.wm ()) (ctx.wmCert ()) recs hw hrec hcs tx.dest hd
        have hdec : AbstractLogManager.stableOf codec tx.msg = some
              (ctx.wm (), ctx.wmCert (), ByteArray.empty) := by
          rw [hm]
          simp [AbstractLogManager.stableOf, nudgeMsg, stableMsg, decodes codec _ h1,
            SpecLibrary.unpack_pack]
        simp only [hdec, Option.get!_some]
        refine ⟨v, ?_, Or.inr ⟨trivial, fun hh => ?_⟩⟩
        · rw [checkStable_mono crypto codec _ _ _ _ h3 (by rw [hv]; rfl), hv]
        · exact (hsg ((hvA _).1 hh)).imp (fun s hs => hsub hs)
      | _ =>
      have hS := step_stab_forms crypto (addr := addr) codec cparams st (.local_ dest ctx _) h1
          h2 ⟨trivial, hok⟩ (fun _ _ _ h => by cases h)
      simp only at hS
      obtain ⟨full, hm, hsig⟩ := (hS.1 tx ⟨htx, hso, Nat.pos_iff_ne_zero.mp hpos⟩).1
      have hdec : AbstractLogManager.stableOf codec tx.msg = some
            ((st.nodes[dest]!.get!).ledger.low,
              (st.nodes[dest]!.get!).scert,
              if full then (st.nodes[dest]!.get!).sstate else ByteArray.empty) := by
        rw [hm]
        simp [AbstractLogManager.stableOf, stableMsg, decodes codec _ h1,
          SpecLibrary.unpack_pack]
      have hck := (h2.ck dest ⟨hok.1, hok.2.1⟩).2.1
      simp only [hdec, Option.get!_some]
      refine ⟨(st.nodes[dest]!.get!).sstate, ?_, ?_⟩
      · rw [checkStable_mono crypto codec _ _ _ _ h3 (by rw [hck]; rfl), hck]
      · cases full
        · refine Or.inr ⟨rfl, fun hh => ?_⟩
          exact (hsig rfl ((hvA _).1 hh)).imp (fun s hs => hsub hs)
        · exact Or.inl rfl
    · exact absurd (hP4 (fun h => hok h.2) he) hold

theorem pendInvar_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State)
    (tr : LogManagerNetwork.Transition Nonce) (h1 : Codec.Invertible codec)
    (h2 : InvarHelper crypto addr codec cparams st) (h3 : PendInvar codec st) :
    PendInvar codec (nextSt crypto addr codec st tr) := by
  have hN := dl_net_step crypto (addr := addr) codec st tr h2.dir
  have hP := pending_step crypto (addr := addr) codec st tr h2.dir
  have hV := mc_ck_view crypto (addr := addr) codec st tr h2.dir
  have hSN := dl_step_nodes crypto (addr := addr) codec cparams st tr h2
  simp only at hN hP hV hSN
  obtain ⟨-, hT, hC, -, -⟩ := hN
  obtain ⟨hdel, -, -, hP4, hP5, -, -⟩ := hP
  obtain ⟨hlen, hsome, hpar⟩ := hSN
  obtain ⟨q1, q2, q4⟩ := h3
  refine ⟨?_, ?_, ?_⟩
  · rintro e ⟨he, hd⟩
    have hd' : e.dest < st.nodes.length := by rw [← hlen]; exact hd
    rw [hdel, hT]
    by_cases hold : e ∈ st.sched.pendingm
    · split
      next htk =>
        have g1 : @LE.le Nat _ st.sched.time (e.created + st.sched.delay) :=
            htk.2.1 e ⟨hold, hd'⟩
        show @LE.le Nat _ (st.sched.time + 1) (e.created + st.sched.delay + 1)
        omega
      · exact q1 e ⟨hold, hd'⟩
    · have hc : @Eq Nat e.created st.sched.time := hC e ⟨he, hold⟩
      split
      · show @LE.le Nat _ (st.sched.time + 1) (e.created + st.sched.delay + 1)
        omega
      · show @LE.le Nat _ st.sched.time (e.created + st.sched.delay + 1)
        omega
  · intro e he
    rw [hV.1 e.src]
    by_cases hold : e ∈ st.sched.pendingm
    · exact q2 e hold
    · rcases tr with g | ⟨dest, ctx, l⟩
      · exact absurd (hP4 (fun h => h.1.elim) he) hold
      by_cases hok : EnumeratedNetwork.TransitionOk st
          (.local_ dest ctx l : LogManagerNetwork.Transition Nonce)
      · obtain ⟨-, tx, htx, rfl⟩ := hP5 hok e ⟨he, hold⟩
        exact ⟨hok.1, hok.2.1⟩
      · exact absurd (hP4 (fun h => hok h.2) he) hold
  · rintro e ⟨he, hk⟩
    by_cases hold : e ∈ st.sched.pendingm
    · obtain ⟨a, b, c, d, e5, f⟩ := q4 e ⟨hold, hk⟩
      refine ⟨a, b, by rw [hlen]; exact c, by rw [hsome _ c]; exact d, ?_, ?_⟩
      · rw [hpar _ ⟨c, d⟩]; exact e5
      · rw [hpar _ ⟨c, d⟩]; exact f
    · rcases tr with g | ⟨dest, ctx, l⟩
      · exact absurd (hP4 (fun h => h.1.elim) he) hold
      by_cases hok : EnumeratedNetwork.TransitionOk st
          (.local_ dest ctx l : LogManagerNetwork.Transition Nonce)
      · obtain ⟨-, tx, htx, rfl⟩ := hP5 hok e ⟨he, hold⟩
        have hF := step_ck_forms crypto (addr := addr) codec cparams st (.local_ dest ctx l) h1
            h2 ⟨trivial, hok⟩
        simp only at hF
        obtain ⟨a, -, b, c, d⟩ := hF.1 tx ⟨htx, hk⟩
        dsimp only
        refine ⟨a,
            b, by rw [hlen]; exact hok.1, by
                   rw [hsome _ hok.1]; exact hok.2.1, ?_, ?_⟩
        · rw [hpar _ ⟨hok.1, hok.2.1⟩]; exact c
        · rw [hpar _ ⟨hok.1, hok.2.1⟩]; exact d
      · exact absurd (hP4 (fun h => hok h.2) he) hold

theorem invar_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (tr : LogManagerNetwork.Transition Nonce)
    (h : InvarHelper crypto addr codec cparams st) :
    let st' := nextSt crypto addr codec st tr
    InvarHelper crypto addr codec cparams st' ∧
    st'.nodes.length = st.nodes.length ∧
    (∀ i : Nat, i < st.nodes.length → st'.nodes[i]!.isSome =
        st.nodes[i]!.isSome) ∧
    (∀ i : Nat, i < st.nodes.length ∧ st.nodes[i]!.isSome = true →
      st'.nodes[i]!.get!.params = st.nodes[i]!.get!.params) ∧
    EnumeratedNetwork.honestNodes st'.nodes = EnumeratedNetwork.honestNodes st.nodes ∧
    interpretParams st'.nodes = interpretParams st.nodes ∧
    PrivLe (Private.mk st.nodes st.sched.signed)
      (Private.mk st'.nodes st'.sched.signed) := by
  dsimp only
  have hDir := h.dir
  have hSN := dl_step_nodes crypto (addr := addr) codec cparams st tr h
  have hV := mc_ck_view crypto (addr := addr) codec st tr hDir
  have hN := dl_net_step crypto (addr := addr) codec st tr hDir
  have hP := pending_step crypto (addr := addr) codec st tr hDir
  simp only at hSN hV hN hP
  obtain ⟨hlen, hsome, hpar⟩ := hSN
  obtain ⟨-, hT, hC, hD1, hD2⟩ := hN
  obtain ⟨-, -, -, hP4, hP5, -, -⟩ := hP
  have hIP := interpretParams_same st.nodes (nextSt crypto addr codec st tr).nodes
      hlen hsome hpar
  have hpriv : PrivLe (Private.mk st.nodes st.sched.signed)
      (Private.mk (nextSt crypto addr codec st tr).nodes
          (nextSt crypto addr codec st tr).sched.signed) :=
    ⟨hlen, hIP.1, hV.2.1⟩
  refine ⟨?_, hlen, hsome, hpar, hIP.1, hIP.2, hpriv⟩
  obtain ⟨hNI, hNet, hSI, hNC, hQ, hDirI, hInv⟩ := h
  have hon : ∀ id, id < (nextSt crypto addr codec st tr).nodes.length ∧
      (nextSt crypto addr codec st tr).nodes[id]!.isSome = true →
        HonestAt st.nodes id := by
    intro id hid
    exact (hV.1 id).1 hid
  have htime : st.sched.time ≤ (nextSt crypto addr codec st tr).sched.time := by
    rw [hT]
    split
    · exact Nat.le_succ _
    · exact Nat.le_refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro id hid
    have hh := hon id hid
    have hNI0 := hNI id hh
    by_cases hloc : (match tr with
      | .local_ dest _ _ => EnumeratedNetwork.TransitionOk st tr ∧ id = dest
      | .global _ => False)
    · rcases tr with g | ⟨dest, ctx, l⟩
      · exact hloc.elim
      obtain ⟨hok, hdi⟩ := hloc
      subst hdi
      have hSN := stepNode crypto codec st (.local_ id ctx l) ⟨trivial, hok⟩
        hNI0 (hNC id hh)
      unfold StepOut at hSN; dsimp only at hSN
      obtain ⟨s1, -, s3, -, -, -, -, s8, -, -, stm⟩ := hSN
      have hnode := (hV.2.2.2 hok).1
      have hst := dl_step_time crypto (addr := addr) codec st id ctx l hok hDir
        _ hNI0.time
      rw [hnode]
      have sne : ∀ n, n ∈ (stepHandle crypto codec st (.local_ id ctx l)).1.snaps →
          (stepHandle crypto codec st (.local_ id ctx l)).1.snaps.get! n ≠
            ByteArray.empty := by
        intro n hn
        rcases s8 n hn with ⟨hn0, he⟩ | hc
        · rw [he]; exact hNI0.snaps_ne n hn0
        · have hne := stepCast_ne_empty st.nodes[id]!.get! (.local_ id ctx l)
            (by rw [hc]; rfl)
          rw [hc] at hne
          exact hne
      exact { time := by
                refine Nat.le_trans stm (Nat.le_trans ?_ hst)
                cases l with
                | timeout t =>
                  show (if t > _ then t else _) ≤ (if t > _ then t else _)
                  have := hNI0.time
                  unfold Time at *
                  split_ifs <;> omega
                | _ => exact Nat.le_refl _,
              size := by rw [s1, hlen]; exact hNI0.size,
              id := by rw [s1]; exact hNI0.id,
              duration := by rw [s1, hIP.2]; exact hNI0.duration,
              capacity := by rw [s1, hIP.2]; exact hNI0.capacity,
              allotment := by rw [s1, hIP.2]; exact hNI0.allotment,
              vduration := by rw [s1, hIP.2]; exact hNI0.vduration,
              leader0 := by rw [s1, hIP.2]; exact hNI0.leader0,
              period := by rw [s1, hIP.2]; exact hNI0.period,
              window := by rw [s1, hIP.2]; exact hNI0.window,
              ck := s3,
              issuers := by rw [s1, hIP.2]; exact hNI0.issuers,
              snaps_ne := sne }
    · obtain ⟨hnode, hST⟩ := dl_step_frame crypto (addr := addr) codec st tr id hh hloc hDir
      rw [hnode]
      exact { hNI0 with
              time := hST ▸ hNI0.time,
              size := by rw [hlen]; exact hNI0.size,
              duration := by rw [hIP.2]; exact hNI0.duration,
              capacity := by rw [hIP.2]; exact hNI0.capacity,
              allotment := by rw [hIP.2]; exact hNI0.allotment,
              vduration := by rw [hIP.2]; exact hNI0.vduration,
              leader0 := by rw [hIP.2]; exact hNI0.leader0,
              period := by rw [hIP.2]; exact hNI0.period,
              window := by rw [hIP.2]; exact hNI0.window,
              issuers := by rw [hIP.2]; exact hNI0.issuers }
  · obtain ⟨n1, n2, n3⟩ := hNet
    refine ⟨fun id hid => ?_, fun e he => ?_, fun e i ⟨he, hi⟩ => ?_⟩
    · have hold : id ∈ st.sched.donet → st.sched.donet.get! id ≤
          (nextSt crypto addr codec st tr).sched.time :=
            fun hm => Nat.le_trans (n1 id hm) htime
      rcases tr with g | ⟨dest, ctx, l⟩
      · have hd := hD1 id (fun h => h)
        rw [hd.2 (hd.1.1 hid)]
        exact hold (hd.1.1 hid)
      cases l with
      | timeout t =>
        by_cases hc : dest = id ∧ t ≤ st.sched.time
        · obtain ⟨hdi, ht⟩ := hc
          subst hdi
          have hd := hD2 ht
          rw [hd] at hid ⊢
          by_cases hc2 : dest ∉ st.sched.donet ∨ t > st.sched.donet.get! dest
          · rw [ite_eq_left hc2]
            simp only [Dafny.Map.get!, Dafny.Map.get?_insert, Option.get!_some]
            exact Nat.le_trans ht htime
          · rw [ite_eq_right hc2] at hid ⊢
            exact hold hid
        · have hd := hD1 id hc
          rw [hd.2 (hd.1.1 hid)]
          exact hold (hd.1.1 hid)
      | _ =>
        have hd := hD1 id (fun h => h)
        rw [hd.2 (hd.1.1 hid)]
        exact hold (hd.1.1 hid)
    · by_cases hold : e ∈ st.sched.pendingm
      · exact Nat.le_trans (n2 e hold) htime
      · rw [hC e ⟨he, hold⟩]
        exact htime
    · by_cases hold : e ∈ st.sched.pendingm
      · exact hV.2.1 (n3 e i ⟨hold, hi⟩)
      · rcases tr with g | ⟨dest, ctx, l⟩
        · exact absurd (hP4 (fun h => h.1.elim) he) hold
        by_cases hok : EnumeratedNetwork.TransitionOk st
            (.local_ dest ctx l : LogManagerNetwork.Transition Nonce)
        · obtain ⟨-, tx, htx, rfl⟩ := hP5 hok e ⟨he, hold⟩
          exact (hV.2.2.2 hok).2 tx i ⟨htx, hi⟩
        · exact absurd (hP4 (fun h => hok h.2) he) hold
  · rintro env ⟨hin, hsrc, hs⟩
    have hh := hon env.src ⟨hsrc, hs⟩
    by_cases hloc : (match tr with
      | .local_ dest _ _ => EnumeratedNetwork.TransitionOk st tr ∧ env.src = dest
      | .global _ => False)
    · rcases tr with g | ⟨dest, ctx, l⟩
      · exact hloc.elim
      obtain ⟨hok, hdi⟩ := hloc
      have hSN := stepNode crypto codec st (.local_ dest ctx l) ⟨trivial, hok⟩
        (hNI dest (hdi ▸ hh)) (hNC dest (hdi ▸ hh))
      unfold StepOut at hSN; dsimp only at hSN
      obtain ⟨-, -, -, -, -, -, s16, -⟩ := hSN
      by_cases hold : env ∈ st.sched.signed
      · have hS := hSI env ⟨hold, hh.1, hh.2⟩
        exact hS
      · have hW :=
            dl_signed_new crypto (addr := addr) codec st (.local_ dest ctx l) env ⟨hin, hold⟩
              hDir
        simp only at hW
        obtain ⟨-, -, tx, i, htx, hi, hm⟩ := hW
        have hne : tx.sigs ≠ [] := fun h => by simp [h] at hi
        rcases s16 tx ⟨htx, hne⟩ with ⟨n, hn, hsg⟩ | ⟨hc, hsg⟩
        all_goals
          rw [hsg] at hi hm
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          simp only [List.getElem!_cons_zero] at hm
        · exact ⟨_, _, hm, (hNI dest (hdi ▸ hh)).snaps_ne n hn⟩
        · exact ⟨_, _, hm, stepCast_ne_empty _ _ hc⟩
    · by_cases hold : env ∈ st.sched.signed
      · exact hSI env ⟨hold, hh.1, hh.2⟩
      · have hW := dl_signed_new crypto (addr := addr) codec st tr env ⟨hin, hold⟩ hDir
        rcases tr with g | ⟨dest, ctx, l⟩
        · exact hW.elim
        · exact absurd ⟨hW.1, hW.2.1⟩ hloc
  · intro id hid
    have hh := hon id hid
    by_cases hloc : (match tr with
      | .local_ dest _ _ => EnumeratedNetwork.TransitionOk st tr ∧ id = dest
      | .global _ => False)
    · rcases tr with g | ⟨dest, ctx, l⟩
      · exact hloc.elim
      obtain ⟨hok, hdi⟩ := hloc
      subst hdi
      have hSN := stepNode crypto codec st (.local_ id ctx l) ⟨trivial, hok⟩
        (hNI id hh) (hNC id hh)
      unfold StepOut at hSN; dsimp only at hSN
      rw [(hV.2.2.2 hok).1]
      exact hSN.2.2.2.1 _ hpriv
    · rw [(dl_step_frame crypto (addr := addr) codec st tr id hh hloc hDir).1]
      exact ck_auth_mono crypto codec _ _ _ hpriv (hNC id hh)
  · have hsh : AbstractCore.seqHonest (nextSt crypto addr codec st tr).nodes =
        AbstractCore.seqHonest st.nodes :=
          honestNodes_same _ _ hlen hsome
    rw [hsh, hlen]
    exact hQ
  · exact nodesAtDir_of_params hDir hlen hsome hpar
  · intro hinv
    have h : InvarHelper crypto addr codec cparams st :=
        ⟨hNI, hNet, hSI, hNC, hQ, hDirI, hInv⟩
    exact ⟨pendInvar_next crypto (addr := addr) codec cparams st tr hinv h (hInv hinv).1,
      ckSigned_next crypto (addr := addr) codec cparams st tr hinv h,
      stableInvar_next crypto (addr := addr) codec cparams st tr hinv h hpriv⟩
private theorem dl_get_q {K V : Type} [DecidableEq K] [Inhabited V]
    (m m' : Dafny.Map K V) (k : K)
    (h1 : k ∈ m ↔ k ∈ m') (h2 : k ∈ m' → m.get! k = m'.get! k) : m.get? k =
      m'.get? k := by
  cases hc : m'.get? k with
  | none =>
    have : k ∉ m' := by rw [Dafny.Map.mem_iff_get?_isSome, hc]; simp
    rw [Dafny.Map.get?_eq_none_iff]; exact fun h => this (h1.1 h)
  | some v =>
    have hm' : k ∈ m' := by rw [Dafny.Map.mem_iff_get?_isSome, hc]; rfl
    have hm : k ∈ m := h1.2 hm'
    have := h2 hm'
    simp only [Dafny.Map.get!, hc, Option.get!_some] at this
    obtain ⟨w, hw⟩ :=
        Option.isSome_iff_exists.mp ((Dafny.Map.mem_iff_get?_isSome _ _).1 hm)
    rw [hw] at this ⊢
    simp only [Option.get!_some] at this
    rw [this]

private theorem dl_honest_next {Nonce : Type} {crypto : Cryptosystem Nonce} {addr : EnumeratedNetwork.Addresses crypto.members}
    {codec : Codec.Bytes LogManagerImplementation.Message}
    {cparams : List (Option CoreAPI.Parameters)}
    {st : LogManagerNetwork.State} (tr : LogManagerNetwork.Transition Nonce)
    (h : InvarHelper crypto addr codec cparams st) (i : Nat) :
    HonestAt (nextSt crypto addr codec st tr).nodes i ↔ HonestAt st.nodes i := by
  have hI := invar_next crypto (addr := addr) codec cparams st tr h
  simp only at hI
  simp only [HonestAt, hI.2.1]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, (hI.2.2.1 i h1) ▸ h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, (hI.2.2.1 i h1).symm ▸ h2⟩

private theorem dl_clocks_get (st : LogManagerNetwork.State) (i : Nat) :
    (clocksOf st).get? i =
      if HonestAt st.nodes i then st.sched.donet.get? i else none := by
  simp [clocksOf, Dafny.Map.get?_filter]

theorem clocks_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (tr : LogManagerNetwork.Transition Nonce)
    (h : InvarHelper crypto addr codec cparams st) :
    let st' := nextSt crypto addr codec st tr
    if
      (match tr with | .local_ dest _ _ => HonestAt st.nodes dest
                      | .global _ => False) then
      clocksOf st' = AbstractLogManager.nextClocks (aState crypto codec cparams st)
          (aTrans crypto addr codec cparams st tr)
    else
      clocksOf st' = clocksOf st := by
  intro st'
  have hN := dl_net_step crypto (addr := addr) codec st tr h.dir
  simp only at hN
  obtain ⟨-, -, -, hN4, hN5⟩ := hN
  have hH := dl_honest_next tr h
  have hc' : ∀ i, (clocksOf st').get? i =
      if HonestAt st.nodes i then st'.sched.donet.get? i else none := by
    intro i; rw [dl_clocks_get]
    by_cases hi : HonestAt st.nodes i
    · rw [ite_eq_left ((hH i).2 hi), ite_eq_left hi]
    · rw [ite_eq_right (fun h' => hi ((hH i).1 h')), ite_eq_right hi]
  have hsame : ∀ i, ¬ (match tr with
      | .local_ dest _ (.timeout time) => dest = i ∧ time ≤ st.sched.time
      | _ => False) → st'.sched.donet.get? i = st.sched.donet.get? i := by
    intro i hi
    have := hN4 i hi
    exact dl_get_q _ _ i this.1 this.2
  have hstay : (∀ i, HonestAt st.nodes i → st'.sched.donet.get? i =
      st.sched.donet.get? i) → clocksOf st' = clocksOf st := by
    intro hall
    apply Dafny.Map.ext; intro i
    rw [hc', dl_clocks_get]
    by_cases hi : HonestAt st.nodes i
    · rw [ite_eq_left hi, ite_eq_left hi, hall i hi]
    · rw [ite_eq_right hi, ite_eq_right hi]
  rcases tr with g | ⟨dest, ctx, l⟩
  · simp only [↓reduceIte]
    exact hstay (fun i _ => hsame i (fun h' => h'.elim))
  simp only
  by_cases hhon : HonestAt st.nodes dest
  · rw [ite_eq_left hhon]
    simp only [AbstractLogManager.nextClocks, mc_aTrans_base]
    cases l with
    | timeout t =>
      simp only
      by_cases ht : t ≤ st.sched.time
      · have h5 := hN5 ht
        have hmem : dest ∈ (aState crypto codec cparams st).extra.clocks ↔
            dest ∈ st.sched.donet := by
          show dest ∈ clocksOf st ↔ _
          simp [clocksOf, hhon]
        have hcond : (t ≤ (aState crypto codec cparams st).time ∧
            (dest ∉ (aState crypto codec cparams st).extra.clocks ∨
              ∃ h : dest ∈ (aState crypto codec cparams st).extra.clocks,
                t > (aState crypto codec cparams st).extra.clocks.get dest h)) ↔
            (dest ∉ st.sched.donet ∨ t > st.sched.donet.get! dest) := by
          have hT : (aState crypto codec cparams st).time = st.sched.time := rfl
          have hg : ∀ hm : dest ∈ (aState crypto codec cparams st).extra.clocks,
              (aState crypto codec cparams st).extra.clocks.get dest hm =
                st.sched.donet.get! dest := by
            intro hm
            rw [Dafny.Map.get_eq_get!]
            show (clocksOf st).get! dest = _
            simp [Dafny.Map.get!, dl_clocks_get, hhon]
          rw [hT]
          constructor
          · rintro ⟨-, h1 | ⟨hm, h2⟩⟩
            · exact Or.inl (fun h' => h1 (hmem.2 h'))
            · right; rwa [hg hm] at h2
          · rintro (h1 | h2)
            · exact ⟨ht, Or.inl (fun h' => h1 (hmem.1 h'))⟩
            · by_cases hm : dest ∈ st.sched.donet
              · exact ⟨ht, Or.inr ⟨hmem.2 hm, by rw [hg]; exact h2⟩⟩
              · exact ⟨ht, Or.inl (fun h' => hm (hmem.1 h'))⟩
        by_cases hc : dest ∉ st.sched.donet ∨ t > st.sched.donet.get! dest
        · rw [ite_eq_left (hcond.2 hc)]
          rw [ite_eq_left hc] at h5
          apply Dafny.Map.ext; intro i
          rw [hc', h5, Dafny.Map.get?_insert_eq, Dafny.Map.get?_insert_eq]
          by_cases hi : i = dest
          · subst hi; rw [ite_eq_left hhon, ite_eq_left rfl, ite_eq_left rfl]
          · rw [ite_eq_right hi, ite_eq_right hi]
            show _ = (clocksOf st).get? i
            rw [dl_clocks_get]
        · rw [ite_eq_right (fun h' => hc (hcond.1 h'))]
          rw [ite_eq_right hc] at h5
          apply Dafny.Map.ext; intro i
          rw [hc', h5]
          exact (dl_clocks_get st i).symm
      · rw [ite_eq_right (fun h' => ht h'.1)]
        exact hstay (fun i _ => hsame i (fun h' => ht h'.2))
    | interrupt => exact hstay (fun i _ => hsame i (fun h' => h'.elim))
    | message c s m p => exact hstay (fun i _ => hsame i (fun h' => h'.elim))
  · rw [ite_eq_right hhon]
    apply hstay
    intro i hi
    apply hsame
    cases l with
    | timeout t =>
      rintro ⟨rfl, -⟩
      exact hhon hi
    | _ => exact fun h' => h'.elim

private theorem dl_opt_get {V : Type} [Inhabited V] (x : Option V)
    (h : x.isSome = true) : x.get h = x.get! := by
  cases x with
  | none => simp at h
  | some v => rfl

private theorem dl_opt_mem_get {K V : Type} [Inhabited V] (m : K → Option V)
    (k : K) (r : Option V)
    (h : m k = r) : (Dafny.IMap.Mem m k ↔ r.isSome = true) ∧
    (∀ h : Dafny.IMap.Mem m k, Dafny.IMap.get m k h = r.get!) := by
  subst h
  refine ⟨Iff.rfl, fun hm => ?_⟩
  simp only [Dafny.IMap.get]
  exact dl_opt_get (m k) hm

private theorem dl_aTrans_abs {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (tr : LogManagerNetwork.Transition Nonce) :
    (aTrans crypto addr codec cparams st tr).abs.priv =
      Private.mk (nextSt crypto addr codec st tr).nodes
        (nextSt crypto addr codec st tr).sched.signed := by
  simp [aTrans, interpretTransition]

private theorem dl_reach_gen {K : Type} (w m : K → Option Time) (k : K)
    (C C' : Finset Nat) (G hon hon' Dv S : Prop) {_ : Decidable G}
    {_ : Decidable hon}
    {_ : Decidable hon'} {_ : Decidable Dv} {_ : Decidable S} (time delay : Nat)
    (hw : w k = if hon' ∧ C'.card > 0 then some (deadlineOf C' delay) else none)
    (hm : m k = if hon ∧ C.card > 0 then some (deadlineOf C delay) else none)
    (hG : G ↔ hon) (hh : hon' ↔ hon) (h1 : ∀ x ∈ C, x ≤ time)
    (hD : Dv → hon → ∀ x ∈ C', x ≤ time ∧ time ≤ x + delay + 1)
    (hN : ¬ Dv → hon → C ⊆ C' ∧ (∀ x ∈ C', x ∈ C ∨ (S ∧ x = time)) ∧
        (S → time ∈ C')) :
    w k = (if ¬ G then none else if Dv then CoreAPI.witnessed w k
                                             time delay
      else if S then
        some (CoreAPI.rearm
          (if h : Dafny.IMap.Mem m k then some (Dafny.IMap.get m k h) else none)
            (time + delay))
      else
        (if h : Dafny.IMap.Mem m
          k then some (Dafny.IMap.get m k h) else none)) := by
  rw [Dafny.IMap.dite_mem_get, hm]
  by_cases ho : hon
  swap
  · rw [ite_eq_left (show ¬ G from fun g => ho (hG.1 g)), hw,
        ite_eq_right (fun h => ho (hh.1 h.1))]
  rw [ite_eq_right (not_not.mpr (hG.2 ho))]
  have ho' : hon' := hh.2 ho
  by_cases hdv : Dv
  · rw [ite_eq_left hdv]
    unfold CoreAPI.witnessed
    by_cases hc : C'.card > 0
    · have hv :
          w k = some (deadlineOf C' delay) := by rw [hw, ite_eq_left ⟨ho', hc⟩]
      have hmem : Dafny.IMap.Mem w k := by simp [Dafny.IMap.Mem, hv]
      simp only [hmem, ↓reduceDIte]
      have hg : Dafny.IMap.get w k hmem = deadlineOf C' delay := by
        simp [Dafny.IMap.get, hv]
      rw [hg, ite_eq_left (rch_window C' time delay hc (hD hdv ho)), hv]
    · have hv : w k = none := by rw [hw, ite_eq_right (fun h => hc h.2)]
      have hmem : ¬ Dafny.IMap.Mem w k := by simp [Dafny.IMap.Mem, hv]
      simp only [hmem, ↓reduceDIte]; rw [hv]
  rw [ite_eq_right hdv]
  obtain ⟨hs1, hs2, hs3⟩ := hN hdv ho
  have hR := rch_deadline_next C C' (decide S) time delay h1 hs1
    (fun x hx => by
        rcases hs2 x
         hx with h | h; exact Or.inl h; exact Or.inr ⟨by simp [h.1], h.2⟩)
    (fun h => hs3 (by simpa using h))
  by_cases hS : S
  · have hc' : C'.card > 0 := hR.1.2 (Or.inr (by simp [hS]))
    rw [ite_eq_left hS, hw, ite_eq_left ⟨ho', hc'⟩, (hR.2 hc'),
        ite_eq_left (by simp [hS])]
    by_cases hc : C.card > 0
    · rw [ite_eq_left hc, ite_eq_left ⟨ho, hc⟩]
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc h.2)]
  · rw [ite_eq_right hS, hw]
    have hiff : C'.card > 0 ↔ C.card > 0 := by rw [hR.1]; simp [hS]
    by_cases hc : C.card > 0
    · rw [ite_eq_left ⟨ho', hiff.2 hc⟩, ite_eq_left ⟨ho, hc⟩, hR.2 (hiff.2 hc),
        ite_eq_right (by simp [hS])]
    · rw [ite_eq_right (fun h => hc (hiff.1 h.2)),
          ite_eq_right (fun h => hc h.2)]

private theorem dl_staleAsker_pos
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature)
    (d : NodeID) (h : staleAskerC codec node rt = some d) :
      node.ledger.low > 0 := by
  unfold staleAskerC at h
  split at h
  next m sigs hev =>
    dsimp only at h
    split_ifs at h with h1 h2
    · split at h1
      · exact Nat.lt_of_le_of_lt (Nat.zero_le _) h1.2
      · exact h1.elim
    · unfold StaleVoteCore at h2
      rw [hev] at h2
      exact Nat.pos_of_ne_zero h2.2.1
  · cases h

theorem rch_removed_ck {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (tr : LogManagerNetwork.Transition Nonce)
    (k : NodeID × NodeID × SeqNum)
    (h1 : Codec.Invertible codec) (h2 : InvarHelper crypto addr codec cparams st)
    (h3 : match tr with | .local_ _ _ (.message ..) => True | _ => False)
    (h4 : removed tr ∈ st.sched.pendingm ∧ CkEv codec (removed tr) k) :
    AbstractLogManager.DeliversVote (privateCall crypto codec) crypto
      (aState crypto codec cparams st) (aTrans crypto addr codec cparams st tr) k := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact h3.elim
  cases l with
  | message c src m p =>
    obtain ⟨hin, hd, hsrc, hkey⟩ := h4
    simp only [removed] at hin hd hsrc hkey
    have hP := ((h2.pend h1).1).2.2 _ ⟨hin, by simp [hkey]⟩
    simp only [hkey, Option.get!_some] at hP
    obtain ⟨-, hform, hsl, -⟩ := hP
    simp only [voteKeyOf] at hkey
    split at hkey
    next voter craw hdec =>
      split at hkey
      next cnum state hraw =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hkey
        obtain ⟨hv, hc⟩ := hkey
        simp only [hdec] at hform
        cases p with
        | nil =>
          have := congrArg List.length hform
          simp [EnumeratedNetwork.presigsMessages] at this
        | cons q rest =>
          cases rest with
          | cons q' rest' =>
            have := congrArg List.length hform
            simp [EnumeratedNetwork.presigsMessages] at this
          | nil =>
            have hq : q.1 = craw := by
              simpa [EnumeratedNetwork.presigsMessages, Dafny.Seq.gen] using hform
            have hsig : EnumeratedNetwork.Envelope.mk src craw ∈ st.sched.signed := by
              have := h2.net.2.2 _ 0 ⟨hin, by simp [EnumeratedNetwork.presigsMessages]⟩
              simpa [EnumeratedNetwork.presigsMessages, Dafny.Seq.gen, hq] using this
            simp only [AbstractLogManager.DeliversVote, mc_aTrans_base,
                EnumeratedNetwork.transitionEvent]
            refine ⟨hd, ?_⟩
            have hpriv : (aState crypto codec cparams st).extra.priv =
                Private.mk st.nodes st.sched.signed := rfl
            have hver : EnumeratedNetwork.nodeVerify crypto
                (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
                voter craw (crypto.sig (src, craw, q.2)) () = true := by
              rw [hv, ← hsrc]
              simp only [EnumeratedNetwork.nodeVerify_eq_true_iff, EnumeratedNetwork.verify,
                decide_eq_true_eq]
              exact ⟨by rw [honestNodes_length]; simpa using hsl, ⟨q.2, rfl⟩,
                fun _ => hsig⟩
            rw [hv] at hver
            simp [hpriv, privateCall, ckVote, hdec, hraw, EnumeratedNetwork.signMessages,
                hq, hv, hc, hver]
      · simp at hkey
    · simp at hkey
  | _ => exact h3.elim

theorem rch_removed_fetch {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (tr : LogManagerNetwork.Transition Nonce)
    (k : NodeID × NodeID × SeqNum)
    (h1 : Codec.Invertible codec) (h2 : InvarHelper crypto addr codec cparams st)
    (h3 : match tr with | .local_ _ _ (.message ..) => True | _ => False)
    (h4 : removed tr ∈ st.sched.pendingm ∧ FetchEv codec (removed tr) k) :
    let evt := EnumeratedNetwork.transitionEvent crypto tr
    match tr with
    | .local_ dest _ _ =>
      dest = k.2.1 ∧
      match evt with
      | .message msg _ => (privateCall crypto codec).fetch msg =
          some (k.1, k.2.2)
      | _ => False
    | .global _ => True := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact h3.elim
  cases l with
  | message c src m p =>
    obtain ⟨-, hd, -, hf⟩ := h4
    simp only [removed] at hd hf
    simp only [EnumeratedNetwork.transitionEvent, privateCall]
    exact ⟨hd, hf⟩
  | _ => exact h3.elim

theorem rch_removed_dec {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (tr : LogManagerNetwork.Transition Nonce)
    (k : NodeID × SeqNum × Nat × ValueCertificate)
    (h1 : Codec.Invertible codec) (h2 : InvarHelper crypto addr codec cparams st)
    (h3 : match tr with | .local_ _ _ (.message ..) => True | _ => False)
    (h4 : removed tr ∈ st.sched.pendingm ∧ DecEv codec (removed tr) k) :
    let evt := EnumeratedNetwork.transitionEvent crypto tr
    let pcall := privateCall crypto codec
    match tr with
    | .local_ dest _ _ =>
      dest = k.1 ∧
      match evt with
      | .message msg _ => pcall.decision msg = some (k.2.1, k.2.2.1, k.2.2.2)
      | _ => False
    | .global _ => True := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact h3.elim
  cases l with
  | message c src m p =>
    obtain ⟨-, hd, hf⟩ := h4
    simp only [removed] at hd hf
    simp only [EnumeratedNetwork.transitionEvent, privateCall]
    exact ⟨hd, hf⟩
  | _ => exact h3.elim

theorem rch_removed_stab {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (tr : LogManagerNetwork.Transition Nonce)
    (k : NodeID × SeqNum)
    (h1 : Codec.Invertible codec) (h2 : InvarHelper crypto addr codec cparams st)
    (h3 : match tr with | .local_ _ _ (.message ..) => True | _ => False)
    (h4 : removed tr ∈ st.sched.pendingm ∧ StabEv codec (removed tr) k) :
    let evt := EnumeratedNetwork.transitionEvent crypto tr
    let pcall := privateCall crypto codec
    let s := match evt with
      | .message msg _ => pcall.stablemsg msg
      | _ => none
    match tr with
    | .local_ dest _ _ =>
      dest = k.1 ∧ s.isSome = true ∧ s.get!.1 ≥ k.2 ∧
        (HonestAt st.nodes k.1 →
          AbstractLogManager.StableDelivered pcall
            (aState crypto codec cparams st).extra.priv
            (aState crypto codec cparams st).nodes[k.1]!.get! s.get!)
    | .global _ => True := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact h3.elim
  cases l with
  | message c src m p =>
    obtain ⟨hin, hd, hk, hs, hsn⟩ := h4
    obtain ⟨v, hc, hv⟩ := (h2.pend h1).2.2 _ ⟨hin, hs, by rw [hsn]; exact hk⟩
    simp only [removed] at hin hd hs hsn hc hv
    simp only [EnumeratedNetwork.transitionEvent, privateCall]
    refine ⟨hd, hs, by rw [hsn], fun hh => ?_⟩
    rw [(a_nodeAt codec cparams st k.1).2.2 hh]
    refine ⟨v, hc, ?_⟩
    rcases hv with hv | ⟨he0, hsg⟩
    · exact Or.inl hv
    · refine Or.inr ⟨he0, ?_⟩
      rw [hd] at hsg
      obtain ⟨s, hs'⟩ := hsg hh
      rw [hsn] at hs' ⊢
      exact ((h2.pend h1).2.1.1 k.1 k.2 s ⟨hh, hs'⟩).2.2.1
  | _ => exact h3.elim

theorem ckreach_next_at {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (tr : LogManagerNetwork.Transition Nonce)
    (k : NodeID × NodeID × SeqNum)
    (h1 : Codec.Invertible codec) (h2 : InvarHelper crypto addr codec cparams st)
    (h3 : match tr with | .local_ dest _ _ => HonestAt st.nodes dest
                         | .global _ => False)
    (h4 : match tr with
      | .local_ dest _ _ =>
        dest < (aState crypto codec cparams st).nodes.length ∧
          (aState crypto codec cparams st).nodes[dest]!.isSome = true
      | .global _ => False) :
    let st' := nextSt crypto addr codec st tr
    let r :=
      AbstractLogManager.ckreachAt (privateCall crypto codec) crypto codec
      (aState crypto codec cparams st) (aTrans crypto addr codec cparams st tr) k
    (Dafny.IMap.Mem (ckreachOf codec st') k ↔ r.isSome = true) ∧
    (∀ h : Dafny.IMap.Mem (ckreachOf codec st') k,
      Dafny.IMap.get (ckreachOf codec st') k h = r.get!) := by
  intro st' r
  apply dl_opt_mem_get
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact h3.elim
  simp only at h3
  have hb := mc_aTrans_base (addr := addr) crypto codec cparams st dest ctx l
  have habs :
      (aTrans crypto addr codec cparams st (.local_ dest ctx l)).abs.ckreach =
      ckreachOf codec (nextSt crypto addr codec st (.local_ dest ctx l)) := by
    simp [aTrans, interpretTransition]
  have hH := dl_honest_next (.local_ dest ctx l) h2
  have hI := invar_next crypto (addr := addr) codec cparams st (.local_ dest ctx l) h2
  simp only at hI
  have hN := dl_net_step crypto (addr := addr) codec st (.local_ dest ctx l) h2.dir
  simp only at hN
  have hPS := pending_step crypto (addr := addr) codec st (.local_ dest ctx l) h2.dir
  simp only at hPS
  have hck : (aState crypto codec cparams st).extra.ckreach = ckreachOf codec st := rfl
  have hT : (aState crypto codec cparams st).time = st.sched.time := rfl
  have hDl : (aState crypto codec cparams st).delay = st.sched.delay := rfl
  have hSt : (aState crypto codec cparams st).stable = st.sched.stable := rfl
  have hokS : AbstractLogManager.SendsVote (aState crypto codec cparams st)
      (aTrans crypto addr codec cparams st (.local_ dest ctx l)) k →
      EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.local_ dest ctx l :
        LogManagerNetwork.Transition Nonce) := by
    intro hsv
    cases l with
    | timeout t =>
      refine ⟨h3.1, h3.2, ?_⟩
      simp only [AbstractLogManager.SendsVote, hb, AbstractLogManager.castAt,
        AbstractLogManager.TicksDue, Option.isSome_none,
          Bool.false_eq_true, false_and,
        false_or] at hsv
      exact hsv.2.1.2.1
    | interrupt => exact ⟨h3.1, h3.2, trivial⟩
    | message c s m p => exact ⟨h3.1, h3.2, trivial⟩
  simp only [r, AbstractLogManager.ckreachAt]
  rw [habs, hck]
  simp only [st'] at *
  generalize hS' : nextSt crypto addr codec st (.local_ dest ctx l) = S' at *
  have htime : S'.sched.time = st.sched.time := by
    rw [hN.2.1, ite_eq_right (fun h => by cases h.1)]
  have hdel : S'.sched.delay = st.sched.delay := hPS.1
  have hInv' := hI.1
  refine dl_reach_gen _ _ _ (ckCreated codec st.sched.pendingm k)
    (ckCreated codec S'.sched.pendingm k) _ (HonestAt st.nodes k.2.1)
      (HonestAt S'.nodes k.2.1)
    _ _ _ _ (by simp only [ckreachOf, Dafny.IMap.ofPred, hdel]; rfl) rfl ?_
      (hH k.2.1) ?_ ?_ ?_
  · rw [honestNode_iff_guard, mc_a_nodes_length, mc_a_nodes_getElem!,
        Option.isSome_map]; rfl
  · intro x hx
    obtain ⟨e, he, -, hec⟩ := (ckCreated_in codec _ k x).1 hx
    rw [← hec]; exact h2.net.2.1 e he
  · intro _ hd x hx
    obtain ⟨e, he, hev, hec⟩ := (ckCreated_in codec _ k x).1 hx
    have hd' : HonestAt S'.nodes k.2.1 := (hH k.2.1).2 hd
    have h1' := hInv'.net.2.1 e he
    have h2' := ((hInv'.pend h1).1).1 e ⟨he, by rw [hev.1]; exact hd'.1⟩
    rw [htime, hdel, hec] at h2'
    rw [htime, hec] at h1'
    exact ⟨h1', h2'⟩
  · intro hdv hd
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨e, he, hev, hec⟩ := (ckCreated_in codec _ k x).1 hx
      refine (ckCreated_in codec _ k x).2 ⟨e, hPS.2.1 e ⟨he, ?_⟩, hev, hec⟩
      rintro ⟨hm, rfl⟩
      cases l with
      | message c s m p =>
        exact hdv
            (rch_removed_ck crypto (addr := addr) codec cparams st _ k h1 h2 trivial ⟨he, hev⟩)
      | _ => exact hm.elim
    · intro x hx
      obtain ⟨e, he, hev, hec⟩ := (ckCreated_in codec _ k x).1 hx
      by_cases hin : e ∈ st.sched.pendingm
      · exact Or.inl ((ckCreated_in codec _ k x).2 ⟨e, hin, hev, hec⟩)
      · right
        have hok :
            EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.local_ dest ctx l :
            LogManagerNetwork.Transition Nonce) := by
          by_contra hnok
          exact hin (hPS.2.2.2.1 (fun h => hnok h.2) he)
        obtain ⟨hst, tx, htx, rfl⟩ := hPS.2.2.2.2.1 hok e ⟨he, hin⟩
        obtain ⟨hed, hes, hek⟩ := hev
        simp only at hed hes hek hec
        have hCF :=
          (step_ck_forms crypto (addr := addr) codec cparams st (.local_ dest ctx l) h1 h2
          ⟨trivial, hok⟩).1 tx ⟨htx, by rw [hek]; rfl⟩
        rw [hek] at hCF
        simp only [Option.get!_some] at hCF
        have hSV :=
          (sendsVote_is crypto (addr := addr) codec cparams st (.local_ dest ctx l) h1 h2
          ⟨trivial, hok⟩).2.2 k
        exact ⟨⟨hSt ▸ hst, hSV.2 ⟨hes.symm, hCF.2.1⟩⟩, hec.symm⟩
    · rintro ⟨hst, hsv⟩
      have hok := hokS hsv
      have hSV :=
        ((sendsVote_is crypto (addr := addr) codec cparams st (.local_ dest ctx l) h1 h2
        ⟨trivial, hok⟩).2.2 k).1 hsv
      obtain ⟨tx, htx, htd, htk⟩ :=
        (step_ck_forms crypto (addr := addr) codec cparams st (.local_ dest ctx l) h1 h2
        ⟨trivial, hok⟩).2 k.2.2 k.2.1 ⟨hSV.2, hd.1⟩
      have hev := hPS.2.2.2.2.2.1 ⟨hok, hSt ▸ hst⟩ _ htx
      refine (ckCreated_in codec _ k _).2 ⟨_, hev, ⟨htd, hSV.1.symm, ?_⟩, rfl⟩
      simp only
      rw [htk, ← hSV.1]

theorem fetchreach_next_at {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (tr : LogManagerNetwork.Transition Nonce)
    (k : NodeID × NodeID × SeqNum)
    (h1 : Codec.Invertible codec) (h2 : InvarHelper crypto addr codec cparams st)
    (h3 : match tr with | .local_ dest _ _ => HonestAt st.nodes dest
                         | .global _ => False)
    (h4 : match tr with
      | .local_ dest _ _ =>
        dest < (aState crypto codec cparams st).nodes.length ∧
          (aState crypto codec cparams st).nodes[dest]!.isSome = true
      | .global _ => False) :
    let st' := nextSt crypto addr codec st tr
    let r :=
      AbstractLogManager.fetchreachAt (privateCall crypto codec) crypto codec
      (aState crypto codec cparams st) (aTrans crypto addr codec cparams st tr) k
    (Dafny.IMap.Mem (fetchreachOf codec st') k ↔ r.isSome = true) ∧
    (∀ h : Dafny.IMap.Mem (fetchreachOf codec st') k,
      Dafny.IMap.get (fetchreachOf codec st') k h = r.get!) := by
  intro st' r
  apply dl_opt_mem_get
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact h3.elim
  simp only at h3
  have hb := mc_aTrans_base (addr := addr) crypto codec cparams st dest ctx l
  have habs :
      (aTrans crypto addr codec cparams st (.local_ dest ctx l)).abs.fetchreach =
      fetchreachOf codec (nextSt crypto addr codec st (.local_ dest ctx l)) := by
    simp [aTrans, interpretTransition]
  have hH := dl_honest_next (.local_ dest ctx l) h2
  have hI := invar_next crypto (addr := addr) codec cparams st (.local_ dest ctx l) h2
  simp only at hI
  have hN := dl_net_step crypto (addr := addr) codec st (.local_ dest ctx l) h2.dir
  simp only at hN
  have hPS := pending_step crypto (addr := addr) codec st (.local_ dest ctx l) h2.dir
  simp only at hPS
  have hfr : (aState crypto codec cparams st).extra.fetchreach =
      fetchreachOf codec st := rfl
  have hT : (aState crypto codec cparams st).time = st.sched.time := rfl
  have hDl : (aState crypto codec cparams st).delay = st.sched.delay := rfl
  have hSt : (aState crypto codec cparams st).stable = st.sched.stable := rfl
  have hokS : AbstractLogManager.SendsFetch (privateCall crypto codec) crypto
      (aState crypto codec cparams st)
        (aTrans crypto addr codec cparams st (.local_ dest ctx l)) k →
      EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.local_ dest ctx l :
        LogManagerNetwork.Transition Nonce) := by
    intro hsv
    cases l with
    | timeout t =>
      refine ⟨h3.1, h3.2, ?_⟩
      simp only [AbstractLogManager.SendsFetch, hb,
        AbstractLogManager.TicksDue,
        AbstractLogManager.voterAsked, EnumeratedNetwork.transitionEvent, reduceCtorEq,
          or_false] at hsv
      exact hsv.2.2.1.2.1
    | interrupt => exact ⟨h3.1, h3.2, trivial⟩
    | message c s m p => exact ⟨h3.1, h3.2, trivial⟩
  simp only [r, AbstractLogManager.fetchreachAt]
  rw [habs, hfr]
  simp only [st'] at *
  generalize hS' : nextSt crypto addr codec st (.local_ dest ctx l) = S' at *
  have htime : S'.sched.time = st.sched.time := by
    rw [hN.2.1, ite_eq_right (fun h => by cases h.1)]
  have hdel : S'.sched.delay = st.sched.delay := hPS.1
  have hInv' := hI.1
  refine dl_reach_gen _ _ _ (fetchCreated codec st.sched.pendingm k)
    (fetchCreated codec S'.sched.pendingm k) _ (HonestAt st.nodes k.2.1)
      (HonestAt S'.nodes k.2.1)
    _ _ _ _ (by simp only [fetchreachOf, Dafny.IMap.ofPred, hdel]; rfl) rfl ?_
      (hH k.2.1) ?_ ?_ ?_
  · rw [honestNode_iff_guard, mc_a_nodes_length, mc_a_nodes_getElem!,
        Option.isSome_map]; rfl
  · intro x hx
    obtain ⟨e, he, -, hec⟩ := (fetchCreated_in codec _ k x).1 hx
    rw [← hec]; exact h2.net.2.1 e he
  · intro _ hd x hx
    obtain ⟨e, he, hev, hec⟩ := (fetchCreated_in codec _ k x).1 hx
    have hd' : HonestAt S'.nodes k.2.1 := (hH k.2.1).2 hd
    have h1' := hInv'.net.2.1 e he
    have h2' := ((hInv'.pend h1).1).1 e ⟨he, by rw [hev.1]; exact hd'.1⟩
    rw [htime, hdel, hec] at h2'
    rw [htime, hec] at h1'
    exact ⟨h1', h2'⟩
  · intro hdv hd
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨e, he, hev, hec⟩ := (fetchCreated_in codec _ k x).1 hx
      refine (fetchCreated_in codec _ k x).2 ⟨e, hPS.2.1 e ⟨he, ?_⟩, hev, hec⟩
      rintro ⟨hm, rfl⟩
      cases l with
      | message c s m p =>
        have hR := rch_removed_fetch crypto (addr := addr) codec cparams st _ k h1 h2
            trivial ⟨he, hev⟩
        simp only at hR
        apply hdv
        simp only [hb]
        exact hR
      | _ => exact hm.elim
    · intro x hx
      obtain ⟨e, he, hev, hec⟩ := (fetchCreated_in codec _ k x).1 hx
      by_cases hin : e ∈ st.sched.pendingm
      · exact Or.inl ((fetchCreated_in codec _ k x).2 ⟨e, hin, hev, hec⟩)
      · right
        have hok :
            EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.local_ dest ctx l :
            LogManagerNetwork.Transition Nonce) := by
          by_contra hnok
          exact hin (hPS.2.2.2.1 (fun h => hnok h.2) he)
        obtain ⟨hst, tx, htx, rfl⟩ := hPS.2.2.2.2.1 hok e ⟨he, hin⟩
        obtain ⟨hed, hes, hek⟩ := hev
        simp only at hed hes hek hec
        have hCF :=
          (step_fetch_forms crypto (addr := addr) codec cparams st (.local_ dest ctx l) h1 h2
          ⟨trivial, hok⟩).1 tx ⟨htx, by rw [hek]; rfl⟩
        rw [hek] at hCF
        simp only [Option.get!_some] at hCF
        have hSV :=
          (sendsFetch_is crypto (addr := addr) codec cparams st (.local_ dest ctx l) h1 h2
          ⟨trivial, hok⟩).2.2 k hd.1
        exact ⟨⟨hSt ▸ hst, hSV.2 ⟨hes.symm, hed ▸ hCF.2⟩⟩, hec.symm⟩
    · rintro ⟨hst, hsv⟩
      have hok := hokS hsv
      have hSV :=
        ((sendsFetch_is crypto (addr := addr) codec cparams st (.local_ dest ctx l) h1 h2
        ⟨trivial, hok⟩).2.2 k hd.1).1 hsv
      have htx :=
        (step_fetch_forms crypto (addr := addr) codec cparams st (.local_ dest ctx l) h1 h2
        ⟨trivial, hok⟩).2 k.2.1 k.2.2 hSV.2
      have hev := hPS.2.2.2.2.2.1 ⟨hok, hSt ▸ hst⟩ _ htx
      refine (fetchCreated_in codec _ k _).2
          ⟨_, hev, ⟨rfl, hSV.1.symm, ?_⟩, rfl⟩
      simp only [AbstractLogManager.fetchOf, fetchMsg,
          decodes codec _ h1, hSV.1]

theorem decreach_next_at {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (tr : LogManagerNetwork.Transition Nonce)
    (k : NodeID × SeqNum × Nat × ValueCertificate)
    (h1 : Codec.Invertible codec) (h2 : InvarHelper crypto addr codec cparams st)
    (h3 : match tr with | .local_ dest _ _ => HonestAt st.nodes dest
                         | .global _ => False)
    (h4 : match tr with
      | .local_ dest _ _ =>
        dest < (aState crypto codec cparams st).nodes.length ∧
          (aState crypto codec cparams st).nodes[dest]!.isSome = true
      | .global _ => False) :
    let st' := nextSt crypto addr codec st tr
    let r :=
      AbstractLogManager.decreachAt (privateCall crypto codec) crypto codec
      (aState crypto codec cparams st) (aTrans crypto addr codec cparams st tr) k
    (Dafny.IMap.Mem (decreachOf codec st') k ↔ r.isSome = true) ∧
    (∀ h : Dafny.IMap.Mem (decreachOf codec st') k,
      Dafny.IMap.get (decreachOf codec st') k h = r.get!) := by
  intro st' r
  apply dl_opt_mem_get
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact h3.elim
  simp only at h3
  have hb := mc_aTrans_base (addr := addr) crypto codec cparams st dest ctx l
  have habs :
      (aTrans crypto addr codec cparams st (.local_ dest ctx l)).abs.decreach =
      decreachOf codec (nextSt crypto addr codec st (.local_ dest ctx l)) := by
    simp [aTrans, interpretTransition]
  have hH := dl_honest_next (.local_ dest ctx l) h2
  have hI := invar_next crypto (addr := addr) codec cparams st (.local_ dest ctx l) h2
  simp only at hI
  have hN := dl_net_step crypto (addr := addr) codec st (.local_ dest ctx l) h2.dir
  simp only at hN
  have hPS := pending_step crypto (addr := addr) codec st (.local_ dest ctx l) h2.dir
  simp only at hPS
  have hdr : (aState crypto codec cparams st).extra.decreach = decreachOf codec st :=
      rfl
  have hT : (aState crypto codec cparams st).time = st.sched.time := rfl
  have hDl : (aState crypto codec cparams st).delay = st.sched.delay := rfl
  have hSt : (aState crypto codec cparams st).stable = st.sched.stable := rfl
  have hokS :
      AbstractLogManager.SendsDecision (privateCall crypto codec) crypto
      (aState crypto codec cparams st)
        (aTrans crypto addr codec cparams st (.local_ dest ctx l)) k →
      EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.local_ dest ctx l :
        LogManagerNetwork.Transition Nonce) := by
    intro hsv
    cases l with
    | timeout t =>
      simp only [AbstractLogManager.SendsDecision, hb, EnumeratedNetwork.transitionEvent]
          at hsv
    | interrupt => exact ⟨h3.1, h3.2, trivial⟩
    | message c s m p => exact ⟨h3.1, h3.2, trivial⟩
  simp only [r, AbstractLogManager.decreachAt]
  rw [habs, hdr]
  simp only [st'] at *
  generalize hS' : nextSt crypto addr codec st (.local_ dest ctx l) = S' at *
  have htime : S'.sched.time = st.sched.time := by
    rw [hN.2.1, ite_eq_right (fun h => by cases h.1)]
  have hdel : S'.sched.delay = st.sched.delay := hPS.1
  have hInv' := hI.1
  refine dl_reach_gen _ _ _ (decCreated codec st.sched.pendingm k)
    (decCreated codec S'.sched.pendingm k) _ (HonestAt st.nodes k.1)
      (HonestAt S'.nodes k.1)
    _ _ _ _ (by simp only [decreachOf, Dafny.IMap.ofPred, hdel]; rfl) rfl ?_
      (hH k.1) ?_ ?_ ?_
  · rw [honestNode_iff_guard, mc_a_nodes_length, mc_a_nodes_getElem!,
        Option.isSome_map]; rfl
  · intro x hx
    obtain ⟨e, he, -, hec⟩ := (decCreated_in codec _ k x).1 hx
    rw [← hec]; exact h2.net.2.1 e he
  · intro _ hd x hx
    obtain ⟨e, he, hev, hec⟩ := (decCreated_in codec _ k x).1 hx
    have hd' : HonestAt S'.nodes k.1 := (hH k.1).2 hd
    have h1' := hInv'.net.2.1 e he
    have h2' := ((hInv'.pend h1).1).1 e ⟨he, by rw [hev.1]; exact hd'.1⟩
    rw [htime, hdel, hec] at h2'
    rw [htime, hec] at h1'
    exact ⟨h1', h2'⟩
  · intro hdv hd
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨e, he, hev, hec⟩ := (decCreated_in codec _ k x).1 hx
      refine (decCreated_in codec _ k x).2 ⟨e, hPS.2.1 e ⟨he, ?_⟩, hev, hec⟩
      rintro ⟨hm, rfl⟩
      cases l with
      | message c s m p =>
        have hR :=
            rch_removed_dec crypto (addr := addr) codec cparams st _ k h1 h2 trivial ⟨he, hev⟩
        simp only at hR
        apply hdv
        simp only [hb]
        exact hR
      | _ => exact hm.elim
    · intro x hx
      obtain ⟨e, he, hev, hec⟩ := (decCreated_in codec _ k x).1 hx
      by_cases hin : e ∈ st.sched.pendingm
      · exact Or.inl ((decCreated_in codec _ k x).2 ⟨e, hin, hev, hec⟩)
      · right
        have hok :
            EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.local_ dest ctx l :
            LogManagerNetwork.Transition Nonce) := by
          by_contra hnok
          exact hin (hPS.2.2.2.1 (fun h => hnok h.2) he)
        obtain ⟨hst, tx, htx, rfl⟩ := hPS.2.2.2.2.1 hok e ⟨he, hin⟩
        obtain ⟨hed, hek⟩ := hev
        simp only at hed hek hec
        have hCF :=
          (step_dec_forms crypto (addr := addr) codec cparams st (.local_ dest ctx l) h1 h2
          ⟨trivial, hok⟩).1 tx ⟨htx, by rw [hek]; rfl⟩
        rw [hek] at hCF
        simp only [Option.get!_some] at hCF
        have hSV :=
          (sends_dec_is crypto (addr := addr) codec cparams st (.local_ dest ctx l) h1 h2
          ⟨trivial, hok⟩).2.2 k
        exact ⟨⟨hSt ▸ hst, hSV.2 (hed ▸ hCF)⟩, hec.symm⟩
    · rintro ⟨hst, hsv⟩
      have hok := hokS hsv
      have hSV :=
        ((sends_dec_is crypto (addr := addr) codec cparams st (.local_ dest ctx l) h1 h2
        ⟨trivial, hok⟩).2.2 k).1 hsv
      obtain ⟨tx, htx, htd, htk⟩ :=
        (step_dec_forms crypto (addr := addr) codec cparams st (.local_ dest ctx l) h1
        h2 ⟨trivial, hok⟩).2 k.1 k.2.1 k.2.2.1 k.2.2.2 hSV
      have hev := hPS.2.2.2.2.2.1 ⟨hok, hSt ▸ hst⟩ _ htx
      exact (decCreated_in codec _ k _).2 ⟨_, hev, ⟨htd, htk⟩, rfl⟩

theorem stablereach_next_at {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (tr : LogManagerNetwork.Transition Nonce)
    (k : NodeID × SeqNum)
    (h1 : Codec.Invertible codec) (h2 : InvarHelper crypto addr codec cparams st)
    (h3 : match tr with | .local_ dest _ _ => HonestAt st.nodes dest
                         | .global _ => False)
    (h4 : match tr with
      | .local_ dest _ _ =>
        dest < (aState crypto codec cparams st).nodes.length ∧
          (aState crypto codec cparams st).nodes[dest]!.isSome = true
      | .global _ => False) :
    let st' := nextSt crypto addr codec st tr
    let r :=
      AbstractLogManager.stablereachAt (privateCall crypto codec) crypto codec
      (aState crypto codec cparams st) (aTrans crypto addr codec cparams st tr) k
    (Dafny.IMap.Mem (stablereachOf codec st') k ↔ r.isSome = true) ∧
    (∀ h : Dafny.IMap.Mem (stablereachOf codec st') k,
      Dafny.IMap.get (stablereachOf codec st') k h = r.get!) := by
  intro st' r
  apply dl_opt_mem_get
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact h3.elim
  simp only at h3
  have hb := mc_aTrans_base (addr := addr) crypto codec cparams st dest ctx l
  have habs :
      (aTrans crypto addr codec cparams st (.local_ dest ctx l)).abs.stablereach =
      stablereachOf codec (nextSt crypto addr codec st (.local_ dest ctx l)) := by
    simp [aTrans, interpretTransition]
  have hH := dl_honest_next (.local_ dest ctx l) h2
  have hI := invar_next crypto (addr := addr) codec cparams st (.local_ dest ctx l) h2
  simp only at hI
  have hN := dl_net_step crypto (addr := addr) codec st (.local_ dest ctx l) h2.dir
  simp only at hN
  have hPS := pending_step crypto (addr := addr) codec st (.local_ dest ctx l) h2.dir
  simp only at hPS
  have hsr : (aState crypto codec cparams st).extra.stablereach =
      stablereachOf codec st := rfl
  have hT : (aState crypto codec cparams st).time = st.sched.time := rfl
  have hDl : (aState crypto codec cparams st).delay = st.sched.delay := rfl
  have hSt : (aState crypto codec cparams st).stable = st.sched.stable := rfl
  have hokS : AbstractLogManager.SendsStable (privateCall crypto codec) crypto
      (aState crypto codec cparams st)
        (aTrans crypto addr codec cparams st (.local_ dest ctx l)) k →
      EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.local_ dest ctx l :
        LogManagerNetwork.Transition Nonce) := by
    intro hsv
    cases l with
    | timeout t =>
      rcases hsv with hsv | hsv
      · simp only [AbstractLogManager.SendsStableAns, hb, EnumeratedNetwork.transitionEvent,
          AbstractLogManager.staleAsker, reduceCtorEq, false_and] at hsv
      · have h' : t ≤ (aState crypto codec cparams st).time := by
          simp only [AbstractLogManager.SendsNudge, AbstractLogManager.TicksDue, hb] at hsv
          exact hsv.1.2.1
        exact ⟨h3.1, h3.2, h'⟩
    | interrupt => exact ⟨h3.1, h3.2, trivial⟩
    | message c s m p => exact ⟨h3.1, h3.2, trivial⟩
  simp only [r, AbstractLogManager.stablereachAt]
  rw [habs, hsr]
  simp only [st'] at *
  generalize hS' : nextSt crypto addr codec st (.local_ dest ctx l) = S' at *
  have htime : S'.sched.time = st.sched.time := by
    rw [hN.2.1, ite_eq_right (fun h => by cases h.1)]
  have hdel : S'.sched.delay = st.sched.delay := hPS.1
  have hInv' := hI.1
  refine dl_reach_gen _ _ _ (stableCreated codec st.sched.pendingm k)
    (stableCreated codec S'.sched.pendingm k) _ (HonestAt st.nodes k.1)
      (HonestAt S'.nodes k.1)
    _ _ _ _ (by simp only [stablereachOf, Dafny.IMap.ofPred, hdel]; rfl) rfl ?_
      (hH k.1) ?_ ?_ ?_
  · rw [honestNode_iff_guard, mc_a_nodes_length, mc_a_nodes_getElem!,
        Option.isSome_map]; rfl
  · intro x hx
    obtain ⟨e, he, -, hec⟩ := (stableCreated_in codec _ k x).1 hx
    rw [← hec]; exact h2.net.2.1 e he
  · intro _ hd x hx
    obtain ⟨e, he, hev, hec⟩ := (stableCreated_in codec _ k x).1 hx
    have hd' : HonestAt S'.nodes k.1 := (hH k.1).2 hd
    have h1' := hInv'.net.2.1 e he
    have h2' := ((hInv'.pend h1).1).1 e ⟨he, by rw [hev.1]; exact hd'.1⟩
    rw [htime, hdel, hec] at h2'
    rw [htime, hec] at h1'
    exact ⟨h1', h2'⟩
  · intro hdv hd
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨e, he, hev, hec⟩ := (stableCreated_in codec _ k x).1 hx
      refine (stableCreated_in codec _ k x).2 ⟨e, hPS.2.1 e ⟨he, ?_⟩, hev, hec⟩
      rintro ⟨hm, rfl⟩
      cases l with
      | message c s m p =>
        have hR :=
            rch_removed_stab crypto (addr := addr) codec cparams st _ k h1 h2 trivial ⟨he, hev⟩
        simp only at hR
        apply hdv
        simp only [hb]
        exact ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2 hd⟩
      | _ => exact hm.elim
    · intro x hx
      obtain ⟨e, he, hev, hec⟩ := (stableCreated_in codec _ k x).1 hx
      by_cases hin : e ∈ st.sched.pendingm
      · exact Or.inl ((stableCreated_in codec _ k x).2 ⟨e, hin, hev, hec⟩)
      · right
        have hok :
            EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.local_ dest ctx l :
            LogManagerNetwork.Transition Nonce) := by
          by_contra hnok
          exact hin (hPS.2.2.2.1 (fun h => hnok h.2) he)
        obtain ⟨hst, tx, htx, rfl⟩ := hPS.2.2.2.2.1 hok e ⟨he, hin⟩
        obtain ⟨hed, hpos, hks, hk2⟩ := hev
        simp only at hed hks hk2 hec
        have hkl : k.1 < st.nodes.length := by
          first | exact hd.1 | exact ((hH k.1).2 hd).1 | exact ((hH k.1).1 hd).1
        cases l with
        | timeout t =>
          obtain ⟨hm, hNS⟩ := (step_nudge_forms crypto (addr := addr) codec cparams st
            (.local_ dest ctx (.timeout t)) h1 h2 ⟨trivial, hok⟩).1 tx
              ⟨htx, hks, by rw [hk2]; exact Nat.pos_iff_ne_zero.1 hpos⟩
          have hw : k.2 = ctx.wm () := by
            rw [← hk2, hm]
            simp [AbstractLogManager.stableOf, nudgeMsg, stableMsg, decodes codec _ h1,
              SpecLibrary.unpack_pack]
          refine ⟨⟨hSt ▸ hst, Or.inr ((sends_nudge_is crypto (addr := addr) codec cparams st
            dest ctx (.timeout t) h1 h2 hok k hkl).2 ?_)⟩, hec.symm⟩
          rw [← hed, hw]; exact hNS
        | _ =>
        have hCF :=
          (step_stab_forms crypto (addr := addr) codec cparams st (.local_ dest ctx _) h1 h2
          ⟨trivial, hok⟩ (fun _ _ _ h => by cases h)).1 tx
            ⟨htx, hks, by rw [hk2]; exact Nat.pos_iff_ne_zero.1 hpos⟩
        obtain ⟨⟨full, hmsg, -⟩, hCF2⟩ := hCF
        have hlow : k.2 = st.nodes[dest]!.get!.ledger.low := by
          rw [← hk2, hmsg]
          simp [AbstractLogManager.stableOf, stableMsg, decodes codec _ h1,
            SpecLibrary.unpack_pack]
        have hSV :=
          (sends_stab_is crypto (addr := addr) codec cparams st (.local_ dest ctx _) h1 h2
          ⟨trivial, hok⟩).2.2 k
        exact ⟨⟨hSt ▸ hst, Or.inl (hSV.2 (by rw [← hed, hlow]; exact hCF2))⟩, hec.symm⟩
    · rintro ⟨hst, hsv⟩
      have hok := hokS hsv
      rcases hsv with hsv | hsv
      swap
      ·
        have hkl : k.1 < st.nodes.length := by
          first | exact hd.1 | exact ((hH k.1).2 hd).1 | exact ((hH k.1).1 hd).1
        cases l with
        | timeout t =>
          have hNS := (sends_nudge_is crypto (addr := addr) codec cparams st dest ctx
            (.timeout t) h1 h2 hok k hkl).1 hsv
          have htx := (step_nudge_forms crypto (addr := addr) codec cparams st
            (.local_ dest ctx (.timeout t)) h1 h2 ⟨trivial, hok⟩).2 k.1 k.2 hNS
          have hev := hPS.2.2.2.2.2.1 ⟨hok, hSt ▸ hst⟩ _ htx
          obtain ⟨-, -, hlow, hk2, -⟩ := hNS
          refine (stableCreated_in codec _ k _).2 ⟨_, hev, ⟨rfl, ?_, ?_⟩, rfl⟩
          · rw [hk2]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) hlow
          · simp [AbstractLogManager.stableOf, nudgeMsg, stableMsg,
              decodes codec _ h1, hk2, SpecLibrary.unpack_pack]
        | interrupt =>
          simp [AbstractLogManager.SendsNudge, AbstractLogManager.TicksDue, hb] at hsv
        | message c s m p =>
          simp [AbstractLogManager.SendsNudge, AbstractLogManager.TicksDue, hb] at hsv
      have hnt : ∀ (d : NodeID) (c : LogManagerAPI.Context) (t : Time),
          (EnumeratedNetwork.Transition.local_ dest ctx l :
            LogManagerNetwork.Transition Nonce) ≠ .local_ d c (.timeout t) := by
        intro d c t he
        cases he
        simp [AbstractLogManager.SendsStableAns, hb, EnumeratedNetwork.transitionEvent,
          AbstractLogManager.staleAsker] at hsv
      have hSV :=
        ((sends_stab_is crypto (addr := addr) codec cparams st (.local_ dest ctx l) h1 h2
        ⟨trivial, hok⟩).2.2 k).1 hsv
      obtain ⟨full, htx⟩ :=
        (step_stab_forms crypto (addr := addr) codec cparams st (.local_ dest ctx l) h1 h2
        ⟨trivial, hok⟩ hnt).2 k.1 k.2 hSV
      have hev := hPS.2.2.2.2.2.1 ⟨hok, hSt ▸ hst⟩ _ htx
      have hpos := dl_staleAsker_pos codec _ _ _ hSV.2.2.1
      refine (stableCreated_in codec _ k _).2 ⟨_, hev, ⟨rfl, ?_, ?_⟩, rfl⟩
      · rw [hSV.2.1]; exact hpos
      · simp [AbstractLogManager.stableOf, stableMsg,
            decodes codec _ h1, hSV.2.1, SpecLibrary.unpack_pack]

private theorem dl_i_map_of_pred {K V : Type} (m : K → Option V) (P : K → Prop)
    [DecidablePred P] (f : K → V) (h1 : ∀ k, Dafny.IMap.Mem m k ↔ P k)
    (h2 : ∀ k (h : Dafny.IMap.Mem m k), Dafny.IMap.get m k h = f k) :
    m = Dafny.IMap.ofPred P f := by
  funext k
  unfold Dafny.IMap.ofPred
  by_cases hk : P k
  · rw [ite_eq_left hk, Dafny.IMap.get_eq m k ((h1 k).2 hk), h2]
  · rw [ite_eq_right hk]
    have : ¬ Dafny.IMap.Mem m k := fun h => hk ((h1 k).1 h)
    unfold Dafny.IMap.Mem at this
    cases hc : m k <;> simp_all

theorem rch_deadlines_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State)
    (tr : LogManagerNetwork.Transition Nonce) (h1 : Codec.Invertible codec)
    (h2 : InvarHelper crypto addr codec cparams st)
    (h3 : match tr with | .local_ dest _ _ => HonestAt st.nodes dest
                         | .global _ => False)
    (h4 : match tr with
      | .local_ dest _ _ =>
        dest < (aState crypto codec cparams st).nodes.length ∧
          (aState crypto codec cparams st).nodes[dest]!.isSome = true
      | .global _ => False) :
    (aTrans crypto addr codec cparams st tr).base = tr ∧
    (let st' := nextSt crypto addr codec st tr
     let ast := aState crypto codec cparams st
     let atr := aTrans crypto addr codec cparams st tr
     let pcall := privateCall crypto codec
     ckreachOf codec st' = AbstractLogManager.nextCkreach pcall crypto
       codec ast atr ∧
     fetchreachOf codec st' = AbstractLogManager.nextFetchreach pcall crypto
       codec ast atr ∧
     decreachOf codec st' = AbstractLogManager.nextDecreach pcall crypto
       codec ast atr ∧
     stablereachOf codec st' = AbstractLogManager.nextStablereach pcall crypto
       codec ast atr) := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact h3.elim
  refine ⟨mc_aTrans_base crypto (addr := addr) codec cparams st dest ctx l, ?_, ?_, ?_, ?_⟩
  · funext k
    exact congrFun (dl_i_map_of_pred _ _ _
      (fun k => (ckreach_next_at crypto (addr := addr) codec cparams st _ k h1 h2 h3 h4).1)
      (fun k => (ckreach_next_at crypto (addr := addr) codec cparams st _ k h1 h2 h3 h4).2)) k
  · funext k
    exact congrFun (dl_i_map_of_pred _ _ _
      (fun k => (fetchreach_next_at crypto (addr := addr) codec cparams st _ k h1 h2 h3 h4).1)
      (fun k => (fetchreach_next_at crypto (addr := addr) codec cparams st _ k h1 h2 h3 h4).2))
        k
  · funext k
    exact congrFun (dl_i_map_of_pred _ _ _
      (fun k => (decreach_next_at crypto (addr := addr) codec cparams st _ k h1 h2 h3 h4).1)
      (fun k => (decreach_next_at crypto (addr := addr) codec cparams st _ k h1 h2 h3 h4).2)) k
  · funext k
    exact congrFun (dl_i_map_of_pred _ _ _
      (fun k => (stablereach_next_at crypto (addr := addr) codec cparams st _ k h1 h2 h3 h4).1)
      (fun k =>
          (stablereach_next_at crypto (addr := addr) codec cparams st _ k h1 h2 h3 h4).2)) k

private theorem dl_deadlines_same
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (st st' : LogManagerNetwork.State)
    (hH : ∀ i, HonestAt st'.nodes i ↔ HonestAt st.nodes i)
    (hdel : st'.sched.delay = st.sched.delay)
    (hp : ∀ e, HonestAt st.nodes e.dest →
        (e ∈ st'.sched.pendingm ↔ e ∈ st.sched.pendingm)) :
    ckreachOf codec st' = ckreachOf codec st ∧ fetchreachOf codec st' =
     fetchreachOf codec st ∧ decreachOf codec st' = decreachOf codec st ∧
     stablereachOf codec st' = stablereachOf codec st := by
  have hFin : ∀ (Ev : EnumeratedNetwork.MessageEvent → Prop) [DecidablePred Ev] (d : Nat),
      HonestAt st.nodes d → (∀ e, Ev e → e.dest = d) →
      (st'.sched.pendingm.filter Ev).image (fun e => e.created) =
        (st.sched.pendingm.filter Ev).image (fun e => e.created) := by
    intro Ev _ d hd hev
    ext x
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨e, ⟨he, hE⟩, hx⟩; exact ⟨e, ⟨(hp e (hev e hE ▸ hd)).1 he, hE⟩, hx⟩
    · rintro ⟨e, ⟨he, hE⟩, hx⟩; exact ⟨e, ⟨(hp e (hev e hE ▸ hd)).2 he, hE⟩, hx⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext k
    unfold ckreachOf Dafny.IMap.ofPred
    by_cases hk : HonestAt st.nodes k.2.1
    · simp only [hH, hk, ckCreated, hFin (fun e => CkEv codec e k) k.2.1 hk
        (fun e h => h.1), hdel, true_and]
    · simp only [hH, hk, false_and, ↓reduceIte]
  · funext k
    unfold fetchreachOf Dafny.IMap.ofPred
    by_cases hk : HonestAt st.nodes k.2.1
    · simp only [hH, hk, fetchCreated, hFin (fun e => FetchEv codec e k) k.2.1
          hk (fun e h => h.1), hdel, true_and]
    · simp only [hH, hk, false_and, ↓reduceIte]
  · funext k
    unfold decreachOf Dafny.IMap.ofPred
    by_cases hk : HonestAt st.nodes k.1
    · simp only [hH, hk, decCreated, hFin (fun e => DecEv codec e k) k.1 hk
        (fun e h => h.1), hdel, true_and]
    · simp only [hH, hk, false_and, ↓reduceIte]
  · funext k
    unfold stablereachOf Dafny.IMap.ofPred
    by_cases hk : HonestAt st.nodes k.1
    · simp only [hH, hk, stableCreated, hFin (fun e => StabEv codec e k) k.1 hk
          (fun e h => h.1), hdel, true_and]
    · simp only [hH, hk, false_and, ↓reduceIte]

theorem deadlines_stay {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (tr : LogManagerNetwork.Transition Nonce)
    (h1 : InvarHelper crypto addr codec cparams st)
    (h2 :
        ¬ (match tr with | .local_ dest _ _ => HonestAt st.nodes dest
                          | .global _ => False)) :
    let st' := nextSt crypto addr codec st tr
    ckreachOf codec st' = ckreachOf codec st ∧ fetchreachOf codec st' =
      fetchreachOf codec st ∧
    decreachOf codec st' = decreachOf codec st ∧
    stablereachOf codec st' = stablereachOf codec st := by
  dsimp only
  have hH := dl_honest_next tr h1
  have hsh := nextState_shape crypto (addr := addr) codec st tr h1.dir
  have hh := schedHandle_facts st.sched tr
  have hP : (nextSt crypto addr codec st tr).sched.delay = st.sched.delay ∧
      (∀ e, HonestAt st.nodes e.dest →
        (e ∈ (nextSt crypto addr codec st tr).sched.pendingm ↔
            e ∈ st.sched.pendingm)) := by
    rcases tr with g | ⟨dest, ctx, l⟩
    · simp only at hsh
      have hs2 : (nextSt crypto addr codec st (.global g)).sched.delay =
          st.sched.delay ∧ (nextSt crypto addr codec st (.global g)).sched.pendingm =
            st.sched.pendingm := by
        split at hsh <;> rw [hsh.2] <;> (try cases g) <;> exact ⟨rfl, rfl⟩
      exact ⟨hs2.1, fun e _ => by rw [hs2.2]⟩
    · simp only at hsh hh h2
      have hok :
          ¬ EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.local_ dest ctx l :
          LogManagerNetwork.Transition Nonce) := fun h => h2 ⟨h.1, h.2.1⟩
      rw [ite_eq_right hok] at hsh
      rw [hsh.2]
      cases l with
      | message c s m p =>
        refine ⟨hh.2.2.1, fun e he => ?_⟩
        simp only
        rw [hh.2.2.2.2.2.1]
        simp only [Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · exact fun h => h.1
        · intro h; refine ⟨h, fun hr => h2 ?_⟩; rw [hr] at he; exact he
      | timeout t =>
        exact ⟨hh.2.2.1, fun e _ => by simp only; rw [hh.2.2.2.2.2.2.1]⟩
      | interrupt => exact ⟨rfl, fun e _ => Iff.rfl⟩
  exact dl_deadlines_same codec st (nextSt crypto addr codec st tr) hH hP.1 hP.2

theorem ckcast_same (codec : Codec.Bytes LogManagerImplementation.Message)
    (st : LogManagerNetwork.State) (st' : LogManagerNetwork.State)
    (h1 : st'.nodes = st.nodes ∧ st'.sched.signed = st.sched.signed) :
    ckcastOf crypto codec st' = ckcastOf crypto codec st := by
  simp only [ckcastOf, h1.1, h1.2]

private theorem dl_ckcast_mem
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (st : LogManagerNetwork.State) (num : SeqNum) :
    Dafny.IMap.Mem (ckcastOf crypto codec st) num := by
  simp [Dafny.IMap.Mem, ckcastOf, ckcastParts, Dafny.IMap.ofPred]

private theorem dl_ckcast_get
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (st : LogManagerNetwork.State) (num : SeqNum)
    (hm : Dafny.IMap.Mem (ckcastOf crypto codec st) num) :
    Dafny.IMap.get (ckcastOf crypto codec st) num hm =
      ckcastNum crypto codec st.nodes st.sched.signed num := by
  simp [Dafny.IMap.get, ckcastOf, ckcastParts, Dafny.IMap.ofPred]

private theorem dl_of_finset_get {K V : Type} [DecidableEq K] (s : Finset K)
    (f : K → V) (k : K)
    (h : k ∈ Dafny.Map.ofFinset s f) : (Dafny.Map.ofFinset s f).get k h =
      f k := by
  have := Dafny.Map.get_eq_get? (Dafny.Map.ofFinset s f) k h
  rw [Dafny.Map.get?_ofFinset, ite_eq_left ((Dafny.Map.mem_ofFinset s f k).1 h)]
      at this
  exact (Option.some.inj this).symm

private theorem dl_ckcastNum_get
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (st : LogManagerNetwork.State) (num : SeqNum)
    (huniq : ∀ (h : NodeID) (n : SeqNum) (s s' : Runtime.Message),
      HonestAt st.nodes h ∧ SignedCheckpoint crypto codec st h n s ∧
        SignedCheckpoint crypto codec st h n s' →
        s = s') (h : NodeID) (s : Runtime.Message) :
    (ckcastNum crypto codec st.nodes st.sched.signed num).get? h = some s ↔
      HonestAt st.nodes h ∧ SignedCheckpoint crypto codec st h num s := by
  unfold ckcastNum
  rw [Dafny.Map.get?_ofFinset]
  by_cases hm : h ∈ (Finset.range st.nodes.length).filter (fun id =>
      HonestAt st.nodes id ∧
          ∃ state, SignedCk crypto codec st.sched.signed id num state)
  · rw [ite_eq_left hm]
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    simp only [hm.2.2, ↓reduceDIte, Option.some.injEq]
    have hc := Classical.choose_spec hm.2.2
    constructor
    · rintro rfl; exact ⟨hm.2.1, hc⟩
    · rintro ⟨hh, hs⟩; exact huniq h num _ _ ⟨hh, hc, hs⟩
  · rw [ite_eq_right hm]
    simp only [reduceCtorEq, false_iff]
    rintro ⟨hh, hs⟩
    exact hm
        (by simp only [Finset.mem_filter, Finset.mem_range]; exact
             ⟨hh.1, hh, s, hs⟩)

private theorem dl_opt_ext {α : Type} (a b : Option α)
    (h : ∀ x, a = some x ↔ b = some x) : a = b := by
  cases a with
  | none => cases b with
    | none => rfl
    | some y => exact absurd ((h y).2 rfl) (by simp)
  | some x => exact ((h x).1 rfl).symm

private theorem dl_ckcast_step {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (dest : Nat) (ctx : LogManagerAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (h1 : Codec.Invertible codec) (h2 : InvarHelper crypto addr codec cparams st)
    (hd : dest < st.nodes.length) (hs : st.nodes[dest]!.isSome = true)
    (num : SeqNum) :
    let st' := nextSt crypto addr codec st
      (.local_ dest ctx l : LogManagerNetwork.Transition Nonce)
    (stepCast st.nodes[dest]!.get!
        (.local_ dest ctx l : LogManagerNetwork.Transition Nonce) = none →
      ckcastNum crypto codec st'.nodes st'.sched.signed num =
        ckcastNum crypto codec st.nodes st.sched.signed num) ∧
    (∀ cn cs, stepCast st.nodes[dest]!.get!
        (.local_ dest ctx l : LogManagerNetwork.Transition Nonce) =
          some (cn, cs) →
      ckcastNum crypto codec st'.nodes st'.sched.signed num =
        if cn = num then (ckcastNum crypto codec st.nodes st.sched.signed num).insert
                          dest cs
        else ckcastNum crypto codec st.nodes st.sched.signed num) := by
  intro st'
  have hinv := mc_nodeInvarAt h2 dest hd hs
  have hH := dl_honest_next (.local_ dest ctx l) h2
  have hI := invar_next crypto (addr := addr) codec cparams st (.local_ dest ctx l) h2
  simp only at hI
  have hsh := nextState_shape crypto (addr := addr) codec st (.local_ dest ctx l) h2.dir
  have hSH := schedHandle_facts st.sched (.local_ dest ctx l)
  simp only at hsh hSH
  have huniq := ((h2.pend h1).2.1).2.1
  have huniq' := ((hI.1.pend h1).2.1).2.1
  have hexec := ((h2.pend h1).2.1).1
  have hgrow : st.sched.signed ⊆
      (nextSt crypto addr codec st (.local_ dest ctx l)).sched.signed := by
    by_cases hok :
        EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.local_ dest ctx l :
        LogManagerNetwork.Transition Nonce)
    · rw [ite_eq_left hok] at hsh
      rw [hsh.2, ← hSH.2.2.2.1]
      exact (schedTransmit_facts crypto (addr := addr) _ _ _ dest
        (nodesAtDir_dir h2.dir hd hs)
        (stepHandle_below_dir codec h2.dir hd hs ctx l)).2.2.2.2.1
    · rw [ite_eq_right hok] at hsh
      rw [hsh.2]
      cases l <;> simp only <;> first | exact subset_refl _ | rw [hSH.2.2.2.1]
  have hfresh : ∀ cv, stepCast st.nodes[dest]!.get! (.local_ dest ctx l) =
      some cv →
      SignedCheckpoint crypto codec (nextSt crypto addr codec st (.local_ dest ctx l))
        dest cv.1 cv.2 ∧ st.nodes[dest]!.get!.ledger.exec < cv.1 := by
    intro cv hcv
    have hok : EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.local_ dest ctx l :
        LogManagerNetwork.Transition Nonce) := by
      cases l with
      | timeout t => simp [stepCast] at hcv
      | interrupt => exact ⟨hd, hs, trivial⟩
      | message c s m p => exact ⟨hd, hs, trivial⟩
    have hSN :=
      stepNode crypto codec st (.local_ dest ctx l) ⟨trivial, hok⟩ hinv
      (h2.ck dest ⟨hd, hs⟩)
    unfold StepOut at hSN; dsimp only at hSN
    have hlast := hSN.2.2.2.2.2.2.2.2.1 (by rw [hcv]; rfl)
    rw [hcv] at hlast
    simp only [Option.get!_some] at hlast
    rw [ite_eq_left hok] at hsh
    have hsig :=
      (schedTransmit_facts crypto (addr := addr) (EnumeratedNetwork.schedHandle st.sched (.local_ dest ctx l))
      _ (stepHandle crypto codec st (.local_ dest ctx l)).2
        dest (nodesAtDir_dir h2.dir hd hs)
        (stepHandle_below_dir codec h2.dir hd hs ctx l)
        ).2.2.2.2.2.2.2.2.2.2.1 _ 0
      ⟨hlast.2.2.2, by simp⟩
    refine ⟨?_, hlast.1⟩
    simp only [SignedCheckpoint, SignedCk, hsh.2]
    simpa [voteRaw] using hsig
  generalize hC :
      stepCast st.nodes[dest]!.get! (.local_ dest ctx l) = c at hfresh
  have hstep : ∀ h s, HonestAt st.nodes h →
      SignedCheckpoint crypto codec (nextSt crypto addr codec st (.local_ dest ctx l)) h num
        s →
      SignedCheckpoint crypto codec st h num s ∨ (h = dest ∧ c = some (num, s)) := by
    intro h s hh hsg
    rcases signedCheckpoint_step crypto (addr := addr) codec cparams st (.local_ dest ctx l) h1
      h2 h num s hh hsg
      with h' | h'
    · exact Or.inl h'
    · simp only at h'; exact Or.inr
                    ⟨h'.2.1, by rw [← hC, ← h'.2.1]; exact h'.2.2⟩
  refine ⟨?_, ?_⟩
  · rintro rfl
    apply Dafny.Map.ext
    intro h
    apply dl_opt_ext
    intro s
    rw [dl_ckcastNum_get codec _ num huniq' h s]
    rw [dl_ckcastNum_get codec st num huniq h s, hH h]
    constructor
    · rintro ⟨hh, hsg⟩
      rcases hstep h s hh hsg with h' | h'
      · exact ⟨hh, h'⟩
      · cases h'.2
    · rintro ⟨hh, hsg⟩; exact ⟨hh, hgrow hsg⟩
  · rintro cn cs rfl
    apply Dafny.Map.ext
    intro h
    apply dl_opt_ext
    intro s
    rw [dl_ckcastNum_get codec _ num huniq' h s]
    by_cases hcn : cn = num
    · subst hcn
      rw [ite_eq_left rfl, Dafny.Map.get?_insert_eq]
      obtain ⟨hsf, hlt⟩ := hfresh _ rfl
      simp only at hsf hlt
      by_cases hhd : h = dest
      · subst hhd
        rw [ite_eq_left rfl, Option.some.injEq]
        constructor
        · rintro ⟨hh, hsg⟩
          rcases hstep h s ((hH h).1 hh) hsg with h' | h'
          · exfalso
            have := (hexec h cn s ⟨(hH h).1 hh, h'⟩).2.1
            exact absurd hlt (Nat.not_lt.2 this)
          · simp only [Option.some.injEq, Prod.mk.injEq] at h'; exact h'.2.2
        · rintro rfl; exact ⟨(hH h).2 ⟨hd, hs⟩, hsf⟩
      · rw [ite_eq_right hhd, dl_ckcastNum_get codec st cn huniq h s, hH h]
        constructor
        · rintro ⟨hh, hsg⟩
          rcases hstep h s hh hsg with h' | h'
          · exact ⟨hh, h'⟩
          · exact (hhd h'.1).elim
        · rintro ⟨hh, hsg⟩; exact ⟨hh, hgrow hsg⟩
    · rw [ite_eq_right hcn, dl_ckcastNum_get codec st num huniq h s, hH h]
      constructor
      · rintro ⟨hh, hsg⟩
        rcases hstep h s hh hsg with h' | h'
        · exact ⟨hh, h'⟩
        · simp only [Option.some.injEq, Prod.mk.injEq]
              at h'; exact (hcn h'.2.1).elim
      · rintro ⟨hh, hsg⟩; exact ⟨hh, hgrow hsg⟩

theorem ckcast_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State)
    (tr : LogManagerNetwork.Transition Nonce) (h1 : Codec.Invertible codec)
    (h2 : InvarHelper crypto addr codec cparams st)
    (h3 : match tr with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False) :
    let ast := aState crypto codec cparams st
    let atr := aTrans crypto addr codec cparams st tr
    (match atr.base with
      | .local_ dest _ _ => dest < ast.nodes.length ∧
          ast.nodes[dest]!.isSome = true
      | .global _ => False) ∧
    ckcastOf crypto codec (nextSt crypto addr codec st tr) =
      AbstractLogManager.nextCkcast (privateCall crypto codec) crypto
        codec ast atr := by
  intro ast atr
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact h3.elim
  obtain ⟨hd, hs⟩ := h3
  have hb := mc_aTrans_base (addr := addr) crypto codec cparams st dest ctx l
  have hA := a_nodeAt (crypto := crypto) codec cparams st dest
  refine
      ⟨by simp only [atr, hb]; exact
           ⟨by rw [hA.1]; exact hd, by rw [hA.2.1 hd]; exact hs⟩, ?_⟩
  have hinv := mc_nodeInvarAt h2 dest hd hs
  have hn := hA.2.2 ⟨hd, hs⟩
  have hpar : (aState crypto codec cparams st).extra.params =
      interpretParams st.nodes := rfl
  have hc : AbstractLogManager.castAt (aState crypto codec cparams st).extra.params
      (aState crypto codec cparams st).extra.params.issuers
        (interpretNodeHelper crypto codec st.nodes[dest]!.get!)
      (aTrans crypto addr codec cparams st (.local_ dest ctx l)) =
      stepCast st.nodes[dest]!.get! (.local_ dest ctx l) := by
    have hl : stepLedger st.nodes[dest]!.get! ctx =
        (ExecutionLedger.step ctx.wellformed
        (interpretParams st.nodes).issuers (interpretParams st.nodes).period
        (interpretNodeHelper crypto codec st.nodes[dest]!.get!).ledger (ctx.record)
          (ctx.run)).1 := by
      simp only [stepLedger, hinv.issuers,
        hinv.period]; rfl
    cases l with
    | timeout t => simp [AbstractLogManager.castAt, hb, stepCast]
    | _ =>
      simp only [AbstractLogManager.castAt, hb, stepCast, castOf, ← hl, hpar,
        hinv.period, hinv.issuers]
      rfl
  funext num
  simp only [ast, atr, AbstractLogManager.nextCkcast, hb, hn, hc]
  have hck : (aState crypto codec cparams st).extra.ckcast = ckcastOf crypto codec st := rfl
  rw [hck]
  have hL : ∀ (S : LogManagerNetwork.State) n,
      ckcastOf crypto codec S n = some (ckcastNum crypto codec S.nodes S.sched.signed n) := by
    intro S n; simp [ckcastOf, ckcastParts, Dafny.IMap.ofPred]
  have hO : ∀ (f : SeqNum → Dafny.Map NodeID Runtime.Message) n,
      Dafny.IMap.ofPred (fun _ => True) f n = some (f n) := by
    intro f n; simp [Dafny.IMap.ofPred]
  simp only [dl_ckcast_mem codec st, ↓reduceDIte, dl_ckcast_get]
  rw [hL, hO]
  congr 1
  have hS := dl_ckcast_step crypto (addr := addr) codec cparams st dest ctx l h1 h2 hd hs num
  simp only at hS
  generalize stepCast st.nodes[dest]!.get! (.local_ dest ctx l) = c at hS
  rcases c with _ | ⟨cn, cs⟩
  · exact hS.1 rfl
  · exact hS.2 cn cs rfl

theorem checkpointMonotonic_ok {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LogManagerImplementation.Message) (priv : Private)
    (priv' : Private) (h1 : PrivLe priv priv') :
    AbstractLogManager.CheckpointMonotonic (privateCall crypto codec)
      priv priv' := by
  refine
    ⟨fun num cert hc => checkStable_mono crypto codec priv priv' num cert h1 hc,
    fun msg sigs hv => ?_⟩
  simp only [privateCall, ckVote] at hv ⊢
  rcases hd : codec.dec msg with _ | m
  · simp [hd] at hv
  cases m with
  | checkpoint voter craw =>
    simp only [hd] at hv ⊢
    by_cases hl : sigs.length = 1
    · rw [ite_eq_left hl] at hv ⊢
      rcases hr : codec.dec craw with _ | r
      · simp [hr] at hv
      cases r with
      | rawCheckpoint cnum state =>
        simp only [hr] at hv ⊢
        by_cases hver : EnumeratedNetwork.nodeVerify crypto
            (EnumeratedNetwork.honestNodes priv.nodes) priv.signed voter craw sigs[0]! ()
              = true
        · have hver' :=
              verifier_mono crypto priv priv' voter craw sigs[0]! h1 hver
          simp only [verifier] at hver'
          rw [ite_eq_left hver, ite_eq_left hver', ite_eq_left hl]
        · rw [ite_eq_right hver] at hv; simp at hv
      | _ => simp [hr] at hv
    · rw [ite_eq_right hl] at hv; simp at hv
  | _ => simp [hd] at hv

private theorem dl_aNext_extra {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (ast : AbstractLogManager.State Private)
    (atr : AbstractLogManager.Transition Private Nonce) :
    (aNext crypto codec ast atr).extra =
      AbstractLogManager.nextBase ((privateCall crypto) codec) crypto
        codec ast atr := by
  unfold aNext ProofBuilder.next
  rcases atr with ⟨b, ab⟩
  rcases b with g | ⟨dest, ctx, l⟩
  · cases g
    · simp [AbstractLogManager.nextBase]
    · simp only [AbstractLogManager.nextBase]; simp; split <;> rfl
    · simp [AbstractLogManager.nextBase]
  · simp

theorem extra_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (tr : LogManagerNetwork.Transition Nonce)
    (h1 : Codec.Invertible codec) (h2 : InvarHelper crypto addr codec cparams st) :
    let st' := nextSt crypto addr codec st tr
    (aState crypto codec cparams st').extra =
      (aNext crypto codec (aState crypto codec cparams st)
          (aTrans crypto addr codec cparams st tr)).extra := by
  intro st'
  rw [dl_aNext_extra]
  have hX : ∀ s, (aState crypto codec cparams s).extra =
      interpretExtra crypto codec cparams s := fun _ => rfl
  rw [hX]
  have hI := invar_next crypto (addr := addr) codec cparams st tr h2
  have hCl := clocks_next crypto (addr := addr) codec cparams st tr h2
  have hsh := nextState_shape crypto (addr := addr) codec st tr h2.dir
  have hSH := schedHandle_facts st.sched tr
  simp only at hI hCl hsh hSH
  have hstay : st'.nodes = st.nodes → st'.sched.signed = st.sched.signed →
      clocksOf st' = clocksOf st →
      (ckreachOf codec st' = ckreachOf codec st ∧ fetchreachOf codec st' =
        fetchreachOf codec st ∧ decreachOf codec st' = decreachOf codec st ∧
        stablereachOf codec st' = stablereachOf codec st) →
      interpretExtra crypto codec cparams st' = (aState crypto codec cparams st).extra := by
    intro hn hs hc hd
    rw [hX]
    have hcc := ckcast_same (crypto := crypto) codec st st' ⟨hn, hs⟩
    simp only [interpretExtra, hn, hs, hc, hd.1, hd.2.1,
      hd.2.2.1, hd.2.2.2, hcc]
  rcases tr with g | ⟨dest, ctx, l⟩
  · dsimp only at hsh hCl hSH
    have hNB :
        AbstractLogManager.nextBase ((privateCall crypto) codec) crypto codec
        (aState crypto codec cparams st) (aTrans crypto addr codec cparams st (.global g)) =
        (aState crypto codec cparams st).extra := by
      have : ∃ g', (aTrans crypto addr codec cparams st (.global g)).base =
          .global g' := by
        simp only [aTrans, NetworkAbstraction.filterTransition]
        split
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
      obtain ⟨g', hg⟩ := this
      simp only [AbstractLogManager.nextBase, hg]
    rw [hNB]
    have hsc : st'.nodes = st.nodes ∧ st'.sched.signed = st.sched.signed := by
      by_cases hok : EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.global g :
          LogManagerNetwork.Transition Nonce)
      · rw [ite_eq_left hok] at hsh
        cases g <;> exact ⟨hsh.1, by rw [hsh.2]⟩
      · rw [ite_eq_right hok] at hsh
        exact ⟨hsh.1, by rw [hsh.2]⟩
    have hCl' : clocksOf st' = clocksOf st := by simpa using hCl
    exact hstay hsc.1 hsc.2 hCl'
        (deadlines_stay crypto (addr := addr) codec cparams st _ h2 (fun h => h))
  · dsimp only at hsh hCl hSH
    have hb := mc_aTrans_base (addr := addr) crypto codec cparams st dest ctx l
    have hA := a_nodeAt (crypto := crypto) codec cparams st dest
    by_cases hd : HonestAt st.nodes dest
    · have hdA : dest < (aState crypto codec cparams st).nodes.length ∧
          (aState crypto codec cparams st).nodes[dest]!.isSome = true :=
        ⟨by rw [hA.1]; exact hd.1, by rw [hA.2.1 hd.1]; exact hd.2⟩
      simp only [AbstractLogManager.nextBase, hb]
      rw [honestNode_iff_guard, ite_eq_right (not_not.mpr hdA)]
      have hpriv :=
          dl_aTrans_abs (addr := addr) crypto codec cparams st (.local_ dest ctx l)
      have hCM :=
        checkpointMonotonic_ok crypto codec (aState crypto codec cparams st).extra.priv
        (aTrans crypto addr codec cparams st (.local_ dest ctx l)).abs.priv
        (by rw [hpriv]; exact hI.2.2.2.2.2.2)
      rw [ite_eq_left hCM, hpriv]
      have hCl' : clocksOf st' = AbstractLogManager.nextClocks
          (aState crypto codec cparams st)
          (aTrans crypto addr codec cparams st (.local_ dest ctx l)) := by
            simpa [hd] using hCl
      have hP : interpretParams st'.nodes =
          (aState crypto codec cparams st).extra.params := hI.2.2.2.2.2.1
      have hRD :=
          (rch_deadlines_next crypto (addr := addr) codec cparams st (.local_ dest ctx l)
          h1 h2 hd hdA).2
      simp only at hRD
      have hCC :=
          (ckcast_next crypto (addr := addr) codec cparams st (.local_ dest ctx l) h1 h2 hd).2
      simp only [interpretExtra, hCl', hP, show ckreachOf codec
                                                    st' = _ from hRD.1,
        show fetchreachOf codec st' = _ from hRD.2.1, show decreachOf codec
                                                       st' = _ from hRD.2.2.1,
        show stablereachOf codec st' = _ from hRD.2.2.2,
                                                       show ckcastOf crypto codec st' =
                                                        _ from hCC]
      rfl
    · have hNB :
          AbstractLogManager.nextBase ((privateCall crypto) codec) crypto codec
          (aState crypto codec cparams st)
            (aTrans crypto addr codec cparams st (.local_ dest ctx l)) =
          (aState crypto codec cparams st).extra := by
        simp only [AbstractLogManager.nextBase, hb]
        rw [honestNode_iff_guard, ite_eq_left]
        rintro ⟨h1, h2⟩
        rw [hA.1] at h1
        exact hd ⟨h1, by rw [← hA.2.1 h1]; exact h2⟩
      rw [hNB]
      have hok :
          ¬ EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.local_ dest ctx l :
          LogManagerNetwork.Transition Nonce) := fun h => hd ⟨h.1, h.2.1⟩
      rw [ite_eq_right hok] at hsh
      have hCl' : clocksOf st' = clocksOf st := by simpa [hd] using hCl
      have hs : st'.sched.signed = st.sched.signed := by
        rw [hsh.2]; cases l <;> simp only <;> first | rfl | exact hSH.2.2.2.1
      exact hstay hsh.1 hs hCl' (deadlines_stay crypto (addr := addr) codec cparams st _ h2 hd)

end LogManagerRemoveNetwork
