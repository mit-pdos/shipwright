import Lib4.Frontend.Step

open Runtime (NodeID Time Event Future)
open NodeRuntime (Verifier)
open ProtocolDefinitions (SeqNum Counter)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

macro "fomega" : tactic => `(tactic| ((try unfold FrontendImplementation.Counter at *) <;>
  (try unfold FrontendAPI.Counter at *) <;>
  (try unfold ProtocolDefinitions.Counter at *) <;>
  (try unfold Runtime.Time at *) <;> omega))

namespace FrontendRemoveNetwork

theorem mem_transmitMessages_lift {Nonce : Type}
    (crypto : EnumeratedNetwork.Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members} (d : Runtime.Directory.Indexed)
    (txs : TxBuf) (src time : Nat) (hd : (crypto.directory addr) = d.dir)
    (hb : ∀ tx ∈ txs, tx.dest < d.size) (e : EnumeratedNetwork.MessageEvent) :
    e ∈ EnumeratedNetwork.transmitMessages crypto addr (lift d txs) src time ↔
      ∃ tx ∈ txs, e = ⟨time, tx.dest, src, tx.msg, tx.sigs⟩ := by
  rw [EnumeratedNetwork.mem_transmitMessages]
  constructor
  · rintro ⟨x, hx, j, hj, rfl⟩
    obtain ⟨t, ht, htd, rfl⟩ := (mem_lift d txs x).1 hx
    rw [EnumeratedNetwork.resolve_address! crypto addr d hd htd] at hj
    cases hj
    exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, (mem_lift d txs _).2 ⟨t, ht, hb t ht, rfl⟩, t.dest,
      EnumeratedNetwork.resolve_address! crypto addr d hd (hb t ht), rfl⟩

theorem mem_sealMessages_lift (d : Runtime.Directory.Indexed) (txs : TxBuf)
    (src : Nat) (hb : ∀ tx ∈ txs, tx.dest < d.size) (env : EnumeratedNetwork.Envelope) :
    env ∈ EnumeratedNetwork.sealMessages (lift d txs) src ↔
      ∃ tx ∈ txs, ∃ i, i < tx.sigs.length ∧ env = ⟨src, tx.sigs[i]!⟩ := by
  simp only [EnumeratedNetwork.sealMessages, Finset.mem_biUnion, Dafny.Set.mem_ofFn]
  constructor
  · rintro ⟨x, hx, i, hi, rfl⟩
    obtain ⟨t, ht, -, rfl⟩ := (mem_lift d txs x).1 hx
    exact ⟨t, ht, i, hi, rfl⟩
  · rintro ⟨t, ht, i, hi, rfl⟩
    exact ⟨_, (mem_lift d txs _).2 ⟨t, ht, hb t ht, rfl⟩, i, hi, rfl⟩

theorem schedTransmit_facts {Nonce : Type}
    (crypto : EnumeratedNetwork.Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members} (sched : EnumeratedNetwork.Schedule)
    (d : Runtime.Directory.Indexed) (txs : TxBuf) (src : Nat)
    (hd : (crypto.directory addr) = d.dir) (hb : ∀ tx ∈ txs, tx.dest < d.size) :
    let sched' := EnumeratedNetwork.schedTransmit crypto addr sched (lift d txs) src
    sched'.stable = sched.stable ∧
    sched'.time = sched.time ∧
    sched'.donet = sched.donet ∧
    sched'.delay = sched.delay ∧
    sched.signed ⊆ sched'.signed ∧
    sched.pendingm ⊆ sched'.pendingm ∧
    (∀ e, e ∈ sched'.pendingm ∧ e ∉ sched.pendingm → e.created =
        sched.time ∧ e.src = src) ∧
    (∀ e (i : Nat), e ∈ sched'.pendingm ∧ e ∉ sched.pendingm ∧
      i < e.sigs.length →
      EnumeratedNetwork.Envelope.mk e.src e.sigs[i]! ∈ sched'.signed) ∧
    (∀ tx, tx ∈ txs ∧ sched.stable = true →
      ({ created := sched.time, dest := tx.dest, src := src, msg := tx.msg,
          sigs := tx.sigs } :
        EnumeratedNetwork.MessageEvent) ∈ sched'.pendingm) ∧
    (∀ env, env ∈ sched'.signed ∧ env ∉ sched.signed →
      env.src = src ∧ ∃ tx, ∃ i : Nat, tx ∈ txs ∧ i < tx.sigs.length ∧
        env.msg = tx.sigs[i]!) ∧
    (∀ tx (i : Nat), tx ∈ txs ∧ i < tx.sigs.length →
      EnumeratedNetwork.Envelope.mk src tx.sigs[i]! ∈ sched'.signed) ∧
    (∀ e, e ∈ sched'.pendingm ∧ e ∉ sched.pendingm →
      sched.stable = true ∧ ∃ tx, tx ∈ txs ∧
        e = ({ created := sched.time, dest := tx.dest, src :=
                src, msg := tx.msg,
               sigs := tx.sigs } : EnumeratedNetwork.MessageEvent)) := by
  intro sched'
  have hTM := mem_transmitMessages_lift crypto (addr := addr) d txs src sched.time hd hb
  have hSM := mem_sealMessages_lift d txs src hb
  have hsig : ∀ env, env ∈ sched'.signed ∧ env ∉ sched.signed →
      env.src = src ∧ ∃ tx, ∃ i : Nat, tx ∈ txs ∧ i < tx.sigs.length ∧
        env.msg = tx.sigs[i]! := by
    rintro env ⟨h1, h2⟩
    simp only [sched', EnumeratedNetwork.schedTransmit] at h1
    have h1' : env ∈ sched.signed ∪ EnumeratedNetwork.sealMessages (lift d txs) src := by
      split at h1 <;> exact h1
    simp only [Finset.mem_union, h2, false_or, hSM] at h1'
    obtain ⟨tx, htx, i, hi, rfl⟩ := h1'
    exact ⟨rfl, tx, i, htx, hi, rfl⟩
  have hseal : ∀ tx (i : Nat), tx ∈ txs ∧ i < tx.sigs.length →
      EnumeratedNetwork.Envelope.mk src tx.sigs[i]! ∈ sched'.signed := by
    rintro tx i ⟨htx, hi⟩
    have : EnumeratedNetwork.Envelope.mk src tx.sigs[i]! ∈ sched.signed ∪
        EnumeratedNetwork.sealMessages (lift d txs) src := by
      simp only [Finset.mem_union, hSM]
      exact Or.inr ⟨tx, htx, i, hi, rfl⟩
    simp only [sched', EnumeratedNetwork.schedTransmit]
    split <;> exact this
  simp only [sched', EnumeratedNetwork.schedTransmit] at hsig hseal ⊢
  split
  · next hs =>
    simp only [hs, ↓reduceIte] at hsig hseal
    refine ⟨rfl, rfl, rfl, rfl, Finset.subset_union_left,
      Finset.subset_union_left, ?_, ?_, ?_, hsig, hseal, ?_⟩
    · rintro e ⟨h1, h2⟩
      simp only [Finset.mem_union, h2, false_or, hTM] at h1
      obtain ⟨x, _, rfl⟩ := h1
      exact ⟨rfl, rfl⟩
    · rintro e i ⟨h1, h2, h3⟩
      simp only [Finset.mem_union, h2, false_or, hTM] at h1
      obtain ⟨x, hx, rfl⟩ := h1
      simp only [Finset.mem_union, hSM]
      exact Or.inr ⟨x, hx, i, h3, rfl⟩
    · rintro tx ⟨htx, _⟩
      simp only [Finset.mem_union, hTM]
      exact Or.inr ⟨tx, htx, rfl⟩
    · rintro e ⟨h1, h2⟩
      simp only [Finset.mem_union, h2, false_or, hTM] at h1
      obtain ⟨x, hx, rfl⟩ := h1
      exact ⟨hs, x, hx, rfl⟩
  · next hs =>
    simp only [hs, Bool.false_eq_true, ↓reduceIte] at hsig hseal
    refine ⟨rfl, rfl, rfl, rfl, Finset.subset_union_left, subset_refl _, ?_, ?_,
        ?_, hsig, hseal, ?_⟩
    · rintro e ⟨h1, h2⟩; exact absurd h1 h2
    · rintro e i ⟨h1, h2, _⟩; exact absurd h1 h2
    · rintro tx ⟨_, h⟩; exact absurd h hs
    · rintro e ⟨h1, h2⟩; exact absurd h1 h2

theorem schedHandle_facts {Nonce : Type} (sched : EnumeratedNetwork.Schedule)
    (tr : FrontendNetwork.Transition Nonce) :
    let sched' := EnumeratedNetwork.schedHandle sched tr
    sched'.stable = sched.stable ∧
    sched'.time = sched.time ∧
    sched'.delay = sched.delay ∧
    sched'.signed = sched.signed ∧
    sched'.pendingm ⊆ sched.pendingm ∧
    (match tr with
     | .local_ dest _ (.message created src msg presigs) =>
       sched'.pendingm = sched.pendingm \
         {({ created := created, dest := dest, src := src, msg := msg,
             sigs := EnumeratedNetwork.presigsMessages presigs } : EnumeratedNetwork.MessageEvent)}
     | _ => True) ∧
    (match tr with
     | .local_ _ _ (.message ..) => True
     | _ => sched'.pendingm = sched.pendingm) ∧
    (∀ id, id ≠ (match tr with | .local_ dest _ _ => dest | .global _ => 0) ∨
        ¬ (match tr with | .local_ _ _ (.timeout _) => True | _ => False) →
      (id ∈ sched'.donet ↔ id ∈ sched.donet) ∧
      (id ∈ sched.donet → sched'.donet.get! id = sched.donet.get! id)) ∧
    (match tr with
     | .local_ dest _ (.timeout time) =>
       time ≤ sched.time → sched'.donet =
           (if dest ∉ sched.donet ∨ time > sched.donet.get! dest then sched.donet.insert dest time
            else sched.donet)
     | _ => True) ∧
    (match tr with
     | .local_ _ _ (.timeout time) => time > sched.time →
         sched'.donet = sched.donet
     | _ => True) := by
  intro sched'
  rcases tr with g | ⟨dest, ctx, _ | time | ⟨created, src, msg, presigs⟩⟩
  · simp [sched', EnumeratedNetwork.schedHandle]
  · simp [sched', EnumeratedNetwork.schedHandle]
  · simp only [sched', EnumeratedNetwork.schedHandle]
    split_ifs with h1 h2
    · simp only [Finset.Subset.refl, true_and, not_true_eq_false, or_false, h1,
        forall_const]
      refine
          ⟨fun id hid => ⟨?_, fun _ => Dafny.Map.get!_insert_of_ne _ _ _ _ hid⟩,
          fun h => ?_⟩
      · simp [hid]
      · exact absurd h1 (Nat.not_le.mpr h)
    · simp
    · simp only [Finset.Subset.refl, true_and, h1, false_imp_iff]
      simp
    · simp only [Finset.Subset.refl, true_and, h1, false_imp_iff]
      simp
  · simp only [sched', EnumeratedNetwork.schedHandle]
    simp [Finset.sdiff_subset]

theorem step_cases {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (st : FrontendNetwork.State) (tr : FrontendNetwork.Transition Nonce)
    (hD : NodesAtDir crypto addr st) :
    let st' := nextSt crypto addr codec st tr
    (st'.nodes = st.nodes ∧ st'.sched.signed = st.sched.signed) ∨
    (match tr with
     | .local_ dest _ _ =>
       EnumeratedNetwork.TransitionOk st tr ∧
       st'.nodes = st.nodes.set dest (some (stepHandle crypto codec st tr).1) ∧
       st'.sched = EnumeratedNetwork.schedTransmit crypto addr (EnumeratedNetwork.schedHandle st.sched tr)
         (lift st.nodes[dest]!.get!.params.dir (stepHandle crypto codec st tr).2)
           dest
     | .global _ => False) := by
  intro st'
  have hN := nextState_shape crypto (addr := addr) codec st tr hD
  rcases tr with g | ⟨dest, ctx, l⟩
  · left
    dsimp only at hN
    by_cases hok : EnumeratedNetwork.TransitionOk st
        (.global g : FrontendNetwork.Transition Nonce)
    · simp only [hok, ↓reduceIte] at hN
      obtain ⟨a, b⟩ := hN
      refine ⟨a, ?_⟩
      simp only [st', b]
      cases g <;> rfl
    · simp only [hok, ↓reduceIte] at hN
      exact ⟨hN.1, by simp only [st', hN.2]⟩
  · dsimp only at hN
    by_cases hok : EnumeratedNetwork.TransitionOk st
        (.local_ dest ctx l : FrontendNetwork.Transition Nonce)
    · right
      simp only [hok, ↓reduceIte] at hN
      exact ⟨hok, hN⟩
    · left
      simp only [hok, ↓reduceIte] at hN
      refine ⟨hN.1, ?_⟩
      simp only [st', hN.2]
      cases l <;> first
          | rfl | exact (schedHandle_facts (Nonce := Nonce) st.sched _).2.2.2.1

theorem set_get (nodes : List (Option FrontendImplementation.Node))
    (d i : Nat) (x : FrontendImplementation.Node) :
    (nodes.set d (some x))[i]! = if d = i ∧
      i < nodes.length then some x else nodes[i]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set]
  by_cases h : d = i
  · subst h
    by_cases hl : d < nodes.length
    · simp [hl]
    · simp [hl]
  · simp [h]

theorem step_view {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (st : FrontendNetwork.State) (tr : FrontendNetwork.Transition Nonce)
    (hD : NodesAtDir crypto addr st) :
    let st' := nextSt crypto addr codec st tr
    (∀ h, HonestAt st'.nodes h ↔ HonestAt st.nodes h) ∧
    st.sched.signed ⊆ st'.sched.signed ∧
    (∀ h, HonestAt st.nodes h → st'.nodes[h]!.get! = st.nodes[h]!.get! ∨
        (match tr with
         | .local_ dest _ _ => EnumeratedNetwork.TransitionOk st tr ∧ h = dest
         | .global _ => False)) ∧
    (match tr with
     | .local_ dest _ _ => EnumeratedNetwork.TransitionOk st tr →
       st'.nodes[dest]!.get! = (stepHandle crypto codec st tr).1 ∧
       ∀ tx (i : Nat), tx ∈ (stepHandle crypto codec st tr).2 ∧
         i < tx.sigs.length →
         EnumeratedNetwork.Envelope.mk dest tx.sigs[i]! ∈ st'.sched.signed
     | .global _ => True) := by
  intro st'
  have hsame : st'.nodes = st.nodes → st'.sched.signed = st.sched.signed →
      (∀ h, HonestAt st'.nodes h ↔ HonestAt st.nodes h) ∧
      st.sched.signed ⊆ st'.sched.signed ∧
      (∀ h, HonestAt st.nodes h → st'.nodes[h]!.get! = st.nodes[h]!.get! ∨
        (match tr with
         | .local_ dest _ _ => EnumeratedNetwork.TransitionOk st tr ∧ h = dest
         | .global _ => False)) := fun hn hsg =>
    ⟨fun h => by
        simp only [hn], by rw [hsg], fun h _ => Or.inl (by simp only [hn])⟩
  rcases tr with g | ⟨dest, ctx, l⟩
  · rcases step_cases crypto (addr := addr) codec st (.global g) hD with ⟨hn, hsg⟩ | hloc
    · exact ⟨(hsame hn hsg).1, (hsame hn hsg).2.1, (hsame hn hsg).2.2, trivial⟩
    · exact hloc.elim
  by_cases hok : EnumeratedNetwork.TransitionOk st
      (.local_ dest ctx l : FrontendNetwork.Transition Nonce)
  swap
  · have hN := nextState_shape crypto (addr := addr) codec st (.local_ dest ctx l) hD
    dsimp only at hN
    simp only [hok, ↓reduceIte] at hN
    have hsg : st'.sched.signed = st.sched.signed := by
      simp only [st', hN.2]
      cases l <;> first
          | rfl | exact (schedHandle_facts (Nonce := Nonce) st.sched _).2.2.2.1
    obtain ⟨a, b, c⟩ := hsame hN.1 hsg
    exact ⟨a, b, c, fun h => absurd h hok⟩
  · have hN := nextState_shape crypto (addr := addr) codec st (.local_ dest ctx l) hD
    dsimp only at hN
    simp only [hok, ↓reduceIte] at hN
    obtain ⟨hn, hsch⟩ := hN
    have hST := schedTransmit_facts crypto (addr := addr) (EnumeratedNetwork.schedHandle st.sched
      (.local_ dest ctx l : FrontendNetwork.Transition Nonce)) _
      (stepHandle crypto codec st (.local_ dest ctx l)).2 dest
      (nodesAtDir_dir hD hok.1 hok.2.1)
      (stepHandle_below_dir codec hD hok.1 hok.2.1 ctx l)
    have hSHs := (schedHandle_facts st.sched
      (.local_ dest ctx l : FrontendNetwork.Transition Nonce)).2.2.2.1
    have hlen : st'.nodes.length =
        st.nodes.length := by simp only [st', hn, List.length_set]
    have hget : ∀ i, st'.nodes[i]! = if dest = i ∧ i < st.nodes.length
        then some (stepHandle crypto codec st (.local_ dest ctx l)).1 else
              st.nodes[i]! := by
      intro i; simp only [st', hn]; exact set_get _ _ _ _
    refine ⟨fun h => ?_, ?_, fun h hh => ?_, fun _ => ⟨?_, ?_⟩⟩
    · unfold HonestAt
      rw [hlen, hget]
      split
      next hc =>
        obtain ⟨rfl, hl⟩ := hc
        have h2 := hok.2.1
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hl,
          Option.getD_some] at h2
        simp [hl, h2]
      · rfl
    · simp only [st', hsch]
      rw [← hSHs]
      exact hST.2.2.2.2.1
    · rw [hget]
      split
      next hc => exact Or.inr ⟨hok, hc.1.symm⟩
      · exact Or.inl rfl
    · rw [hget]
      simp [hok.1]
    · intro tx i hti
      simp only [st', hsch]
      exact hST.2.2.2.2.2.2.2.2.2.2.1 tx i hti

def removed {Nonce : Type} (tr : FrontendNetwork.Transition Nonce) :
    EnumeratedNetwork.MessageEvent :=
  match tr with
  | .local_ dest _ (.message created src msg presigs) =>
    { created := created, dest := dest, src := src, msg := msg,
      sigs := EnumeratedNetwork.presigsMessages presigs }
  | _ => default

theorem pending_step {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (st : FrontendNetwork.State) (tr : FrontendNetwork.Transition Nonce)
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
        (.local_ dest ctx l : FrontendNetwork.Transition Nonce)
    · rw [ite_eq_left hok] at hs
      have ht := schedTransmit_facts crypto (addr := addr) (EnumeratedNetwork.schedHandle st.sched
        (.local_ dest ctx l : FrontendNetwork.Transition Nonce)) _
        (stepHandle crypto codec st (.local_ dest ctx l)).2 dest
        (nodesAtDir_dir hD hok.1 hok.2.1)
        (stepHandle_below_dir codec hD hok.1 hok.2.1 ctx l)
      simp only at ht
      obtain ⟨ht1, ht2, -, ht4, -, ht6, -, -, ht9, -, -, ht11⟩ := ht
      have hsch : st'.sched = _ := hs.2
      have hsub : ∀ e, e ∈ st.sched.pendingm ∧
          ¬ ((match
            (.local_ dest ctx l : FrontendNetwork.Transition Nonce) with
            | .local_ _ _ (.message ..) => True | _ => False) ∧
            e = removed
              (.local_ dest ctx l : FrontendNetwork.Transition Nonce)) →
          e ∈
            (EnumeratedNetwork.schedHandle st.sched
              (.local_ dest ctx l : FrontendNetwork.Transition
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
              (.local_ dest ctx l : FrontendNetwork.Transition Nonce) ∉
              (EnumeratedNetwork.schedHandle st.sched
              (.local_ dest ctx l : FrontendNetwork.Transition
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

theorem net_step {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (st : FrontendNetwork.State) (tr : FrontendNetwork.Transition Nonce)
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
          (EnumeratedNetwork.Transition.global g : FrontendNetwork.Transition Nonce) =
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
    have htime : ¬ ((.local_ dest ctx l : FrontendNetwork.Transition Nonce) =
        .global .tick ∧ EnumeratedNetwork.TickOk st.sched st.nodes.length) :=
          fun h => by cases h.1
    rw [ite_eq_right htime]
    have hS : st'.sched.stable = st.sched.stable ∧
        st'.sched.time = st.sched.time ∧ st'.sched.donet =
          (EnumeratedNetwork.schedHandle st.sched (EnumeratedNetwork.Transition.local_ dest ctx l :
          FrontendNetwork.Transition Nonce)).donet ∧
        (∀ e, e ∈ st'.sched.pendingm ∧ e ∉ st.sched.pendingm → e.created =
            st.sched.time) := by
      by_cases hok :
          EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.local_ dest ctx l :
          FrontendNetwork.Transition Nonce)
      · rw [ite_eq_left hok] at hs
        have ht := schedTransmit_facts crypto (addr := addr) (EnumeratedNetwork.schedHandle st.sched
          (.local_ dest ctx l : FrontendNetwork.Transition Nonce)) _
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
            FrontendNetwork.Transition Nonce) := by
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

theorem step_frame {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (st : FrontendNetwork.State)
    (tr : FrontendNetwork.Transition Nonce) (id : Nat)
    (hh : HonestAt st.nodes id)
    (hn : ¬ (match tr with
      | .local_ dest _ _ => EnumeratedNetwork.TransitionOk st tr ∧ id = dest
      | .global _ => False))
    (hD : NodesAtDir crypto addr st) :
    let st' := nextSt crypto addr codec st tr
    st'.nodes[id]! = st.nodes[id]! ∧ stepTime st' id = stepTime st id := by
  intro st'
  have hN := net_step crypto (addr := addr) codec st tr hD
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
  · rcases step_cases crypto (addr := addr) codec st tr hD with ⟨hn', -⟩ | hl
    · simp only [st', hn']
    · rcases tr with g | ⟨dest, ctx, l⟩
      · exact hl.elim
      obtain ⟨hok, hn', -⟩ := hl
      simp only [st', hn', set_get]
      rw [ite_eq_right]
      rintro ⟨hdi, -⟩
      exact hn ⟨hok, hdi.symm⟩
  · simp only [stepTime]
    by_cases hm : id ∈ st.sched.donet
    · rw [ite_eq_left hm, ite_eq_left (hd.1.2 hm), hd.2 hm]
    · rw [ite_eq_right hm, ite_eq_right (fun h => hm (hd.1.1 h))]

theorem signed_new {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (st : FrontendNetwork.State)
    (tr : FrontendNetwork.Transition Nonce) (env : EnumeratedNetwork.Envelope)
    (h : env ∈ (nextSt crypto addr codec st tr).sched.signed ∧ env ∉ st.sched.signed)
    (hD : NodesAtDir crypto addr st) :
    match tr with
    | .local_ dest _ _ =>
      EnumeratedNetwork.TransitionOk st tr ∧ env.src = dest ∧
        ∃ tx, ∃ i : Nat, tx ∈ (stepHandle crypto codec st tr).2 ∧
          i < tx.sigs.length ∧ env.msg = tx.sigs[i]!
    | .global _ => False := by
  rcases step_cases crypto (addr := addr) codec st tr hD with ⟨-, hsg⟩ | hl
  · exact absurd (hsg ▸ h.1) h.2
  · rcases tr with g | ⟨dest, ctx, l⟩
    · exact hl.elim
    obtain ⟨hok, -, hsch⟩ := hl
    have ht := schedTransmit_facts crypto (addr := addr) (EnumeratedNetwork.schedHandle st.sched
      (.local_ dest ctx l : FrontendNetwork.Transition Nonce)) _
      (stepHandle crypto codec st (.local_ dest ctx l)).2 dest
      (nodesAtDir_dir hD hok.1 hok.2.1)
      (stepHandle_below_dir codec hD hok.1 hok.2.1 ctx l)
    have hSHs := (schedHandle_facts st.sched
      (.local_ dest ctx l : FrontendNetwork.Transition Nonce)).2.2.2.1
    simp only at ht hSHs
    rw [hsch] at h
    exact ⟨hok, ht.2.2.2.2.2.2.2.2.2.1 env ⟨h.1, by rw [hSHs]; exact h.2⟩⟩

theorem issueStep_cases (node : FrontendImplementation.Node)
    (ctx : FrontendAPI.Context) (evt : Event) :
    FrontendImplementation.issueStep node ctx evt = node ∨
    ∃ pay, FrontendImplementation.issueStep node ctx evt =
      { node with own := node.own.issue node.nextCounter pay,
                  nextCounter := node.nextCounter + 1 } := by
  unfold FrontendImplementation.issueStep
  split
  · split
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl rfl
  · exact Or.inl rfl

theorem issuedAt_insert_ne (m : Dafny.Map FrontendAPI.Counter Runtime.Message)
    (k c : Nat) (v : Runtime.Message) (h : c ≠ k) :
    issuedAt (m.insert k v) c = issuedAt m c := by
  unfold issuedAt Dafny.Map.get!
  simp only [Dafny.Map.mem_insert, h, false_or, Dafny.Map.get?_insert_of_ne _ _ _ _ h]

theorem issueStep_fields (node : FrontendImplementation.Node)
    (ctx : FrontendAPI.Context) (evt : Event) :
    let n1 := issued1 node ctx evt
    n1.params = node.params ∧ n1.time = node.time ∧ n1.sent = node.sent ∧
    n1.submitted = node.submitted ∧ n1.low = node.low ∧
    node.nextCounter ≤ n1.nextCounter ∧
    (∀ c, c < node.nextCounter → issuedAt n1.issued c = issuedAt node.issued c) ∧
    ((∀ c, c ∈ node.issued ↔ c < node.nextCounter) →
      ∀ c, c ∈ n1.issued ↔ c < n1.nextCounter) := by
  dsimp only
  rcases issueStep_cases node ctx evt with h | ⟨pay, h⟩
  · rw [show issued1 node ctx evt = node from h]
    exact ⟨rfl, rfl, rfl, rfl, rfl, le_refl _, fun _ _ => rfl, fun h => h⟩
  · rw [show issued1 node ctx evt = _ from h, FrontendImplementation.issued_issue,
      FrontendImplementation.low_issue]
    refine ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_succ _, fun c hc =>
      issuedAt_insert_ne _ _ _ _ (Nat.ne_of_lt hc), fun hd c => ?_⟩
    rw [Dafny.Map.mem_insert, hd]
    constructor
    · rintro (h | h)
      · exact h ▸ Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt h
    · intro h; exact (Nat.lt_succ_iff_lt_or_eq.1 h).symm

theorem mem_ownTxs_live (codec : Codec.Bytes FrontendAPI.Message)
    (node : FrontendImplementation.Node) (id : NodeID) (size : List NodeID)
    (lo hi : Nat) (tx : Tx) (h : tx ∈ ownTxs codec node.live id size lo hi) :
    ∃ c, lo ≤ c ∧ node.low ≤ c ∧ c < hi ∧ c ∈ node.issued ∧ tx.dest ∈ size ∧
      tx = ownTx codec node.issued id c tx.dest := by
  rw [ownTxs_live] at h
  simp only [ownTxs, Finset.mem_image, Finset.mem_product, Finset.mem_filter,
    Finset.mem_range, List.mem_toFinset, Prod.exists] at h
  obtain ⟨c, d, ⟨⟨hc1, hc2, hc3⟩, hd⟩, rfl⟩ := h
  rw [ite_lt_le_iff] at hc2
  exact ⟨c, hc2.1, hc2.2, hc1, hc3, hd, rfl⟩

theorem mem_ownTxsTo_live (codec : Codec.Bytes FrontendAPI.Message)
    (node : FrontendImplementation.Node) (id : NodeID) (lo hi : Nat) (d : NodeID)
    (tx : Tx) (h : tx ∈ ownTxsTo codec node.live id lo hi d) :
    ∃ c, lo ≤ c ∧ node.low ≤ c ∧ c < hi ∧ c ∈ node.issued ∧ tx.dest = d ∧
      tx = ownTx codec node.issued id c tx.dest := by
  rw [ownTxsTo_live] at h
  simp only [ownTxsTo, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range] at h
  obtain ⟨c, ⟨hc1, hc2, hc3⟩, rfl⟩ := h
  rw [ite_lt_le_iff] at hc2
  exact ⟨c, hc2.1, hc2.2, hc1, hc3, rfl, rfl⟩

theorem submitFinal_ge (n : FrontendImplementation.Node) (e b : Nat) :
    n.submitted ≤ submitFinal n e b := by
  simp only [submitFinal]
  split_ifs <;> fomega

theorem submitFinal_le (n : FrontendImplementation.Node) (e b : Nat)
    (h : n.submitted ≤ n.nextCounter) : submitFinal n e b ≤ n.nextCounter := by
  simp only [submitFinal]
  split_ifs <;> fomega

theorem pruneBound_le_submitted (low sub e : Nat) (h : low ≤ sub) :
    FrontendAPI.pruneBound low sub e ≤ sub := by
  unfold FrontendAPI.pruneBound
  dsimp only
  split_ifs <;> fomega

noncomputable def stepTimeAfter {Nonce : Type} (st : FrontendNetwork.State)
    (dest : Nat) (l : EnumeratedNetwork.LocalTransition Nonce) : Time :=
  match l with
  | .timeout t => if t > stepTime st dest then t else stepTime st dest
  | _ => stepTime st dest

theorem stepNodeOwn {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes FrontendAPI.Message)
    (st : FrontendNetwork.State) (dest : Nat) (ctx : FrontendAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hNI : NodeInvar st st.nodes[dest]!.get! dest) :
    let node := st.nodes[dest]!.get!
    let h := stepOwn crypto codec st (.local_ dest ctx l)
    h.1.params = node.params ∧
    node.nextCounter ≤ h.1.nextCounter ∧
    (∀ c, c < node.nextCounter →
      issuedAt h.1.issued c = issuedAt node.issued c) ∧
    (∀ c, c ∈ h.1.issued ↔ c < h.1.nextCounter) ∧
    h.1.submitted ≤ h.1.nextCounter ∧
    node.submitted ≤ h.1.submitted ∧
    node.low ≤ h.1.low ∧
    h.1.low ≤ h.1.submitted ∧
    h.1.time ≤ stepTimeAfter st dest l ∧
    (h.1.submitted > 0 → h.1.time = stepTimeAfter st dest l) ∧
    (∀ tx ∈ h.2, ∃ c, c ∈ h.1.issued ∧ c < h.1.submitted ∧
      tx.msg = reqMsg codec h.1.issued dest c ∧
      tx.sigs = [reqRaw codec h.1.issued c]) := by
  intro node h
  obtain ⟨-, hid, -, -, hdom, hsubn, hlow, htime, htimeEq, -⟩ := hNI
  have hsys := stepInput_netSys crypto st (.local_ dest ctx l)
  have hT : stepTime st dest ≤ stepTimeAfter st dest l := by
    unfold stepTimeAfter
    split
    · split
      · exact Nat.le_of_lt ‹_›
      · exact le_refl _
    · exact le_refl _
  generalize hE : FrontendImplementation.notifiedOf node
    (stepInput crypto st (.local_ dest ctx l))
    (FrontendImplementation.collectEvt codec node
      (stepInput crypto st (.local_ dest ctx l))) = E
  have hh0 : h = FrontendImplementation.ownStep codec node
      (stepInput crypto st (.local_ dest ctx l)) E := by rw [← hE]; rfl
  clear_value h
  by_cases hlt : ∃ t, l = .timeout t
  · obtain ⟨t, rfl⟩ := hlt
    have hH := handle_timeout codec node (stepInput crypto st (.local_ dest ctx
      (.timeout t))) hsys rfl t rfl E
    have hh := hh0
    rw [hh, hH]
    by_cases hi : FrontendImplementation.idle node = true
    · have h0 : node.submitted = 0 := by
        simpa [FrontendImplementation.idle] using hi
      rw [ite_eq_left_of_eq_true _ _ (eq_true hi)]
      refine ⟨rfl, le_refl _, fun _ _ => rfl, hdom, hsubn, le_refl _,
        le_refl _, hlow, Nat.le_trans htime hT, fun hs => absurd h0 (Nat.pos_iff_ne_zero.1 hs),
        fun tx htx => by simp at htx⟩
    · have hs0 : node.submitted > 0 := by
        simp only [FrontendImplementation.idle, beq_iff_eq] at hi
        exact Nat.pos_of_ne_zero hi
      rw [ite_eq_right_of_eq_false _ _ (eq_false hi)]
      have hTA : stepTimeAfter (Nonce := Nonce) st dest (.timeout t) =
          if t > node.time then t else node.time := by
        have e : node.time = stepTime st dest := htimeEq hs0
        simp only [stepTimeAfter]
        rw [← e]
      refine ⟨rfl, le_refl _, fun _ _ => rfl, hdom, hsubn, le_refl _,
        le_refl _, hlow, le_of_eq hTA.symm, fun _ => hTA.symm, ?_⟩
      intro tx htx
      dsimp only at htx ⊢
      split_ifs at htx
      all_goals first
        | exact absurd htx (Finset.notMem_empty _)
        | obtain ⟨t', ht', -, hm, hsg⟩ := (mem_routed _ _ _).1 htx
          obtain ⟨c, -, -, hc, hci, -, he⟩ :=
            mem_ownTxs_live codec node _ _ _ _ t' ht'
          refine ⟨c, hci, by
            rename_i hb
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
            fomega, ?_, ?_⟩
          · rw [hm, he]; simp only [ownTx]
            rw [show node.params.id = dest from hid]
          · rw [hsg, he]; rfl
  · have hev : ∀ t, (stepInput crypto st (.local_ dest ctx l)).evt ≠
        .timeout t := by
      intro t ht
      apply hlt
      cases l with
      | timeout t' => exact ⟨t', rfl⟩
      | _ => cases ht
    have hH := handle_other codec node (stepInput crypto st (.local_ dest ctx
      l)) hsys rfl hev E
    have hh := hh0
    have hTA : stepTimeAfter st dest l = stepTime st dest := by
      unfold stepTimeAfter
      split
      · exact absurd ⟨_, rfl⟩ hlt
      · rfl
    have hclk : (stepInput crypto st (.local_ dest ctx l)).sys.clock () =
        stepTime st dest := rfl
    have hctx : (stepInput crypto st (.local_ dest ctx l)).ctx = ctx := rfl
    rw [hh, hH, hTA, hclk, hctx]
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := issueStep_fields node ctx
      (stepInput crypto st (.local_ dest ctx l)).evt
    have hdom1 := f8 hdom
    generalize issued1 node ctx
      (stepInput crypto st (.local_ dest ctx l)).evt = n1 at *
    have hsub1 : n1.submitted ≤ n1.nextCounter := by
      rw [f4]; exact Nat.le_trans hsubn f6
    have hge := submitFinal_ge n1 E (budget1 n1)
    have hle := submitFinal_le n1 E (budget1 n1) hsub1
    generalize submitFinal n1 E (budget1 n1) = fin at *
    have hlow1 : n1.low ≤ fin := by rw [f5]; exact Nat.le_trans hlow (f4 ▸ hge)
    have htx : ∀ tx ∈ routed (below st.nodes.length)
        (ownTxsTo codec n1.live n1.params.id n1.submitted fin
          (FrontendImplementation.primary node)),
        ∃ c, c ∈ n1.issued ∧ c < fin ∧ tx.msg = reqMsg codec n1.issued dest c ∧
          tx.sigs = [reqRaw codec n1.issued c] := by
      intro tx htx
      obtain ⟨t', ht', -, hm, hsg⟩ := (mem_routed _ _ _).1 htx
      obtain ⟨c, -, -, hc, hci, -, he⟩ :=
        mem_ownTxsTo_live codec n1 _ _ _ _ t' ht'
      refine ⟨c, hci, hc, ?_, ?_⟩
      · rw [hm, he]; simp only [ownTx, f1]
        rw [show node.params.id = dest from hid]
      · rw [hsg, he]; rfl
    have hpb := pruneBound_le_submitted n1.low fin E hlow1
    have hpl := FrontendImplementation.le_pruneBound n1.low fin E
    by_cases hf : fin > n1.submitted
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hf)]
      have ht0 : n1.time ≤ stepTime st dest := f2 ▸ htime
      refine ⟨f1, f6, f7, hdom1, hle, f4 ▸ hge, ?_, ?_, ?_, ?_, htx⟩
      · show node.low ≤ (FrontendImplementation.prune _ _).low
        rw [FrontendImplementation.prune_low, ← f5]; exact hpl
      · show (FrontendImplementation.prune _ _).low ≤ fin
        rw [FrontendImplementation.prune_low]; exact hpb
      · show (if stepTime st dest > n1.time then stepTime st dest else n1.time)
          ≤ stepTime st dest
        split
        · exact le_refl _
        · exact ht0
      · intro _
        show (if stepTime st dest > n1.time then stepTime st dest else n1.time)
          = stepTime st dest
        split
        · rfl
        · exact Nat.le_antisymm ht0 (Nat.le_of_not_lt ‹_›)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hf)]
      have hfe : fin = n1.submitted := Nat.le_antisymm (Nat.le_of_not_lt hf) hge
      refine ⟨f1, f6, f7, hdom1, hle, f4 ▸ hge, ?_, ?_, ?_, ?_, htx⟩
      · show node.low ≤ (FrontendImplementation.prune _ _).low
        rw [FrontendImplementation.prune_low, ← f5]; exact hpl
      · show (FrontendImplementation.prune _ _).low ≤ fin
        rw [FrontendImplementation.prune_low]; exact hpb
      · show n1.time ≤ stepTime st dest
        rw [f2]; exact htime
      · intro hs
        show n1.time = stepTime st dest
        rw [f2]
        apply htimeEq
        have : fin = node.submitted := hfe.trans f4
        show node.submitted > 0
        rw [← this]; exact hs

theorem verifier_signed {Nonce : Type} (crypto : Cryptosystem Nonce)
    (st : FrontendNetwork.State) (src : NodeID)
    (raw : Runtime.Message) (sig : Runtime.Signature)
    (h1 : src < st.nodes.length ∧ st.nodes[src]!.isSome = true)
    (h2 : verifier crypto (Private.mk st.nodes st.sched.signed) src raw
        sig () = true) : EnumeratedNetwork.Envelope.mk src raw ∈ st.sched.signed := by
  simp only [verifier, EnumeratedNetwork.nodeVerify_eq_true_iff, EnumeratedNetwork.verify,
    decide_eq_true_eq] at h2
  apply h2.2.2
  have hl : src < (EnumeratedNetwork.honestNodes st.nodes).length := by
    simpa [EnumeratedNetwork.honestNodes, Dafny.Seq.length_gen] using h1.1
  refine ⟨hl, ?_⟩
  rw [getElem!_pos _ src hl]
  simp only [EnumeratedNetwork.honestNodes, List.getElem_map]
  have := h1.2
  rw [getElem!_pos st.nodes src h1.1] at this
  simpa using this

theorem submit_keeps {Env L : Type}
    (codec : Codec.Bytes FrontendAPI.Message)
    (node : FrontendImplementation.Node) (sys : NodeRuntime.Procedures Env L)
    (env : Env) (e b : Nat) (p : NodeID) :
    (FrontendImplementation.submit codec node sys env e b p).1.notified =
        node.notified ∧
    (FrontendImplementation.submit codec node sys env e b p).1.replies =
        node.replies ∧
    (FrontendImplementation.submit codec node sys env e b p).1.kept =
        node.kept := by
  induction b generalizing node env with
  | zero => rw [FrontendImplementation.submit]; simp
  | succ b ih =>
    rw [FrontendImplementation.submit]
    split
    · exact ⟨rfl, rfl, rfl⟩
    · exact ih _ _

theorem ownStep_keeps {Env L : Type}
    (codec : Codec.Bytes FrontendAPI.Message)
    (node : FrontendImplementation.Node)
    (rt : NodeRuntime.Input Env FrontendAPI.Context L) (e : Nat) :
    (FrontendImplementation.ownStep codec node rt e).1.notified = node.notified ∧
    (FrontendImplementation.ownStep codec node rt e).1.replies = node.replies ∧
    (FrontendImplementation.ownStep codec node rt e).1.kept = node.kept := by
  have hi : (FrontendImplementation.issueStep node rt.ctx rt.evt).notified =
        node.notified ∧
      (FrontendImplementation.issueStep node rt.ctx rt.evt).replies =
        node.replies ∧
      (FrontendImplementation.issueStep node rt.ctx rt.evt).kept = node.kept := by
    unfold FrontendImplementation.issueStep
    split
    · split <;> exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  unfold FrontendImplementation.ownStep
  split
  · split <;> exact ⟨rfl, rfl, rfl⟩
  · have hk := submit_keeps codec (FrontendImplementation.issueStep node rt.ctx
      rt.evt) rt.sys rt.env e
      (FrontendImplementation.submitBudget
        (FrontendImplementation.issueStep node rt.ctx rt.evt))
      (FrontendImplementation.primary node)
    dsimp only
    rcases hsub : FrontendImplementation.submit codec
      (FrontendImplementation.issueStep node rt.ctx rt.evt) rt.sys rt.env
      e (FrontendImplementation.submitBudget
        (FrontendImplementation.issueStep node rt.ctx rt.evt))
      (FrontendImplementation.primary node) with ⟨n2, e2⟩
    rw [hsub] at hk
    simp only at hk ⊢
    split <;> (refine ⟨?_, ?_, ?_⟩ <;>
      simp only [FrontendImplementation.prune, hk.1, hk.2.1, hk.2.2, hi.1,
        hi.2.1, hi.2.2])

theorem getD_empty_get? {K V : Type} [DecidableEq K]
    (m : Dafny.Map K (Dafny.Map Nat V)) (k : K) (c : Nat) :
    (m.getD k Dafny.Map.empty).get? c =
      match m.get? k with
      | some m' => m'.get? c
      | none => none := by
  unfold Dafny.Map.getD
  cases m.get? k <;> simp [Dafny.Map.empty]

theorem acceptLoop_replies (rl : List NodeID) (b n : Nat)
    (rs : FrontendAPI.Replies) (acc : List (Nat × Runtime.Message))
    (c h : Nat) (r : Runtime.Message)
    (hx : (((FrontendAPI.acceptLoop rl b n rs acc).2.1.getD c
      Dafny.Map.empty).get? h = some r)) :
    (rs.getD c Dafny.Map.empty).get? h = some r := by
  induction b generalizing n rs acc with
  | zero => simpa [FrontendAPI.acceptLoop] using hx
  | succ b ih =>
    simp only [FrontendAPI.acceptLoop] at hx
    split at hx
    · have := ih _ _ _ hx
      rw [getD_empty_get?] at this ⊢
      by_cases hc : c = n
      · subst hc; simp [Dafny.Map.get?_erase] at this
      · rwa [Dafny.Map.get?_erase_of_ne _ _ _ hc] at this
    · exact hx

theorem collect_replies (rl : List NodeID) (self no sub : Nat)
    (reps : FrontendAPI.Replies)
    (rd : Option FrontendAPI.ReplyReading) (c h : Nat)
    (r : Runtime.Message)
    (hx : (((FrontendAPI.collect rl self no sub reps rd).2.1.getD c
      Dafny.Map.empty).get? h = some r)) :
    (reps.getD c Dafny.Map.empty).get? h = some r ∨ rd = some (h, self, c, r) := by
  unfold FrontendAPI.collect at hx
  split at hx
  · next h' i c' r' =>
    dsimp only at hx
    split at hx
    · next hcond =>
      have hx' := acceptLoop_replies _ _ _ _ _ _ _ _ hx
      rw [getD_empty_get?] at hx'
      by_cases hc : c = c'
      · subst hc
        simp only [Dafny.Map.get?_insert, Dafny.Map.get?_insert_eq] at hx'
        split at hx'
        · next hh =>
          subst hh
          cases hx'
          exact Or.inr (by rw [hcond.1])
        · exact Or.inl (by unfold Dafny.Map.getD; exact hx')
      · rw [Dafny.Map.get?_insert_of_ne _ _ _ _ hc] at hx'
        exact Or.inl (by rw [getD_empty_get?]; exact hx')
    · exact Or.inl hx
  · exact Or.inl hx

theorem keepResult_mem (a : Nat) (kept : FrontendAPI.Kept)
    (kr : FrontendAPI.Key × Runtime.Message) (i c : Nat) (r : Runtime.Message)
    (hx : ((FrontendAPI.keepResult a kept kr).getD i
      Dafny.Map.empty).get? c = some r) :
    (kept.getD i Dafny.Map.empty).get? c = some r ∨ kr = ((i, c), r) := by
  unfold FrontendAPI.keepResult at hx
  simp only [NatMap.getD_eq] at hx ⊢
  by_cases hi : i = kr.1.1
  · subst hi
    rw [NatMap.get?_insert] at hx
    simp only [Option.getD_some, Dafny.Map.get?_insert_eq,
      Dafny.Map.get?_filter] at hx
    by_cases hc : c = kr.1.2
    · rw [ite_eq_left hc] at hx
      cases hx
      right
      obtain ⟨⟨a1, a2⟩, b⟩ := kr
      simp only at hc ⊢
      rw [hc]
    · rw [ite_eq_right hc] at hx
      split at hx
      · left; exact hx
      · cases hx
  · rw [NatMap.get?_insert_of_ne _ _ _ _ hi] at hx
    left; exact hx

theorem keepResults_mem (a : Nat) (kept : FrontendAPI.Kept)
    (rs : List (FrontendAPI.Key × Runtime.Message)) (i c : Nat)
    (r : Runtime.Message)
    (hx : ((FrontendAPI.keepResults a kept rs).getD i
      Dafny.Map.empty).get? c = some r) :
    (kept.getD i Dafny.Map.empty).get? c = some r ∨ ((i, c), r) ∈ rs := by
  induction rs generalizing kept with
  | nil => exact Or.inl hx
  | cons kr rs ih =>
    rcases ih _ hx with h | h
    · rcases keepResult_mem a kept kr i c r h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (by rw [h']; exact List.mem_cons_self)
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem readReply_some (codec : Codec.Bytes FrontendAPI.Message)
    (size : Nat) (verify : Verifier) (msg : Runtime.Message)
    (sigs : List Runtime.Signature) (h i c : Nat) (r : Runtime.Message)
    (hx : FrontendImplementation.readReply codec size verify msg sigs =
      some (h, i, c, r)) :
    ∃ raw sig ep, sigs = [sig] ∧ codec.dec msg = some (.reply h raw) ∧
      codec.dec raw = some (.rawReply i c ep r) ∧ h < size ∧
      verify h raw sig () = true := by
  unfold FrontendImplementation.readReply at hx
  split at hx
  · next sig =>
    split at hx
    · next h' raw hm =>
      split at hx
      · next i' c' ep' r' hr =>
        split at hx
        · next hlt =>
          split at hx
          · next hv =>
            cases hx
            exact ⟨raw, sig, ep', rfl, hm, hr, hlt, hv⟩
          · cases hx
        · cases hx
      · cases hx
    · cases hx
  · cases hx

theorem readReply_signed {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes FrontendAPI.Message)
    (st : FrontendNetwork.State) (h1 : Codec.Invertible codec)
    (hSI : SignedInvar codec st) (msg : Runtime.Message)
    (sigs : List Runtime.Signature) (h i c : Nat) (r : Runtime.Message)
    (hx : FrontendImplementation.readReply codec st.nodes.length
      (verifier crypto (Private.mk st.nodes st.sched.signed)) msg sigs =
        some (h, i, c, r))
    (hh : HonestAt st.nodes h) : ∃ ep,
    EnumeratedNetwork.Envelope.mk h (codec.enc (.rawReply i c ep r)) ∈
      st.sched.signed := by
  obtain ⟨raw, sig, ep, -, -, hr, -, hv⟩ := readReply_some _ _ _ _ _ _ _ _ _ hx
  have he := verifier_signed crypto st h raw sig hh hv
  rcases hSI _ ⟨he, hh.1, hh.2⟩ with ⟨c', -, -, hm⟩ | ⟨i', c', ep', r', hm⟩
  · simp only at hm
    rw [hm, reqRaw, reqRawP, decodes codec _ h1] at hr
    cases hr
  · simp only at hm
    subst hm
    rw [decodes codec _ h1] at hr
    cases hr
    exact ⟨_, he⟩

theorem hroute_mem (n : Nat) (S : TxBuf) (t' : Tx) (ht : t' ∈ S)
    (hd : t'.dest < n) : t' ∈ routed (below n) S :=
  (mem_routed _ _ _).2 ⟨t', ht, by simp [below, hd], rfl, rfl⟩

theorem replyBuf_mem (codec : Codec.Bytes FrontendAPI.Message)
    (node0 : FrontendImplementation.Node)
    (rt : NodeRuntime.Input TxBuf FrontendAPI.Context LazySignature)
    (tx : Tx) (h : tx ∈ replyBuf codec node0 rt) :
    FrontendImplementation.skipsReplies node0 rt = false ∧
    ((∃ kr ∈ rt.ctx.results (), tx = replyTx codec node0.params.id
        (rt.ctx.epoch ()) kr) ∨
      ∃ kr, FrontendImplementation.rereply codec node0.params.size
          rt.sys.verify node0.kept rt.evt = some kr ∧
        tx = replyTx codec node0.params.id (rt.ctx.epoch ()) kr) := by
  unfold replyBuf at h
  split at h
  · exact absurd h (Finset.notMem_empty _)
  · next hs =>
    refine ⟨by simpa using hs, ?_⟩
    rcases Finset.mem_union.1 h with h | h
    · exact Or.inl ((mem_replyTxs _ _ _ _ _).1 h)
    · right
      split at h
      · next kr hkr =>
        exact ⟨kr, hkr, Finset.mem_singleton.1 h⟩
      · exact absurd h (Finset.notMem_empty _)

theorem stepNode {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes FrontendAPI.Message)
    (st : FrontendNetwork.State) (dest : Nat) (ctx : FrontendAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hNI : NodeInvar st st.nodes[dest]!.get! dest) :
    let node := st.nodes[dest]!.get!
    let h := stepHandle crypto codec st (.local_ dest ctx l)
    h.1.params = node.params ∧
    node.nextCounter ≤ h.1.nextCounter ∧
    (∀ c, c < node.nextCounter →
      issuedAt h.1.issued c = issuedAt node.issued c) ∧
    (∀ c, c ∈ h.1.issued ↔ c < h.1.nextCounter) ∧
    h.1.submitted ≤ h.1.nextCounter ∧
    node.submitted ≤ h.1.submitted ∧
    node.low ≤ h.1.low ∧
    h.1.low ≤ h.1.submitted ∧
    h.1.time ≤ stepTimeAfter st dest l ∧
    (h.1.submitted > 0 → h.1.time = stepTimeAfter st dest l) ∧
    (∀ tx ∈ h.2, (∃ c, c ∈ h.1.issued ∧ c < h.1.submitted ∧
      tx.msg = reqMsg codec h.1.issued dest c ∧
      tx.sigs = [reqRaw codec h.1.issued c]) ∨
      tx.dest < st.nodes.length ∧ ∃ ep kr, tx = replyTx codec dest ep kr) := by
  intro node h
  have hO := stepNodeOwn crypto codec st dest ctx l hNI
  have hid : node.params.id = dest := hNI.2.1
  simp only at hO
  have hE := stepHandle_eq crypto codec st dest ctx l
  simp only [h, hE, replyNode_params, replyNode_nextCounter, replyNode_issued,
    replyNode_submitted, replyNode_low, replyNode_time]
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11⟩ := hO
  refine ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, fun tx htx => ?_⟩
  rcases Finset.mem_union.1 htx with htx | htx
  · exact Or.inl (o11 tx htx)
  · right
    obtain ⟨t', ht', hr, hm, hsg⟩ := (mem_routed _ _ _).1 htx
    have hd : t'.dest = tx.dest ∧ t'.dest < st.nodes.length := by
      unfold below at hr; split at hr
      · next hlt => exact ⟨Option.some.inj hr, hlt⟩
      · cases hr
    obtain ⟨-, hk⟩ := replyBuf_mem codec _ _ t' ht'
    refine ⟨hd.1 ▸ hd.2, ?_⟩
    have hk' : ∃ ep kr, t' = replyTx codec dest ep kr := by
      rcases hk with ⟨kr, -, e⟩ | ⟨kr, -, e⟩ <;> exact ⟨_, kr, hid ▸ e⟩
    obtain ⟨ep, kr, e⟩ := hk'
    refine ⟨ep, kr, ?_⟩
    obtain ⟨d, m, sg⟩ := tx
    simp only at hm hsg hd
    rw [hm, hsg, ← hd.1, e]

theorem stepTime_next_local {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (st : FrontendNetwork.State) (dest : Nat) (ctx : FrontendAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (hok : EnumeratedNetwork.TransitionOk st
        (.local_ dest ctx l : FrontendNetwork.Transition Nonce))
    (hD : NodesAtDir crypto addr st) :
    stepTime (nextSt crypto addr codec st (.local_ dest ctx l)) dest =
      stepTimeAfter st dest l := by
  have hN := net_step crypto (addr := addr) codec st (.local_ dest ctx l) hD
  simp only at hN
  obtain ⟨-, -, -, hD1, hD2⟩ := hN
  cases l with
  | timeout t =>
    have ht : t ≤ st.sched.time := hok.2.2
    simp only [stepTimeAfter]
    generalize hS : stepTime st dest = S
    have hSdef : S = if dest ∈ st.sched.donet then st.sched.donet.get! dest
        else 0 := hS.symm
    unfold stepTime
    rw [hD2 ht]
    by_cases hc2 : dest ∉ st.sched.donet ∨ t > st.sched.donet.get! dest
    · rw [ite_eq_left hc2]
      have hm : dest ∈ st.sched.donet.insert dest t := by simp
      rw [ite_eq_left hm]
      have hg : (st.sched.donet.insert dest t).get! dest = t := by
        simp [Dafny.Map.get!]
      rw [hg]
      by_cases hm' : dest ∈ st.sched.donet
      · rw [ite_eq_left hm'] at hSdef
        have hlt : t > S := by
          rw [hSdef]
          rcases hc2 with h | h
          · exact absurd hm' h
          · exact h
        rw [ite_eq_left hlt]
      · rw [ite_eq_right hm'] at hSdef
        subst hSdef
        by_cases h0 : t > 0
        · rw [ite_eq_left h0]
        · rw [ite_eq_right h0]; exact Nat.eq_zero_of_not_pos h0
    · rw [ite_eq_right hc2]
      have hm : dest ∈ st.sched.donet := by
        by_contra hn; exact hc2 (Or.inl hn)
      have hle : ¬ t > st.sched.donet.get! dest := fun h => hc2 (Or.inr h)
      rw [ite_eq_left hm] at hSdef ⊢
      rw [← hSdef] at hle ⊢
      rw [ite_eq_right hle]
  | _ =>
    all_goals
    simp only [stepTimeAfter]
    unfold stepTime
    have hd := hD1 dest (fun h => h)
    by_cases hm : dest ∈ st.sched.donet
    · rw [ite_eq_left (hd.1.2 hm), ite_eq_left hm, hd.2 hm]
    · rw [ite_eq_right (fun h => hm (hd.1.1 h)), ite_eq_right hm]

def PrivLe (priv : Private) (priv' : Private) : Prop :=
  priv'.nodes.length = priv.nodes.length ∧
  EnumeratedNetwork.honestNodes priv'.nodes =
    EnumeratedNetwork.honestNodes priv.nodes ∧
  priv.signed ⊆ priv'.signed

theorem step_nodes {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (st : FrontendNetwork.State) (tr : FrontendNetwork.Transition Nonce)
    (hNI : NodesInvar st) (hD : NodesAtDir crypto addr st) :
    let st' := nextSt crypto addr codec st tr
    st'.nodes.length = st.nodes.length ∧
    (∀ i : Nat, i < st.nodes.length → st'.nodes[i]!.isSome =
        st.nodes[i]!.isSome) ∧
    (∀ i : Nat, i < st.nodes.length ∧ st.nodes[i]!.isSome = true →
      st'.nodes[i]!.get!.params = st.nodes[i]!.get!.params) := by
  intro st'
  rcases step_cases crypto (addr := addr) codec st tr hD with ⟨hn, -⟩ | hl
  · exact ⟨by simp only [st', hn], fun _ _ => by simp only [st', hn],
      fun _ _ => by simp only [st', hn]⟩
  · rcases tr with g | ⟨dest, ctx, l⟩
    · exact hl.elim
    obtain ⟨hok, hn, -⟩ := hl
    have hpar := (stepNode crypto codec st dest ctx l
      (hNI dest ⟨hok.1, hok.2.1⟩)).1
    refine
        ⟨by simp only [st', hn, List.length_set], fun i _ => ?_, fun i _ => ?_⟩
    · simp only [st', hn, set_get]
      split
      next hc =>
        obtain ⟨hdi, -⟩ := hc
        subst hdi
        rw [hok.2.1]
        rfl
      · rfl
    · simp only [st', hn, set_get]
      split
      next hc =>
        obtain ⟨hdi, -⟩ := hc
        subst hdi
        simp only [Option.get!_some]
        exact hpar
      · rfl

theorem reqMsg_dec (codec : Codec.Bytes FrontendAPI.Message)
    (h : Codec.Invertible codec)
    (issued : Dafny.Map FrontendAPI.Counter Runtime.Message) (src : NodeID)
    (c : Nat) :
    codec.dec (reqMsg codec issued src c) =
      some (.request src (reqRaw codec issued c)) ∧
    reqKeyOf codec (reqMsg codec issued src c) = some (src, c) := by
  have h1 : codec.dec (reqMsg codec issued src c) =
      some (.request src (reqRaw codec issued c)) := decodes codec _ h
  refine ⟨h1, ?_⟩
  simp only [reqKeyOf, h1]
  have h2 : codec.dec (reqRaw codec issued c) =
      some (.rawRequest c (issuedAt issued c)) := decodes codec _ h
  simp only [h2]

theorem pendInvar_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (st : FrontendNetwork.State)
    (tr : FrontendNetwork.Transition Nonce) (h1 : Codec.Invertible codec)
    (hNI : NodesInvar st) (hD : NodesAtDir crypto addr st)
    (h3 : PendInvar codec st) :
    PendInvar codec (nextSt crypto addr codec st tr) := by
  have hN := net_step crypto (addr := addr) codec st tr hD
  have hP := pending_step crypto (addr := addr) codec st tr hD
  have hV := step_view crypto (addr := addr) codec st tr hD
  have hSN := step_nodes crypto (addr := addr) codec st tr hNI hD
  simp only at hN hP hV hSN
  obtain ⟨-, hT, hC, -, -⟩ := hN
  obtain ⟨hdel, -, -, hP4, hP5, -, -⟩ := hP
  obtain ⟨hlen, -, -⟩ := hSN
  obtain ⟨q1, q2, q3⟩ := h3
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
          (.local_ dest ctx l : FrontendNetwork.Transition Nonce)
      · obtain ⟨-, tx, htx, rfl⟩ := hP5 hok e ⟨he, hold⟩
        exact ⟨hok.1, hok.2.1⟩
      · exact absurd (hP4 (fun h => hok h.2) he) hold
  · rintro e ⟨he, hk⟩
    by_cases hold : e ∈ st.sched.pendingm
    · exact q3 e ⟨hold, hk⟩
    · rcases tr with g | ⟨dest, ctx, l⟩
      · exact absurd (hP4 (fun h => h.1.elim) he) hold
      by_cases hok : EnumeratedNetwork.TransitionOk st
          (.local_ dest ctx l : FrontendNetwork.Transition Nonce)
      · obtain ⟨-, tx, htx, rfl⟩ := hP5 hok e ⟨he, hold⟩
        rcases (stepNode crypto codec st dest ctx l
          (hNI dest ⟨hok.1, hok.2.1⟩)).2.2.2.2.2.2.2.2.2.2 tx htx with
          ⟨c, -, -, hm, hsg⟩ | ⟨-, ep, kr, rfl⟩
        · have hR := reqMsg_dec codec h1
            (stepHandle crypto codec st (.local_ dest ctx l)).1.issued dest c
          simp only [hm, hR.2, Option.get!_some, hR.1, hsg]
          exact ⟨trivial, trivial⟩
        · exfalso
          simp [replyTx, reqKeyOf, decodes codec _ h1] at hk
      · exact absurd (hP4 (fun h => hok h.2) he) hold

theorem replyInvar_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (st : FrontendNetwork.State)
    (tr : FrontendNetwork.Transition Nonce) (h1 : Codec.Invertible codec)
    (hNI : NodesInvar st) (hD : NodesAtDir crypto addr st)
    (hSI : SignedInvar codec st) (h3 : ReplyInvar codec st) :
    ReplyInvar codec (nextSt crypto addr codec st tr) := by
  have hV := step_view crypto (addr := addr) codec st tr hD
  have hP := pending_step crypto (addr := addr) codec st tr hD
  have hSN := step_nodes crypto (addr := addr) codec st tr hNI hD
  simp only at hV hP hSN
  obtain ⟨-, -, -, hP4, hP5, -, -⟩ := hP
  obtain ⟨r1, r2, r3⟩ := h3
  refine ⟨?_, ?_, ?_⟩
  · intro id hid c h r hx hh
    have hid0 := (hV.1 id).1 hid
    have hh0 := (hV.1 h).1 hh
    rcases hV.2.2.1 id hid0 with hsame | hstep
    · rw [hsame] at hx; exact Exists.imp (fun _ h => hV.2.1 h) (r1 id hid0 c h r hx hh0)
    · rcases tr with g | ⟨dest, ctx, l⟩
      · exact hstep.elim
      obtain ⟨hok, rfl⟩ := hstep
      have hNI0 := hNI id hid0
      have hk := ownStep_keeps codec st.nodes[id]!.get!
        (stepInput crypto st (.local_ id ctx l))
        (FrontendImplementation.notifiedOf st.nodes[id]!.get!
          (stepInput crypto st (.local_ id ctx l))
          (FrontendImplementation.collectEvt codec st.nodes[id]!.get!
            (stepInput crypto st (.local_ id ctx l))))
      rw [(hV.2.2.2 hok).1, stepHandle_eq] at hx
      simp only at hx
      unfold FrontendImplementation.replyNode FrontendImplementation.replyNodeCol
        FrontendImplementation.collectEvt at hx
      split at hx
      · have e : (stepOwn crypto codec st (.local_ id ctx l)).1.replies =
            st.nodes[id]!.get!.replies := hk.2.1
        rw [e] at hx
        exact Exists.imp (fun _ h => hV.2.1 h) (r1 id hid0 c h r hx hh0)
      · simp only at hx
        rcases collect_replies _ _ _ _ _ _ _ _ _ hx with hold | hrd
        · exact Exists.imp (fun _ h => hV.2.1 h) (r1 id hid0 c h r hold hh0)
        · rw [hNI0.2.1, hNI0.1] at hrd
          unfold FrontendImplementation.readReplyEvt at hrd
          split at hrd
          · next msg sigs _ =>
            exact Exists.imp (fun _ h => hV.2.1 h)
              (readReply_signed crypto codec st h1 hSI msg sigs h id c r hrd hh0)
          · cases hrd
  · intro id hid i c r hx hi
    have hid0 := (hV.1 id).1 hid
    have hi0 : i < st.nodes.length := hSN.1 ▸ hi
    rcases hV.2.2.1 id hid0 with hsame | hstep
    · rw [hsame] at hx; exact Exists.imp (fun _ h => hV.2.1 h) (r2 id hid0 i c r hx hi0)
    · rcases tr with g | ⟨dest, ctx, l⟩
      · exact hstep.elim
      obtain ⟨hok, rfl⟩ := hstep
      have hNI0 := hNI id hid0
      have hk := ownStep_keeps codec st.nodes[id]!.get!
        (stepInput crypto st (.local_ id ctx l))
        (FrontendImplementation.notifiedOf st.nodes[id]!.get!
          (stepInput crypto st (.local_ id ctx l))
          (FrontendImplementation.collectEvt codec st.nodes[id]!.get!
            (stepInput crypto st (.local_ id ctx l))))
      have hsig := (hV.2.2.2 hok).2
      rw [(hV.2.2.2 hok).1, stepHandle_eq] at hx
      simp only at hx
      unfold FrontendImplementation.replyNode FrontendImplementation.replyNodeCol
        FrontendImplementation.collectEvt at hx
      split at hx
      · have e : (stepOwn crypto codec st (.local_ id ctx l)).1.kept =
            st.nodes[id]!.get!.kept := hk.2.2
        rw [e] at hx
        exact Exists.imp (fun _ h => hV.2.1 h) (r2 id hid0 i c r hx hi0)
      · next hskip =>
        simp only at hx
        rcases keepResults_mem _ _ _ _ _ _ hx with hold | hnew
        · exact Exists.imp (fun _ h => hV.2.1 h) (r2 id hid0 i c r hold hi0)
        · have htx : replyTx codec id (ctx.epoch ()) ((i, c), r) ∈
              (stepHandle crypto codec st (.local_ id ctx l)).2 := by
            rw [stepHandle_eq]
            apply Finset.mem_union_right
            apply hroute_mem _ _ _ _ hi0
            unfold replyBuf
            rw [ite_eq_right hskip]
            apply Finset.mem_union_left
            rw [mem_replyTxs, hNI0.2.1]
            exact ⟨_, hnew, rfl⟩
          have := hsig _ 0 ⟨htx, by simp [replyTx]⟩
          exact ⟨_, by simpa [replyTx, repRaw] using this⟩
  · intro e he k hk
    by_cases hold : e ∈ st.sched.pendingm
    · exact r3 e hold k hk
    · rcases tr with g | ⟨dest, ctx, l⟩
      · exact absurd (hP4 (fun h => h.1.elim) he) hold
      by_cases hok : EnumeratedNetwork.TransitionOk st
          (.local_ dest ctx l : FrontendNetwork.Transition Nonce)
      · obtain ⟨-, tx, htx, rfl⟩ := hP5 hok e ⟨he, hold⟩
        rcases (stepNode crypto codec st dest ctx l
          (hNI dest ⟨hok.1, hok.2.1⟩)).2.2.2.2.2.2.2.2.2.2 tx htx with
          ⟨c, -, -, hm, hsg⟩ | ⟨-, ep, kr, rfl⟩
        · exfalso
          simp only at hk
          rw [hm] at hk
          simp [repKeyOf, (reqMsg_dec codec h1 _ dest c).1] at hk
        · simp only [replyTx, repKeyOf, repRaw, decodes codec _ h1] at hk ⊢
          cases hk
          exact ⟨rfl, ep, kr.2, rfl, rfl⟩
      · exact absurd (hP4 (fun h => hok h.2) he) hold

theorem invar_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (tr : FrontendNetwork.Transition Nonce)
    (h : Invar crypto addr codec cparams st) :
    let st' := nextSt crypto addr codec st tr
    Invar crypto addr codec cparams st' ∧
    st'.nodes.length = st.nodes.length ∧
    (∀ i : Nat, i < st.nodes.length → st'.nodes[i]!.isSome =
        st.nodes[i]!.isSome) ∧
    (∀ i : Nat, i < st.nodes.length ∧ st.nodes[i]!.isSome = true →
      st'.nodes[i]!.get!.params = st.nodes[i]!.get!.params) ∧
    EnumeratedNetwork.honestNodes st'.nodes =
      EnumeratedNetwork.honestNodes st.nodes ∧
    interpretParams st'.nodes = interpretParams st.nodes ∧
    PrivLe (Private.mk st.nodes st.sched.signed)
      (Private.mk st'.nodes st'.sched.signed) := by
  dsimp only
  obtain ⟨hNI, hNet, hSI, hDir, hPI, hRI⟩ := h
  have hSN := step_nodes crypto (addr := addr) codec st tr hNI hDir
  have hV := step_view crypto (addr := addr) codec st tr hDir
  have hN := net_step crypto (addr := addr) codec st tr hDir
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
  refine ⟨?_, ?_, ?_, nodesAtDir_of_params hDir hlen hsome hpar,
    fun hinv => pendInvar_next crypto (addr := addr) codec st tr hinv hNI hDir (hPI hinv),
    fun hinv => replyInvar_next crypto (addr := addr) codec st tr hinv hNI hDir hSI
      (hRI hinv)⟩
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
      have hSN := stepNode crypto codec st id ctx l hNI0
      simp only at hSN
      obtain ⟨s1, -, -, s4, s5, -, -, s8, s9, s10, -⟩ := hSN
      have hST := stepTime_next_local crypto (addr := addr) codec st id ctx l hok hDir
      rw [(hV.2.2.2 hok).1]
      obtain ⟨a1, a2, a3, a4, -, -, -, -, -, a10⟩ := hNI0
      simp only [NodeInvar, hIP.2, hlen, hST, s1]
      exact ⟨a1, a2, a3, a4, s4, s5, s8, s9, s10, a10⟩
    · obtain ⟨hnode, hST⟩ := step_frame crypto (addr := addr) codec st tr id hh hloc hDir
      rw [hnode]
      simp only [NodeInvar, hIP.2, hlen, hST]
      exact hNI0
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
            (.local_ dest ctx l : FrontendNetwork.Transition Nonce)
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
      have hNI0 := hNI dest (hdi ▸ hh)
      have hSN := stepNode crypto codec st dest ctx l hNI0
      simp only at hSN
      obtain ⟨-, s2, s3, s4, -, s6, -, -, -, -, s11⟩ := hSN
      rw [hdi, (hV.2.2.2 hok).1]
      by_cases hold : env ∈ st.sched.signed
      · have hS := hSI env ⟨hold, hh.1, hh.2⟩
        rw [hdi] at hS
        rcases hS with ⟨c, hc, hcs, hm⟩ | hS
        swap
        · exact Or.inr hS
        have hcn : c < st.nodes[dest]!.get!.nextCounter := (hNI0.2.2.2.2.1 c).1 hc
        refine Or.inl ⟨c, (s4 c).2 (Nat.lt_of_lt_of_le hcn s2),
          Nat.lt_of_lt_of_le hcs s6, ?_⟩
        rw [hm]
        simp only [reqRaw, s3 c hcn]
      · have hW :=
            signed_new crypto (addr := addr) codec st (.local_ dest ctx l) env ⟨hin, hold⟩
              hDir
        simp only at hW
        obtain ⟨-, -, tx, i, htx, hi, hm⟩ := hW
        rcases s11 tx htx with ⟨c, hc, hcs, -, hsg⟩ | ⟨-, ep, kr, rfl⟩
        · rw [hsg] at hi hm
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          simp only [List.getElem!_cons_zero] at hm
          exact Or.inl ⟨c, hc, hcs, hm⟩
        · have hi0 : i = 0 := by simp [replyTx] at hi; omega
          subst hi0
          simp only [replyTx, repRaw, List.getElem!_cons_zero] at hm
          exact Or.inr ⟨_, _, _, _, hm⟩
    · rw [(step_frame crypto (addr := addr) codec st tr env.src hh hloc hDir).1]
      by_cases hold : env ∈ st.sched.signed
      · exact hSI env ⟨hold, hh.1, hh.2⟩
      · have hW := signed_new crypto (addr := addr) codec st tr env ⟨hin, hold⟩ hDir
        rcases tr with g | ⟨dest, ctx, l⟩
        · exact hW.elim
        · exact absurd ⟨hW.1, hW.2.1⟩ hloc

end FrontendRemoveNetwork
