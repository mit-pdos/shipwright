import Lib4.CoreReq.Transition

open Runtime (NodeID Time Event)
open ProtocolDefinitions (ViewProof)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace CoreReqRemoveNetwork

def stepRemoved {Nonce : Type} (tr : Transition Nonce) :
    EnumeratedNetwork.MessageEvent :=
  match tr with
  | .local_ dest _ (.message created src msg presigs) =>
    { created := created, dest := dest, src := src, msg := msg,
      sigs := EnumeratedNetwork.presigsMessages presigs }
  | _ => default

theorem pending_keep {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    (st : State) (tr : Transition Nonce)
    (hD : NodesAtDir crypto addr st) :
    let st' := nextSt crypto addr codec st tr
    ∀ e, e ∈ st.sched.pendingm ∧
        ¬ ((match tr with | .local_ _ _ (.message ..) => True | _ => False) ∧
            e = stepRemoved tr) →
      e ∈ st'.sched.pendingm := by
  intro st'
  have hs := nextState_shape crypto (addr := addr) codec st tr hD
  have hh := schedHandle_facts st.sched tr
  simp only at hs hh
  rcases tr with g | ⟨dest, ctx, l⟩
  · simp only at hs
    have hp : st'.sched.pendingm = st.sched.pendingm := by
      split at hs <;> (rw [hs.2]; try (cases g <;> simp))
    exact fun e he => hp ▸ he.1
  · simp only at hs hh
    obtain ⟨hh1, hh2, hh3, hh4, hh5, hh6, hh7, -⟩ := hh
    have hsub : ∀ e, e ∈ st.sched.pendingm ∧
        ¬ ((match
          (.local_ dest ctx l : Transition Nonce) with
          | .local_ _ _ (.message ..) => True | _ => False) ∧
          e = stepRemoved (.local_ dest ctx l : Transition Nonce)) →
        e ∈ (EnumeratedNetwork.schedHandle st.sched
            (.local_ dest ctx l : Transition Nonce)).pendingm := by
      intro e ⟨he1, he2⟩
      cases l with
      | message c s m p =>
        rw [hh6]; simp only [Finset.mem_sdiff, Finset.mem_singleton]
        exact ⟨he1, fun h => he2 ⟨trivial, h⟩⟩
      | _ => rw [hh7]; exact he1
    by_cases hok : EnumeratedNetwork.TransitionOk st
        (.local_ dest ctx l : Transition Nonce)
    · rw [ite_eq_left hok] at hs
      have ht := schedTransmit_facts crypto (addr := addr) (EnumeratedNetwork.schedHandle st.sched
        (.local_ dest ctx l : Transition Nonce)) _
        (stepHandle crypto codec st (.local_ dest ctx l)).2 dest
        (nodesAtDir_dir hD hok.1 hok.2.1)
        (stepHandle_below_dir codec hD hok.1 hok.2.1 ctx l)
      simp only at ht
      have hsch : st'.sched = _ := hs.2
      exact fun e he => hsch ▸ ht.2.2.2.2.2.1 (hsub e he)
    · rw [ite_eq_right hok] at hs
      intro e he
      rw [hs.2]
      cases l with
      | interrupt => exact he.1
      | _ => exact hsub e he

theorem mc_net_step {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    (st : State) (tr : Transition Nonce)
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
          (EnumeratedNetwork.Transition.global g : Transition Nonce) =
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
    have htime : ¬ ((EnumeratedNetwork.Transition.local_ dest ctx l :
        Transition Nonce) =
        .global .tick ∧ EnumeratedNetwork.TickOk st.sched st.nodes.length) :=
          fun h => by cases h.1
    rw [ite_eq_right htime]
    have hS : st'.sched.stable = st.sched.stable ∧
        st'.sched.time = st.sched.time ∧ st'.sched.donet =
          (EnumeratedNetwork.schedHandle st.sched (EnumeratedNetwork.Transition.local_ dest ctx l :
          Transition Nonce)).donet ∧
        (∀ e, e ∈ st'.sched.pendingm ∧ e ∉ st.sched.pendingm → e.created =
            st.sched.time) := by
      by_cases hok :
          EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.local_ dest ctx l :
          Transition Nonce)
      · rw [ite_eq_left hok] at hs
        have ht := schedTransmit_facts crypto (addr := addr) (EnumeratedNetwork.schedHandle st.sched
          (EnumeratedNetwork.Transition.local_ dest ctx l :
              Transition Nonce)) _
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
            Transition Nonce) := by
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

theorem net_step {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    (st : State) (tr : Transition Nonce)
    (hD : NodesAtDir crypto addr st) :
    let st' := nextSt crypto addr codec st tr
    (st.sched.stable = true → st'.sched.stable = true) ∧
    st'.sched.time =
      (if tr = .global .tick ∧ EnumeratedNetwork.TickOk st.sched st.nodes.length then st.sched.time + 1
       else st.sched.time) ∧
    (∀ e, e ∈ st.sched.pendingm ∧
        ¬ ((match tr with | .local_ _ _ (.message ..) => True | _ => False) ∧
            e = stepRemoved tr) →
      e ∈ st'.sched.pendingm) ∧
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
  have hN := mc_net_step crypto (addr := addr) codec st tr hD
  have hP := pending_keep crypto (addr := addr) codec st tr hD
  exact ⟨hN.1, hN.2.1, hP, hN.2.2.1, hN.2.2.2.1, hN.2.2.2.2⟩

theorem mc_set_get_ne {α : Type} (l : List (Option α)) (i j : Nat)
    (a : Option α) (h : j ≠ i) : (l.set i a)[j]! = l[j]! := by
  by_cases hj : j < l.length
  · rw [getElem!_pos _ j (by simpa using hj), getElem!_pos _ j hj,
        List.getElem_set_ne (Ne.symm h)]
  · rw [getElem!_neg _ j (by simpa using hj), getElem!_neg _ j hj]

theorem mc_set_get_eq {α : Type} (l : List (Option α)) (i : Nat) (a : Option α)
    (h : i < l.length) : (l.set i a)[i]! = a := by
  rw [getElem!_pos _ i (by simpa using h)]
  simp

theorem mc_stepNode_eq {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    (st : State)
    (tr : Transition Nonce) (id : Nat)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (hD : NodesAtDir crypto addr st) :
    let st' := nextSt crypto addr codec st tr
    st'.nodes.length = st.nodes.length ∧
    (¬ ((match tr with | .local_ dest _ _ => dest = id | .global _ => False) ∧
        EnumeratedNetwork.TransitionOk st tr) → st'.nodes[id]! = st.nodes[id]!) ∧
    (match tr with
     | .local_ dest _ _ => dest = id ∧ EnumeratedNetwork.TransitionOk st tr →
       st'.nodes[id]! = some (stepHandle crypto codec st tr).1 ∧
       st'.sched = EnumeratedNetwork.schedTransmit crypto addr (EnumeratedNetwork.schedHandle st.sched tr)
         (lift st.nodes[dest]!.get!.params.dir (stepHandle crypto codec st tr).2)
           dest
     | .global _ => True) := by
  intro st'
  have hsh := nextState_shape crypto (addr := addr) codec st tr hD
  dsimp only at hsh
  rcases tr with g | ⟨dest, ctx, l⟩
  · have hn : st'.nodes = st.nodes := by
      dsimp only at hsh
      split at hsh
      · exact hsh.1
      · exact hsh.1
    exact ⟨by rw [hn], fun _ => by rw [hn], trivial⟩
  · dsimp only at hsh ⊢
    by_cases hok :
        EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.local_ dest ctx l :
        Transition Nonce)
    · rw [ite_eq_left hok] at hsh
      refine ⟨by rw [hsh.1]; simp, fun hn => ?_, fun ⟨hdi, _⟩ => ?_⟩
      · have hdi : dest ≠ id := fun h => hn ⟨h, hok⟩
        rw [hsh.1]; exact mc_set_get_ne _ _ _ _ (Ne.symm hdi)
      · subst hdi
        exact ⟨by rw [hsh.1]; exact mc_set_get_eq _ _ _ h2.1, hsh.2⟩
    · rw [ite_eq_right hok] at hsh
      exact ⟨by rw [hsh.1], fun _ => by rw [hsh.1], fun ⟨_, h⟩ => absurd h hok⟩

theorem release_fields (node : CoreReqImplementation.Node)
    (keys : List Key) :
    let n := CoreReqImplementation.release node keys
    n.params = node.params ∧ n.epoch = node.epoch ∧ n.ecert = node.ecert ∧
    n.suspected = node.suspected ∧
    (∀ k, k ∈ n.held → k ∈ node.held ∧ n.held.get! k = node.held.get! k ∧
      (k ∈ node.since → k ∈ n.since ∧ n.since.get! k = node.since.get! k)) ∧
    (∀ k, k ∈ node.held ∧ k ∉ keys →
      k ∈ n.held ∧ (k ∈ node.since → k ∈ n.since ∧ n.since.get! k =
          node.since.get! k)) := by
  induction hn :
      keys.length using Nat.strong_induction_on generalizing keys node with
  | _ n ih =>
    rw [CoreReqImplementation.release]
    by_cases h : keys.length = 0
    · rw [dite_eq_left_of_eq_true (eq_true h)]
      have : keys = [] := List.eq_nil_of_length_eq_zero h
      subst this
      exact
        ⟨rfl, rfl, rfl, rfl, fun k hk => ⟨hk, rfl, fun hs => ⟨hs, rfl⟩⟩,
        fun k hk => ⟨hk.1, fun hs => ⟨hs, rfl⟩⟩⟩
    · simp only [h, ↓reduceDIte]
      obtain ⟨a1, a2, a3, a4, a6, a7⟩ := ih _ (by simp; omega)
        (CoreReqImplementation.releaseKey node (keys[0]'(by omega)))
          (keys.drop 1) rfl
      have hRK : (CoreReqImplementation.releaseKey node
            (keys[0]'(by omega))).params = node.params ∧
          (CoreReqImplementation.releaseKey node
              (keys[0]'(by omega))).epoch = node.epoch ∧
          (CoreReqImplementation.releaseKey node
              (keys[0]'(by omega))).ecert = node.ecert ∧
          (CoreReqImplementation.releaseKey node
            (keys[0]'(by omega))).suspected = node.suspected ∧
          (∀ k, k ∈ (CoreReqImplementation.releaseKey node
            (keys[0]'(by omega))).held → k ∈ node.held ∧
            (CoreReqImplementation.releaseKey node
              (keys[0]'(by omega))).held.get! k = node.held.get! k ∧
            (k ∈ node.since →
              k ∈
                (CoreReqImplementation.releaseKey node
                  (keys[0]'(by omega))).since ∧
              (CoreReqImplementation.releaseKey node
                (keys[0]'(by omega))).since.get! k = node.since.get! k)) ∧
          (∀ k, k ∈ node.held ∧ k ≠ keys[0]'(by omega) →
            k ∈
              (CoreReqImplementation.releaseKey node
                (keys[0]'(by omega))).held) := by
        unfold CoreReqImplementation.releaseKey
        split
        · refine ⟨rfl, rfl, rfl, rfl, fun k hk => ?_, fun k hk => ?_⟩
          · simp only [KeyMap.mem_erase] at hk
            refine ⟨hk.2, ?_, fun hs => ⟨by simp [hk.1, hs], ?_⟩⟩
            · simp only [KeyMap.get!_eq, KeyMap.get?_erase_of_ne _ _ _ hk.1]
            · simp only [KeyMap.get!_eq, KeyMap.get?_erase_of_ne _ _ _ hk.1]
          · simp [hk.1, hk.2]
        · exact ⟨rfl, rfl, rfl, rfl, fun k hk =>
            ⟨hk, rfl, fun hs => ⟨hs, rfl⟩⟩, fun k hk => hk.1⟩
      obtain ⟨r1, r2, r3, r4, r6, r7⟩ := hRK
      refine ⟨a1.trans r1, a2.trans r2, a3.trans r3, a4.trans r4,
        fun k hk => ?_, fun k hk => ?_⟩
      · obtain ⟨b1, b2, b3⟩ := a6 k hk
        obtain ⟨c1, c2, c3⟩ := r6 k b1
        exact ⟨c1, b2.trans c2, fun hs =>
            ⟨(b3 (c3 hs).1).1, (b3 (c3 hs).1).2.trans (c3 hs).2⟩⟩
      · have hne : k ≠ keys[0]'(by omega) := by
          intro he; apply hk.2; rw [he]; exact List.getElem_mem _
        have hnd : k ∉ keys.drop 1 := by
          intro hd; exact hk.2 (List.mem_of_mem_drop hd)
        obtain ⟨b1, b2⟩ := a7 k ⟨r7 k ⟨hk.1, hne⟩, hnd⟩
        refine ⟨b1, fun hs => ?_⟩
        obtain ⟨c1, c2, c3⟩ := r6 k (r7 k ⟨hk.1, hne⟩)
        obtain ⟨d1, d2⟩ := c3 hs
        obtain ⟨e1, e2⟩ := b2 d1
        exact ⟨e1, e2.trans d2⟩

theorem mc_adopt_facts (node : CoreReqImplementation.Node)
    (cert : Option (Nat × ViewProof)) (now : Time) :
    let n := CoreReqImplementation.adopt node cert now
    (n = node ∨ n.epoch > node.epoch) ∧ n.held = node.held := by
  intro n
  simp only [n, CoreReqImplementation.adopt]
  split
  next hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨Or.inr hc.2, rfl⟩
  · exact ⟨Or.inl rfl, rfl⟩

def StageKeeps (node : CoreReqImplementation.Node) (E : List Key)
    (X : CoreReqImplementation.Node) : Prop :=
  X.epoch ≥ node.epoch ∧
  (∀ k, k ∈ node.held ∧ k ∉ E → k ∈ X.held) ∧
  (X.epoch = node.epoch → X.ecert = node.ecert ∧
    (∀ k, k ∈ node.held ∧ k ∉ E ∧ k ∈ node.since →
      k ∈ X.since ∧ X.since.get! k = node.since.get! k))

theorem stageKeeps_up {node X Y : CoreReqImplementation.Node} {E : List Key}
    (h : StageKeeps node E X) (he : Y.epoch > X.epoch)
    (hk : ∀ k, k ∈ X.held → k ∈ Y.held) : StageKeeps node E Y :=
  ⟨by have := h.1; omega, fun k hk' => hk k (h.2.1 k hk'),
    fun he' => by have := h.1; omega⟩

theorem stageKeeps_same {node X Y : CoreReqImplementation.Node} {E : List Key}
    (h : StageKeeps node E X) (he : Y.epoch = X.epoch) (hc : Y.ecert = X.ecert)
    (hk : ∀ k, k ∈ X.held → k ∈ Y.held)
    (hs : ∀ k, k ∈ X.held ∧ k ∈ X.since → k ∈ Y.since ∧
      Y.since.get! k = X.since.get! k) : StageKeeps node E Y := by
  refine ⟨he ▸ h.1, fun k hk' => hk k (h.2.1 k hk'), fun he' => ?_⟩
  obtain ⟨c1, c2⟩ := h.2.2 (he ▸ he')
  refine ⟨hc.trans c1, fun k hk' => ?_⟩
  obtain ⟨d1, d2⟩ := c2 k hk'
  obtain ⟨e1, e2⟩ := hs k ⟨h.2.1 k ⟨hk'.1, hk'.2.1⟩, d1⟩
  exact ⟨e1, e2.trans d2⟩

theorem stageKeeps_adopt {node X : CoreReqImplementation.Node} {E : List Key}
    (h : StageKeeps node E X) (cert : Option (Nat × ViewProof)) (now : Time) :
    StageKeeps node E (CoreReqImplementation.adopt X cert now) := by
  obtain ⟨a1, a2⟩ := mc_adopt_facts X cert now
  rcases a1 with ha | ha
  · rw [ha]; exact h
  · exact stageKeeps_up h ha (fun k hk => by rw [a2]; exact hk)

theorem preM_keeps (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node)
    (rt : NodeRuntime.Input TxBuf CoreReqAPI.Context LazySignature) :
    StageKeeps node (rt.ctx.executed) (preM codec node rt) := by
  have hW : StageKeeps node (rt.ctx.executed) (woke node) :=
    ⟨le_refl _, fun k hk => hk.1, fun _ => ⟨rfl, fun k hk => ⟨hk.2.2, rfl⟩⟩⟩
  have h3 : StageKeeps node (rt.ctx.executed)
      (pre3 (woke node) rt.ctx (now node rt)) := by
    have hA := stageKeeps_adopt hW (rt.ctx.newCertificate) (now node rt)
    unfold pre3
    dsimp only
    generalize CoreReqImplementation.adopt (woke node) (rt.ctx.newCertificate)
      (now node rt) = nA at hA ⊢
    have hR : StageKeeps node (rt.ctx.executed)
        (CoreReqImplementation.release nA (rt.ctx.executed)) := by
      obtain ⟨-, r2, r3, -, r6, r7⟩ := release_fields nA (rt.ctx.executed)
      refine ⟨by rw [r2]; exact hA.1, fun k hk =>
        (r7 k ⟨hA.2.1 k hk, hk.2⟩).1, fun he => ?_⟩
      obtain ⟨c1, c2⟩ := hA.2.2 (r2 ▸ he)
      refine ⟨r3.trans c1, fun k hk => ?_⟩
      obtain ⟨d1, d2⟩ := c2 k hk
      obtain ⟨-, e2⟩ := r7 k ⟨hA.2.1 k ⟨hk.1, hk.2.1⟩, hk.2.1⟩
      obtain ⟨f1, f2⟩ := e2 d1
      exact ⟨f1, f2.trans d2⟩
    split
    · exact hR
    · exact hR
  have hB : StageKeeps node (rt.ctx.executed)
      (CoreReqImplementation.admit_ codec
        (pre3 (woke node) rt.ctx (now node rt)) rt) := by
    have hS := admit_shape codec (pre3 (woke node) rt.ctx (now node rt)) rt
    dsimp only at hS
    obtain ⟨-, s2, s3, -, -, -, s7, s8, -, -, -⟩ := hS
    exact stageKeeps_same h3 s2 s3 (fun k hk => (s7 k hk).1)
      (fun k hk => s8 k ⟨hk.2, hk.1⟩)
  have hA : StageKeeps node (rt.ctx.executed) (preA codec node rt) := by
    unfold preA
    dsimp only
    split
    · exact hB
    · generalize CoreReqImplementation.admit_ codec
        (pre3 (woke node) rt.ctx (now node rt)) rt = nB at hB ⊢
      rcases mc_learn_cases codec nB rt (now node rt) with h | ⟨c, h⟩
      · rw [h]; exact hB
      · rw [h]; exact stageKeeps_adopt hB (some c) (now node rt)
  have hM := preM_frame codec node rt
  dsimp only at hM
  rw [hM]
  exact hA

theorem post_facts (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node)
    (rt : NodeRuntime.Input TxBuf CoreReqAPI.Context LazySignature) :
    let n' := postOf codec node rt
    n'.sent = node.sent ∧
    n'.epoch ≥ node.epoch ∧
    (n'.epoch = node.epoch → n'.ecert = node.ecert ∧
      (∀ k, k ∈ node.held ∧ k ∉ rt.ctx.executed ∧ k ∈ n'.held ∧
          k ∈ node.since →
        k ∈ n'.since ∧ n'.since.get! k = node.since.get! k)) := by
  intro n'
  have hK := preM_keeps codec node rt
  have hI := install_fields (preM codec node rt) (rt.ctx.installed ())
  dsimp only at hI
  obtain ⟨⟨-, -, i3⟩, i4, i5, -, -, -, i6, -, -⟩ := hI
  have hIs : ∀ k, k ∈ n'.held → k ∈ (preM codec node rt).since →
      k ∈ n'.since ∧ n'.since.get! k = (preM codec node rt).since.get! k := by
    intro k hk hs
    simp only [n', postOf] at hk ⊢
    generalize rt.ctx.installed () = inst at hk ⊢
    rcases inst with _ | ⟨num, ex⟩
    · exact ⟨hs, rfl⟩
    · exact ((release_fields _ _).2.2.2.2.1 k hk).2.2 hs
  have hsent : n'.sent = node.sent := by
    show (postOf codec node rt).sent = node.sent
    unfold postOf
    rw [i3]; exact (preM_same codec node rt).2.2
  refine ⟨hsent, by
      show (postOf codec node rt).epoch ≥ node.epoch
      unfold postOf; rw [i4]; exact hK.1, fun he => ?_⟩
  have he' : (preM codec node rt).epoch = node.epoch := by
    rw [← i4]; exact he
  obtain ⟨c1, c2⟩ := hK.2.2 he'
  refine ⟨by
      show (postOf codec node rt).ecert = node.ecert
      unfold postOf; rw [i5]; exact c1, fun k ⟨hk1, hk2, hk3, hk4⟩ => ?_⟩
  obtain ⟨d1, d2⟩ := c2 k ⟨hk1, hk2, hk4⟩
  obtain ⟨e1, e2⟩ := hIs k hk3 d1
  exact ⟨e1, e2.trans d2⟩

theorem node_step_facts {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : State) (tr : Transition Nonce)
    (id : NodeID) (h1 : Invar crypto addr codec cparams st)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    let st' := nextSt crypto addr codec st tr
    let n := st.nodes[id]!.get!
    let ok :=
      (match tr with | .local_ dest _ _ => dest = id | .global _ => False) ∧
      EnumeratedNetwork.TransitionOk st tr
    id < st'.nodes.length ∧ st'.nodes[id]!.isSome = true ∧
    (let n' := st'.nodes[id]!.get!
     (¬ ok → n' = n) ∧
     n'.params = n.params ∧
     (match tr with
      | .local_ _ ctx (.timeout ltime) =>
        ok →
          let time := if ltime > n.time then ltime else n.time
          let due := n.sent + n.params.duration < time
          if Idle n ctx then
            n' = n
          else
            n' = { CoreReqImplementation.suspect n ctx.expected time with
                   time := time, sent := if due then time else n.sent } ∧
            (st.sched.stable = true → ∀ tx, tx ∈ timeoutTxs codec n ctx time →
              ({ created := st.sched.time, dest := tx.dest, src :=
                  id, msg := tx.msg,
                 sigs := tx.sigs } : EnumeratedNetwork.MessageEvent) ∈ st'.sched.pendingm)
      | _ => True) ∧
     (match tr with
      | .local_ _ ctx l =>
        ok ∧ ¬ (match l with | .timeout _ => True | _ => False) →
          n'.sent = n.sent ∧
          n'.epoch ≥ n.epoch ∧
          (n'.epoch = n.epoch → n'.ecert = n.ecert ∧
            (∀ k, k ∈ n.held ∧ k ∉ ctx.executed ∧ k ∈ n'.held ∧
                k ∈ n.since →
              k ∈ n'.since ∧ n'.since.get! k = n.since.get! k))
      | .global _ => True)) := by
  intro st' n ok
  obtain ⟨e1, e2, e3⟩ := mc_stepNode_eq crypto (addr := addr) codec st tr id h2 h1.dir
  have hsome : st'.nodes[id]!.isSome = true := by
    by_cases hok : ok
    · rcases tr with g | ⟨dest, ctx, l⟩
      · exact hok.1.elim
      · have := (e3 hok).1
        show (nextSt crypto addr codec st (.local_ dest ctx l)).nodes[id]!.isSome = true
        rw [this]; rfl
    · show (nextSt crypto addr codec st tr).nodes[id]!.isSome = true
      rw [e2 hok]; exact h2.2
  refine ⟨by rw [e1]; exact h2.1, hsome, ?_⟩
  intro n'
  by_cases hok : ok
  · rcases tr with g | ⟨dest, ctx, l⟩
    · exact hok.1.elim
    obtain ⟨hdi, hok'⟩ := hok
    dsimp only at hdi e3
    subst hdi
    obtain ⟨e4, e5⟩ := e3 ⟨rfl, hok'⟩
    have hn' : n' = (stepHandle crypto codec st (.local_ dest ctx l)).1 := by
      have e4' : st'.nodes[dest]! =
          some (stepHandle crypto codec st (.local_ dest ctx l)).1 := e4
      show st'.nodes[dest]!.get! = _
      rw [e4']; rfl
    have hinv := h1.nodes dest h2
    have hSN := stepNode (addr := addr) crypto codec st (.local_ dest ctx l) ⟨trivial, hok'⟩
        hinv
    dsimp only at hSN
    have hnet :=
      (procedures_netSys crypto (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
      (stepTime st dest) (fun _ _ _ => { force := fun _ => true })).1
    have hnsz := size_honest hinv.size
    rw [hn']
    refine ⟨fun h => absurd ⟨rfl, hok'⟩ h, hSN.1, ?_⟩
    have hTF :=
      schedTransmit_facts crypto (addr := addr) (EnumeratedNetwork.schedHandle st.sched (.local_ dest ctx l :
      Transition Nonce)) _
        (stepHandle crypto codec st (.local_ dest ctx l)).2 dest
        (nodesAtDir_dir h1.dir h2.1 h2.2)
        (stepHandle_below_dir codec h1.dir h2.1 h2.2 ctx l)
    have hHF := schedHandle_facts st.sched
        (.local_ dest ctx l : Transition Nonce)
    dsimp only at hTF hHF
    have e5' : st'.sched = EnumeratedNetwork.schedTransmit crypto addr (EnumeratedNetwork.schedHandle st.sched
        (.local_ dest ctx l : Transition Nonce))
        (lift st.nodes[dest]!.get!.params.dir
          (stepHandle crypto codec st (.local_ dest ctx l)).2) dest := e5
    have hpend : st.sched.stable = true → ∀ tx,
        tx ∈ (stepHandle crypto codec st (.local_ dest ctx l)).2 →
        ({ created := st.sched.time, dest := tx.dest, src :=
            dest, msg := tx.msg,
           sigs := tx.sigs } : EnumeratedNetwork.MessageEvent) ∈ st'.sched.pendingm := by
      intro hst tx htx
      rw [e5', ← hHF.2.1]
      exact hTF.2.2.2.2.2.2.2.2.1 tx ⟨htx, by rw [hHF.1]; exact hst⟩
    clear hTF hHF e5 e4 e5'
    cases l with
    | timeout ltime =>
      have hT := handle_timeout_below codec st.nodes[dest]!.get!
        (stepInput crypto st (.local_ dest ctx (.timeout ltime))) trivial hnet
            hnsz
      simp only [stepInput, EnumeratedNetwork.transitionEvent] at hT
      simp only [stepHandle, stepInput, EnumeratedNetwork.transitionEvent] at hpend ⊢
      simp only [n]
      by_cases hi : Idle st.nodes[dest]!.get! ctx
      · simp only [hi, ↓reduceIte] at hT ⊢
        rw [hT]
        exact ⟨fun _ => rfl, fun h => absurd h.2 (by simp)⟩
      · simp only [hi, ↓reduceIte] at hT ⊢
        rw [hT]
        refine ⟨fun _ => ⟨rfl, fun hst tx htx => ?_⟩,
          fun h => absurd h.2 (by simp)⟩
        exact hpend hst tx (by rw [hT, Finset.empty_union]; exact htx)
    | interrupt =>
      have hO := (handle_other_below codec st.nodes[dest]!.get!
        (stepInput crypto st (.local_ dest ctx .interrupt)) trivial hnet hnsz).1
      refine ⟨trivial, fun _ => ?_⟩
      simp only [stepHandle] at hO ⊢
      rw [hO]
      exact post_facts codec _ _
    | message created src msg presigs =>
      have hO := (handle_other_below codec st.nodes[dest]!.get!
        (stepInput crypto st
            (.local_ dest ctx (.message created src msg presigs))) trivial hnet
                hnsz).1
      refine ⟨trivial, fun _ => ?_⟩
      simp only [stepHandle] at hO ⊢
      rw [hO]
      exact post_facts codec _ _
  · have hn' : n' = n := by
      have e2' : st'.nodes[id]! = st.nodes[id]! := e2 hok
      show st'.nodes[id]!.get! = st.nodes[id]!.get!
      rw [e2']
    rw [hn']
    refine ⟨fun _ => rfl, rfl, ?_, ?_⟩
    · rcases tr with g | ⟨dest, ctx, _ | ltime | _⟩ <;> try trivial
      exact fun h => absurd h hok
    · rcases tr with g | ⟨dest, ctx, l⟩
      · trivial
      · exact fun h => absurd h.1 hok

end CoreReqRemoveNetwork
