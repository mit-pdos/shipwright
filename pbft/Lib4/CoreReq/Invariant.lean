import Lib4.CoreReq.Transition

open Runtime (NodeID Time)
open ProtocolDefinitions (SeqNum ViewProof)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace CoreReqRemoveNetwork

def removed {Nonce : Type} (tr : Transition Nonce) :
    EnumeratedNetwork.MessageEvent :=
  match tr with
  | .local_ dest _ (.message created src msg presigs) =>
    { created := created, dest := dest, src := src, msg := msg,
      sigs := EnumeratedNetwork.presigsMessages presigs }
  | _ => default

theorem pending_step {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    (st : State) (tr : Transition Nonce)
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
        (.local_ dest ctx l : Transition Nonce)
    · rw [ite_eq_left hok] at hs
      have ht := schedTransmit_facts crypto (addr := addr) (EnumeratedNetwork.schedHandle st.sched
        (.local_ dest ctx l : Transition Nonce)) _
        (stepHandle crypto codec st (.local_ dest ctx l)).2 dest
        (nodesAtDir_dir hD hok.1 hok.2.1)
        (stepHandle_below_dir codec hD hok.1 hok.2.1 ctx l)
      simp only at ht
      obtain ⟨ht1, ht2, -, ht4, -, ht6, -, -, ht9, -, -, ht11⟩ := ht
      have hsch : st'.sched = _ := hs.2
      have hsub : ∀ e, e ∈ st.sched.pendingm ∧
          ¬ ((match
            (.local_ dest ctx l : Transition Nonce) with
            | .local_ _ _ (.message ..) => True | _ => False) ∧
            e = removed
              (.local_ dest ctx l : Transition Nonce)) →
          e ∈
            (EnumeratedNetwork.schedHandle st.sched
              (.local_ dest ctx l : Transition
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
              (.local_ dest ctx l : Transition Nonce) ∉
              (EnumeratedNetwork.schedHandle st.sched
              (.local_ dest ctx l : Transition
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
    have htime : ¬ ((.local_ dest ctx l : Transition Nonce) =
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
          (.local_ dest ctx l : Transition Nonce)) _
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

theorem mc_ck_view {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    (st : State) (tr : Transition Nonce)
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
  · rcases mc_step_cases crypto (addr := addr) codec st (.global g) hD with ⟨hn, hsg⟩ | hloc
    · exact ⟨(hsame hn hsg).1, (hsame hn hsg).2.1, (hsame hn hsg).2.2, trivial⟩
    · exact hloc.elim
  by_cases hok : EnumeratedNetwork.TransitionOk st
      (.local_ dest ctx l : Transition Nonce)
  swap
  · have hN := nextState_shape crypto (addr := addr) codec st (.local_ dest ctx l) hD
    dsimp only at hN
    simp only [hok, ↓reduceIte] at hN
    have hsg : st'.sched.signed = st.sched.signed := by
      simp only [st', hN.2]
      cases l <;> first
          | rfl | exact (mc_schedHandle_facts (Nonce := Nonce) st.sched _).2.2.2.1
    obtain ⟨a, b, c⟩ := hsame hN.1 hsg
    exact ⟨a, b, c, fun h => absurd h hok⟩
  · have hN := nextState_shape crypto (addr := addr) codec st (.local_ dest ctx l) hD
    dsimp only at hN
    simp only [hok, ↓reduceIte] at hN
    obtain ⟨hn, hsch⟩ := hN
    have hST := mc_schedTransmit_facts crypto (addr := addr) (EnumeratedNetwork.schedHandle st.sched
      (.local_ dest ctx l : Transition Nonce)) _
      (stepHandle crypto codec st (.local_ dest ctx l)).2 dest
      (nodesAtDir_dir hD hok.1 hok.2.1)
      (stepHandle_below_dir codec hD hok.1 hok.2.1 ctx l)
    have hSHs := (mc_schedHandle_facts st.sched
      (.local_ dest ctx l : Transition Nonce)).2.2.2.1
    have hlen : st'.nodes.length =
        st.nodes.length := by simp only [st', hn, List.length_set]
    have hget : ∀ i, st'.nodes[i]! = if dest = i ∧ i < st.nodes.length
        then some (stepHandle crypto codec st (.local_ dest ctx l)).1 else
              st.nodes[i]! := by
      intro i; simp only [st', hn]; exact mc_set_get _ _ _ _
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

private theorem dl_step_nodes {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : State) (tr : Transition Nonce)
    (h : Invar crypto addr codec cparams st) :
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
    have hSN := stepNode (addr := addr) crypto codec st (.local_ dest ctx l) ⟨trivial, hok⟩
      (h.nodes dest ⟨hok.1, hok.2.1⟩)
    simp only at hSN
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
    (codec : Codec.Bytes Message)
    (st : State) (dest : Nat) (ctx : CoreReqAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hok : EnumeratedNetwork.TransitionOk st
        (.local_ dest ctx l : Transition Nonce))
    (hD : NodesAtDir crypto addr st) :
    let st' := nextSt crypto addr codec st (.local_ dest ctx l)
    st'.nodes = st.nodes.set dest
      (some (stepHandle crypto codec st (.local_ dest ctx l)).1) ∧
    st'.sched = EnumeratedNetwork.schedTransmit crypto addr (EnumeratedNetwork.schedHandle st.sched
      (.local_ dest ctx l : Transition Nonce))
      (lift st.nodes[dest]!.get!.params.dir
        (stepHandle crypto codec st (.local_ dest ctx l)).2) dest := by
  have hN := nextState_shape crypto (addr := addr) codec st (.local_ dest ctx l) hD
  dsimp only at hN
  simp only [hok, ↓reduceIte] at hN
  exact hN

private theorem dl_step_frame {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    (st : State)
    (tr : Transition Nonce) (id : Nat)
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

private theorem dl_nodeInvar_carry {st st' : State}
    {n n' : CoreReqImplementation.Node} {id : Nat}
    (hlen : st'.nodes.length = st.nodes.length)
    (hIP : interpretParams st'.nodes = interpretParams st.nodes)
    (hp : n'.params = n.params) (ht : n'.time ≤ stepTime st' id)
    (hr : ReplicaOk n')
    (ha : n'.awake = false → n' = CoreReqImplementation.init n'.params)
    (h : NodeInvar st n id) : NodeInvar st' n' id where
  size := by rw [hp, hlen]; exact h.size
  nodeId := by rw [hp]; exact h.nodeId
  duration := by rw [hp, hIP]; exact h.duration
  capacity := by rw [hp, hIP]; exact h.capacity
  allotment := by rw [hp, hIP]; exact h.allotment
  vduration := by rw [hp, hIP]; exact h.vduration
  leader0 := by rw [hp, hIP]; exact h.leader0
  time := ht
  replica := hr
  period := by rw [hp, hIP]; exact h.period
  window := by rw [hp, hIP]; exact h.window
  issuers := by rw [hp, hIP]; exact h.issuers
  asleep := ha

theorem pendInvar_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : State) (tr : Transition Nonce)
    (h : Invar crypto addr codec cparams st) :
    PendInvar (nextSt crypto addr codec st tr) := by
  have hN := dl_net_step crypto (addr := addr) codec st tr h.dir
  have hP := pending_step crypto (addr := addr) codec st tr h.dir
  have hV := mc_ck_view crypto (addr := addr) codec st tr h.dir
  have hSN := dl_step_nodes crypto (addr := addr) codec cparams st tr h
  simp only at hN hP hV hSN
  obtain ⟨-, hT, hC, -, -⟩ := hN
  obtain ⟨hdel, -, -, hP4, hP5, -, -⟩ := hP
  obtain ⟨hlen, -, -⟩ := hSN
  refine ⟨?_, ?_⟩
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
      · exact h.pend.fresh e ⟨hold, hd'⟩
    · have hc : @Eq Nat e.created st.sched.time := hC e ⟨he, hold⟩
      split
      · show @LE.le Nat _ (st.sched.time + 1) (e.created + st.sched.delay + 1)
        omega
      · show @LE.le Nat _ st.sched.time (e.created + st.sched.delay + 1)
        omega
  · intro e he
    rw [hV.1 e.src]
    by_cases hold : e ∈ st.sched.pendingm
    · exact h.pend.honest e hold
    · rcases tr with g | ⟨dest, ctx, l⟩
      · exact absurd (hP4 (fun h => h.1.elim) he) hold
      by_cases hok : EnumeratedNetwork.TransitionOk st
          (.local_ dest ctx l : Transition Nonce)
      · obtain ⟨-, tx, htx, rfl⟩ := hP5 hok e ⟨he, hold⟩
        exact ⟨hok.1, hok.2.1⟩
      · exact absurd (hP4 (fun h => hok h.2) he) hold

theorem invar_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : State) (tr : Transition Nonce)
    (h : Invar crypto addr codec cparams st) :
    let st' := nextSt crypto addr codec st tr
    Invar crypto addr codec cparams st' ∧
    st'.nodes.length = st.nodes.length ∧
    (∀ i : Nat, i < st.nodes.length → st'.nodes[i]!.isSome =
        st.nodes[i]!.isSome) ∧
    (∀ i : Nat, i < st.nodes.length ∧ st.nodes[i]!.isSome = true →
      st'.nodes[i]!.get!.params = st.nodes[i]!.get!.params) ∧
    EnumeratedNetwork.honestNodes st'.nodes = EnumeratedNetwork.honestNodes st.nodes ∧
    interpretParams st'.nodes = interpretParams st.nodes := by
  dsimp only
  have hDir := h.dir
  have hSN := dl_step_nodes crypto (addr := addr) codec cparams st tr h
  have hV := mc_ck_view crypto (addr := addr) codec st tr hDir
  have hN := dl_net_step crypto (addr := addr) codec st tr hDir
  simp only at hSN hV hN
  obtain ⟨hlen, hsome, hpar⟩ := hSN
  obtain ⟨-, hT, hC, hD1, hD2⟩ := hN
  have hIP := interpretParams_same st.nodes (nextSt crypto addr codec st tr).nodes
      hlen hsome hpar
  refine ⟨?_, hlen, hsome, hpar, hIP.1, hIP.2⟩
  have htime : st.sched.time ≤ (nextSt crypto addr codec st tr).sched.time := by
    rw [hT]
    split
    · exact Nat.le_succ _
    · exact Nat.le_refl _
  refine ⟨?_, ?_, nodesAtDir_of_params hDir hlen hsome hpar,
    pendInvar_next crypto (addr := addr) codec cparams st tr h⟩
  · intro id hid
    have hh : HonestAt st.nodes id := (hV.1 id).1 hid
    have hNI0 := h.nodes id hh
    by_cases hloc : (match tr with
      | .local_ dest _ _ => EnumeratedNetwork.TransitionOk st tr ∧ id = dest
      | .global _ => False)
    · rcases tr with g | ⟨dest, ctx, l⟩
      · exact hloc.elim
      obtain ⟨hok, hdi⟩ := hloc
      subst hdi
      have hSN := stepNode (addr := addr) crypto codec st (.local_ id ctx l) ⟨trivial, hok⟩
        hNI0
      simp only at hSN
      obtain ⟨s1, s6, s8, -, s9⟩ := hSN
      have hL := dl_local_ok crypto (addr := addr) codec st id ctx l hok hDir
      simp only at hL
      rw [(hV.2.2.2 hok).1]
      refine dl_nodeInvar_carry hlen hIP.2 s1 ?_ s8 s9 hNI0
      simp only [stepTime, hL.2]
      exact s6
    · obtain ⟨hnode, hST⟩ := dl_step_frame crypto (addr := addr) codec st tr id hh hloc hDir
      rw [hnode]
      exact dl_nodeInvar_carry hlen hIP.2 rfl (hST ▸ hNI0.time) hNI0.replica
        hNI0.asleep hNI0
  · refine ⟨fun id hid => ?_, fun e he => ?_⟩
    · have hold : id ∈ st.sched.donet → st.sched.donet.get! id ≤
          (nextSt crypto addr codec st tr).sched.time :=
            fun hm => Nat.le_trans (h.net.donet id hm) htime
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
      · exact Nat.le_trans (h.net.created e hold) htime
      · rw [hC e ⟨he, hold⟩]
        exact htime

end CoreReqRemoveNetwork
