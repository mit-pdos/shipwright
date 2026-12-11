import Lib4.LogManager.Deadlines

open Runtime (NodeID Time Signature)
open ProtocolDefinitions (SeqNum ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace LogManagerRemoveNetwork

macro "lmomega" : tactic =>
  `(tactic| first | omega | ((try unfold Time at *) <;> (try unfold NodeID at *) <;>
    (try unfold SeqNum at *) <;> omega))

theorem timer_step {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (tr : LogManagerNetwork.Transition Nonce)
    (src : NodeID) (base : Nat) (h1 : InvarHelper crypto addr codec cparams st)
    (h2 : src < st.nodes.length ∧ st.nodes[src]!.isSome = true)
    (h3 : let st' := nextSt crypto addr codec st tr
      let n := st.nodes[src]!.get!
      src < st'.nodes.length ∧ st'.nodes[src]!.isSome = true ∧
      (let n' := st'.nodes[src]!.get!
       n'.params = n.params ∧
       n'.sent = n.sent ∧
       (match tr with
        | .local_ dest _ (.timeout ltime) =>
          dest = src ∧ ltime ≤ st.sched.time ∧
            (src ∈ st.sched.donet → ltime > st.sched.donet.get! src) →
            ltime ≤ n.params.duration + n.sent
        | _ => True))) :
    let st' := nextSt crypto addr codec st tr
    let (amu, ctask) := timerMeasure st src st.nodes[src]!.get! base
    let (amu', ctask') := timerMeasure st' src st'.nodes[src]!.get! base
    Orders.NatNat amu' amu ∨
        (¬ SimpleNetwork.Fair ctask st tr ∧ amu = amu' ∧ ctask = ctask') := by
  obtain ⟨-, -, hp, hsent, hto⟩ := h3
  obtain ⟨-, htime', -, hdon, hdonT⟩ := dl_net_step crypto (addr := addr) codec st tr h1.dir
  rcases tr with _ | ⟨_, _, l⟩ <;> (try cases l) <;>
    exact CoreTimer.timer_step st _ _ src _ _ base h2.1 (h1.net.1 src) htime' hdon hdonT
      (by rw [hp, hsent]) hto

theorem hbCreated_in (codec : Codec.Bytes Message)
    (pendingm : Finset EnumeratedNetwork.MessageEvent) (h : NodeID) (x : Nat) :
    x ∈ hbCreated codec pendingm h ↔
      ∃ e, e ∈ pendingm ∧ SelfFetchEv codec h e ∧ e.created = x := by
  simp only [hbCreated, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨e, ⟨he, hs⟩, rfl⟩; exact ⟨e, he, hs, rfl⟩
  · rintro ⟨e, he, hs, rfl⟩; exact ⟨e, ⟨he, hs⟩, rfl⟩

theorem hbPick_mem (codec : Codec.Bytes Message)
    (pendingm : Finset EnumeratedNetwork.MessageEvent) (h : NodeID) (c : Nat)
    (hne : (hbAt codec pendingm h c).Nonempty) :
    hbPick codec pendingm h c ∈ hbAt codec pendingm h c := by
  unfold hbPick; rw [dif_pos hne]; exact Classical.choose_spec hne

theorem hbAt_min (codec : Codec.Bytes Message)
    (pendingm : Finset EnumeratedNetwork.MessageEvent) (h : NodeID)
    (hc : (hbCreated codec pendingm h).card > 0) :
    (hbAt codec pendingm h (Set_.min_ (hbCreated codec pendingm h))).Nonempty := by
  obtain ⟨e, he, hs, heq⟩ := (hbCreated_in codec pendingm h _).1 (Set_.min_mem _ hc)
  exact ⟨e, Finset.mem_filter.2 ⟨he, hs, heq⟩⟩

theorem hb_deliver_fair {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message) (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (tr : LogManagerNetwork.Transition Nonce)
    (h : NodeID) (hc : Codec.Invertible codec) (e : EnumeratedNetwork.MessageEvent)
    (he : SelfFetchEv codec h e)
    (hd : (match tr with | .local_ _ _ (.message ..) => True | _ => False) ∧
      e = removed tr) :
    AbstractLogManager.HeartbeatFair (privateCall crypto codec) crypto h
      (aState crypto codec cparams st) (aTrans crypto addr codec cparams st tr) := by
  obtain ⟨hm, rfl⟩ := hd
  rcases tr with g | ⟨d, ctx, l⟩
  · exact hm.elim
  cases l with
  | message created src msg presigs =>
    obtain ⟨hdh, -, -, b, hmsg⟩ := he
    simp only [removed] at hdh hmsg
    intro _
    simp only [mc_aTrans_base, EnumeratedNetwork.transitionEvent]
    refine ⟨hdh, b, ?_⟩
    show AbstractLogManager.fetchOf codec msg = some (h, b)
    rw [hmsg]; unfold AbstractLogManager.fetchOf fetchMsg; rw [decodes codec _ hc]
  | _ => exact hm.elim

abbrev StepsAt {Nonce : Type} (st : LogManagerNetwork.State)
    (tr : LogManagerNetwork.Transition Nonce) (id : NodeID) : Prop :=
  (match tr with | .local_ dest _ _ => dest = id | .global _ => False) ∧
    EnumeratedNetwork.TransitionOk st tr

theorem hb_node {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message) (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (tr : LogManagerNetwork.Transition Nonce)
    (id : NodeID) (h1 : InvarHelper crypto addr codec cparams st)
    (h2 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true) :
    let st' := nextSt crypto addr codec st tr
    id < st'.nodes.length ∧ st'.nodes[id]!.isSome = true ∧
    (¬ StepsAt st tr id → st'.nodes[id]!.get! = st.nodes[id]!.get!) ∧
    (match tr with
     | .local_ dest _ _ => dest = id ∧ EnumeratedNetwork.TransitionOk st tr →
        st'.nodes[id]!.get! = (stepHandle crypto codec st tr).1 ∧
        (st.sched.stable = true → ∀ tx, tx ∈ (stepHandle crypto codec st tr).2 →
          ({ created := st.sched.time, dest := tx.dest, src := id, msg := tx.msg,
             sigs := tx.sigs } : EnumeratedNetwork.MessageEvent) ∈ st'.sched.pendingm)
     | .global _ => True) := by
  intro st'
  have hs := nextState_shape crypto (addr := addr) codec st tr h1.dir
  have hP := pending_step crypto (addr := addr) codec st tr h1.dir
  rcases tr with g | ⟨dest, ctx, l⟩
  · have hn : st'.nodes = st.nodes := by
      simp only at hs; split at hs <;> exact hs.1
    exact ⟨by rw [hn]; exact h2.1, by rw [hn]; exact h2.2,
      fun _ => by show st'.nodes[id]!.get! = _; rw [hn], trivial⟩
  · simp only at hs hP
    by_cases hok : EnumeratedNetwork.TransitionOk st
        (.local_ dest ctx l : LogManagerNetwork.Transition Nonce)
    · rw [if_pos hok] at hs
      have hn : st'.nodes = _ := hs.1
      have hget : ∀ i, st'.nodes[i]! = if dest = i ∧ i < st.nodes.length then
          some (stepHandle crypto codec st (.local_ dest ctx l)).1 else st.nodes[i]! := by
        intro i; rw [hn, mc_set_get]
      refine ⟨by rw [hn, List.length_set]; exact h2.1, ?_, ?_, ?_⟩
      · rw [hget]; split_ifs
        · rfl
        · exact h2.2
      · intro hno
        show st'.nodes[id]!.get! = _
        rw [hget, if_neg (fun hx => hno ⟨hx.1, hok⟩)]
      · rintro ⟨rfl, -⟩
        refine ⟨?_, fun hst tx htx => hP.2.2.2.2.2.1 ⟨hok, hst⟩ tx htx⟩
        show st'.nodes[dest]!.get! = _
        rw [hget, if_pos ⟨rfl, h2.1⟩]; rfl
    · rw [if_neg hok] at hs
      have hn : st'.nodes = st.nodes := hs.1
      exact ⟨by rw [hn]; exact h2.1, by rw [hn]; exact h2.2,
        fun _ => by show st'.nodes[id]!.get! = _; rw [hn], fun hx => absurd hx.2 hok⟩

theorem hb_timeout {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message) (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (dest : NodeID) (ctx : LogManagerAPI.Context)
    (ltime : Time) (h1 : InvarHelper crypto addr codec cparams st)
    (h2 : dest < st.nodes.length ∧ st.nodes[dest]!.isSome = true)
    (haw : st.nodes[dest]!.get!.awake = true) (hho : ctx.holding () = true) :
    (stepHandle crypto codec st (.local_ dest ctx (.timeout ltime))).1 =
        tickNode st.nodes[dest]!.get! ltime ∧
      (LogManagerImplementation.dueAt st.nodes[dest]!.get! ltime = true →
        ({ dest := dest, msg := fetchMsg codec dest (ctx.base), sigs := [] } : Tx) ∈
          (stepHandle crypto codec st (.local_ dest ctx (.timeout ltime))).2) := by
  have hinv := h1.nodes dest h2
  have hnet := stepInput_netSys crypto st (.local_ dest ctx (.timeout ltime))
  have hT := handle_timeout_below codec st.nodes[dest]!.get!
    (stepInput crypto st (.local_ dest ctx (.timeout ltime))) rfl hnet hinv.size
  simp only [stepInput, EnumeratedNetwork.transitionEvent] at hT
  simp only [stepHandle, stepInput, EnumeratedNetwork.transitionEvent]
  have hni : ¬ Idle st.nodes[dest]!.get! ctx := by
    unfold Idle LogManagerImplementation.idle; rw [haw, hho]; simp
  simp only [hni, ↓reduceIte] at hT
  rw [hT]
  refine ⟨rfl, fun hdue => ?_⟩
  simp only [Finset.empty_union, timeoutTxs, Finset.mem_union]
  left; left
  rw [if_pos ⟨hdue, Or.inr hho⟩]
  simp only [fetchTxs, allTxs, Dafny.Set.mem_ofFn]
  refine ⟨dest, by rw [hinv.size]; exact h2.1, ?_⟩
  simp only [fetchMsg, hinv.id]

theorem hb_task {Nonce : Type} (crypto : Cryptosystem Nonce)
    {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message) (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State) (tr : LogManagerNetwork.Transition Nonce)
    (h : NodeID) (hc : Codec.Invertible codec) (hinv : InvarHelper crypto addr codec cparams st)
    (hen : AbstractLogManager.HeartbeatEnabled (aState crypto codec cparams st)
      (aTrans crypto addr codec cparams st tr) h)
    (hnf : ¬ AbstractLogManager.HeartbeatFair (privateCall crypto codec) crypto h
      (aState crypto codec cparams st) (aTrans crypto addr codec cparams st tr)) :
    let st' := nextSt crypto addr codec st tr
    let (amu, ctask) := hbMeasure codec st h
    let (amu', ctask') := hbMeasure codec st' h
    Orders.NatNat amu' amu ∨
      (¬ SimpleNetwork.Fair ctask st tr ∧ amu = amu' ∧ ctask = ctask') := by
  intro st'
  simp only [st']
  clear st'
  obtain ⟨an, han, haw, hho, hst⟩ := hen
  obtain ⟨hl, hs, rfl⟩ := honestNode_iff_get!.1 han
  have hA := a_nodeAt (crypto := crypto) codec cparams st h
  rw [hA.1] at hl
  have hs' : st.nodes[h]!.isSome = true := by rw [← hA.2.1 hl]; exact hs
  rw [hA.2.2 ⟨hl, hs'⟩] at haw
  have haw' : st.nodes[h]!.get!.awake = true := haw
  have hst' : st.sched.stable = true := hst
  have hact : HbActive st h := ⟨hst', ⟨hl, hs'⟩, haw'⟩
  obtain ⟨hl', hs'', hnok, hok⟩ := hb_node crypto (addr := addr) codec cparams st tr h hinv ⟨hl, hs'⟩
  obtain ⟨hstab', htime', hnew, -, -⟩ := dl_net_step crypto (addr := addr) codec st tr hinv.dir
  have hP := pending_step crypto (addr := addr) codec st tr hinv.dir
  have htime_ge : st.sched.time ≤ (nextSt crypto addr codec st tr).sched.time := by
    have e := htime'; split at e <;> lmomega
  set st' := nextSt crypto addr codec st tr with hst'def
  have hkeep : ∀ e, e ∈ st.sched.pendingm → SelfFetchEv codec h e → e ∈ st'.sched.pendingm :=
    fun e he hse => hP.2.1 e ⟨he, fun hd =>
      hnf (hb_deliver_fair crypto (addr := addr) codec cparams st tr h hc e hse hd)⟩
  have haw2 : st'.nodes[h]!.get!.awake = true := by
    by_cases hk : StepsAt st tr h
    · rcases tr with g | ⟨dest, ctx, l⟩
      · exact hk.1.elim
      · obtain ⟨hd, hok'⟩ := hk
        simp only at hd
        subst hd
        rw [(hok ⟨rfl, hok'⟩).1]
        cases l with
        | timeout lt =>
          have hho' : ctx.holding () = true := by
            have := hho; rw [mc_aTrans_base] at this; exact this rfl
          rw [(hb_timeout crypto (addr := addr) codec cparams st dest ctx lt hinv ⟨hl, hs'⟩
            haw' hho').1]
          exact haw'
        | interrupt =>
          have hnet := stepInput_netSys crypto st (.local_ dest ctx .interrupt)
          have hO := (handle_other_below codec st.nodes[dest]!.get!
            (stepInput crypto st (.local_ dest ctx .interrupt)) trivial hnet
            (hinv.nodes dest ⟨hl, hs'⟩).size).1
          simp only [stepHandle] at hO ⊢
          rw [hO]; exact (stages_params codec _ _).2.2.2.2
        | message created src msg presigs =>
          have hnet := stepInput_netSys crypto st (.local_ dest ctx (.message created src msg presigs))
          have hO := (handle_other_below codec st.nodes[dest]!.get!
            (stepInput crypto st (.local_ dest ctx (.message created src msg presigs))) trivial hnet
            (hinv.nodes dest ⟨hl, hs'⟩).size).1
          simp only [stepHandle] at hO ⊢
          rw [hO]; exact (stages_params codec _ _).2.2.2.2
    · rw [hnok hk]; exact haw'
  have hact' : HbActive st' h := ⟨hstab' hst', ⟨hl', hs''⟩, haw2⟩
  have hcr : ∀ e, e ∈ st.sched.pendingm → e.created ≤ st.sched.time := hinv.net.2.1
  set C := hbCreated codec st.sched.pendingm h with hC
  set C' := hbCreated codec st'.sched.pendingm h with hC'
  have hsub : C ⊆ C' := by
    intro x hx
    obtain ⟨e, he, hse, rfl⟩ := (hbCreated_in codec _ h x).1 hx
    exact (hbCreated_in codec _ h _).2 ⟨e, hkeep e he hse, hse, rfl⟩
  have hnewC : ∀ x, x ∈ C' → x ∈ C ∨ x = st.sched.time := by
    intro x hx
    obtain ⟨e, he, hse, rfl⟩ := (hbCreated_in codec _ h x).1 hx
    by_cases hold : e ∈ st.sched.pendingm
    · exact Or.inl ((hbCreated_in codec _ h _).2 ⟨e, hold, hse, rfl⟩)
    · exact Or.inr (hnew e ⟨he, hold⟩)
  have hmeas : hbMeasure codec st h = (if C.card > 0 then
      (if Set_.min_ C < st.sched.time then
        ((0, 1), .messageF (hbPick codec st.sched.pendingm h (Set_.min_ C)))
      else ((0, 2), .tickF))
      else timerMeasure st h st.nodes[h]!.get! 1) := by
    simp only [hbMeasure, hact, not_true_eq_false, ↓reduceIte, hC]
  have hmeas' : hbMeasure codec st' h = (if C'.card > 0 then
      (if Set_.min_ C' < st'.sched.time then
        ((0, 1), .messageF (hbPick codec st'.sched.pendingm h (Set_.min_ C')))
      else ((0, 2), .tickF))
      else timerMeasure st' h st'.nodes[h]!.get! 1) := by
    simp only [hbMeasure, hact', not_true_eq_false, ↓reduceIte, hC']
  rw [hmeas, hmeas']
  by_cases hCp : C.card > 0
  ·
    have hCp' : C'.card > 0 := by
      obtain ⟨x, hx⟩ := Finset.card_pos.1 hCp
      exact Finset.card_pos.2 ⟨x, hsub hx⟩
    have hmle : Set_.min_ C ≤ st.sched.time := by
      obtain ⟨e, he, -, heq⟩ := (hbCreated_in codec _ h _).1 (Set_.min_mem _ hCp)
      rw [← heq]; exact hcr e he
    have hmin : Set_.min_ C' = Set_.min_ C := by
      apply Set_.min_eq_of_forall_le _ _ (hsub (Set_.min_mem _ hCp))
      intro y hy
      rcases hnewC y hy with hy | rfl
      · exact (Set_.min_le_and_mem C y hy).1
      · exact hmle
    rw [if_pos hCp, if_pos hCp', hmin]
    by_cases hlt : Set_.min_ C < st.sched.time
    · have hlt' : Set_.min_ C < st'.sched.time := Nat.lt_of_lt_of_le hlt htime_ge
      rw [if_pos hlt, if_pos hlt']
      have hat : hbAt codec st'.sched.pendingm h (Set_.min_ C) =
          hbAt codec st.sched.pendingm h (Set_.min_ C) := by
        ext e
        simp only [hbAt, Finset.mem_filter]
        constructor
        · rintro ⟨he, hse, hce⟩
          refine ⟨?_, hse, hce⟩
          by_contra hold
          have := hnew e ⟨he, hold⟩
          lmomega
        · rintro ⟨he, hse, hce⟩
          exact ⟨hkeep e he hse, hse, hce⟩
      have hpk : hbPick codec st'.sched.pendingm h (Set_.min_ C) =
          hbPick codec st.sched.pendingm h (Set_.min_ C) := by
        unfold hbPick; rw [hat]
      rw [hpk]
      right
      refine ⟨fun hf => ?_, rfl, rfl⟩
      have hmem := hbPick_mem codec st.sched.pendingm h (Set_.min_ C) (hbAt_min codec _ h hCp)
      obtain ⟨hpe, hpse, -⟩ := Finset.mem_filter.1 hmem
      apply hnf
      apply hb_deliver_fair crypto (addr := addr) codec cparams st tr h hc _ hpse
      have hf' := hf hpe
      rcases tr with g | ⟨d, ctx, l⟩
      · exact hf'.elim
      cases l with
      | message created src msg presigs =>
        obtain ⟨hd, hcr', hsr, hm, hp⟩ := hf'
        refine ⟨trivial, ?_⟩
        generalize hbPick codec st.sched.pendingm h (Set_.min_ C) = e at hd hcr' hsr hm hp
        cases e
        simp only [removed] at *
        subst hd hcr' hsr hm hp
        rfl
      | _ => exact hf'.elim
    · have hge : Set_.min_ C = st.sched.time := by lmomega
      rw [if_neg hlt]
      by_cases htk : tr = .global .tick ∧ EnumeratedNetwork.TickOk st.sched st.nodes.length
      · have ht' : st'.sched.time = st.sched.time + 1 := by rw [htime', if_pos htk]
        rw [if_pos (by have := hmin; lmomega)]
        left; right; exact ⟨rfl, Nat.one_lt_two⟩
      · have ht' : st'.sched.time = st.sched.time := by rw [htime', if_neg htk]
        rw [if_neg (by have := hmin; lmomega)]
        right
        exact ⟨fun hf => htk ((CoreTimer.fair_tick st tr).1 hf), rfl, rfl⟩
  · rw [if_neg hCp]
    have hfst : 1 + 1 ≤ (timerMeasure st h st.nodes[h]!.get! 1).1.1 :=
      CoreTimer.measure_fst st h _ 1
    by_cases hCp' : C'.card > 0
    · rw [if_pos hCp']
      left; left
      split_ifs <;> (simp only at hfst ⊢; lmomega)
    · rw [if_neg hCp']
      have hC0 : ∀ e, e ∈ st'.sched.pendingm → ¬ SelfFetchEv codec h e := by
        intro e he hse
        exact hCp' (Finset.card_pos.2 ⟨e.created, (hbCreated_in codec _ h _).2 ⟨e, he, hse, rfl⟩⟩)
      refine timer_step crypto (addr := addr) codec cparams st tr h 1 hinv ⟨hl, hs'⟩
        ⟨hl', hs'', ?_⟩
      by_cases hk : StepsAt st tr h
      · rcases tr with g | ⟨dest, ctx, l⟩
        · exact hk.1.elim
        obtain ⟨hd, hok'⟩ := hk
        simp only at hd
        subst hd
        have hn' := (hok ⟨rfl, hok'⟩).1
        have hSN := stepNode crypto codec st (.local_ dest ctx l) ⟨trivial, hok'⟩
          (hinv.nodes dest ⟨hl, hs'⟩) (hinv.ck dest ⟨hl, hs'⟩)
        dsimp only [StepOut] at hSN
        refine ⟨by rw [hn']; exact hSN.1, ?_⟩
        cases l with
        | timeout lt =>
          have hho' : ctx.holding () = true := by
            have := hho; rw [mc_aTrans_base] at this; exact this rfl
          obtain ⟨hT, hsend⟩ := hb_timeout crypto (addr := addr) codec cparams st dest ctx lt hinv
            ⟨hl, hs'⟩ haw' hho'
          have hnd : LogManagerImplementation.dueAt st.nodes[dest]!.get! lt = false := by
            cases hdu : LogManagerImplementation.dueAt st.nodes[dest]!.get! lt
            · rfl
            · exfalso
              apply hC0 _ ((hok ⟨rfl, hok'⟩).2 hst' _ (hsend hdu))
              exact ⟨rfl, rfl, rfl, _, rfl⟩
          rw [hn', hT]
          refine ⟨by simp only [tickNode, hnd, Bool.false_eq_true, ↓reduceIte], ?_⟩
          rintro ⟨-, hle, -⟩
          simp only [LogManagerImplementation.dueAt, decide_eq_false_iff_not] at hnd
          split_ifs at hnd <;> lmomega
        | interrupt =>
          have hnet := stepInput_netSys crypto st (.local_ dest ctx .interrupt)
          have hO := (handle_other_below codec st.nodes[dest]!.get!
            (stepInput crypto st (.local_ dest ctx .interrupt)) trivial hnet
            (hinv.nodes dest ⟨hl, hs'⟩).size).1
          simp only [stepHandle] at hO hn'
          rw [hn', hO]
          exact ⟨(postOf_time codec _ _).2, trivial⟩
        | message created src msg presigs =>
          have hnet := stepInput_netSys crypto st (.local_ dest ctx (.message created src msg presigs))
          have hO := (handle_other_below codec st.nodes[dest]!.get!
            (stepInput crypto st (.local_ dest ctx (.message created src msg presigs))) trivial hnet
            (hinv.nodes dest ⟨hl, hs'⟩).size).1
          simp only [stepHandle] at hO hn'
          rw [hn', hO]
          exact ⟨(postOf_time codec _ _).2, trivial⟩
      · rw [hnok hk]
        refine ⟨rfl, rfl, ?_⟩
        rcases tr with g | ⟨dest, ctx, l⟩
        · trivial
        cases l with
        | timeout lt =>
          rintro ⟨rfl, hle, -⟩
          exact absurd ⟨rfl, hl, hs', hle⟩ hk
        | _ => trivial

end LogManagerRemoveNetwork
