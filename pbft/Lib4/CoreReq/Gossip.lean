import Lib4.CoreReq.Measures

open Runtime (NodeID Time Signature)
open ProtocolDefinitions (SeqNum ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

namespace CoreReqRemoveNetwork

theorem evCreated_in (pendingm : Finset EnumeratedNetwork.MessageEvent) (dest : NodeID)
    (src : NodeID) (msg : Runtime.Message) (x : Nat) :
    x ∈ evCreated pendingm dest src msg ↔ ev x dest src msg ∈ pendingm := by
  simp only [evCreated, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨e, ⟨he, hd, hs, hm, hg⟩, rfl⟩
    have : ev e.created dest src msg = e := by
      cases e; simp only [ev] at *; subst hd hs hm hg; rfl
    rw [this]; exact he
  · intro h
    exact ⟨_, ⟨h, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem ev_min_stable {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : State) (tr : Transition Nonce)
    (dest : NodeID) (src : NodeID) (msg : Runtime.Message)
    (h1 : Invar crypto addr codec cparams st)
    (h2 : (evCreated st.sched.pendingm dest src msg).card > 0)
    (h3 : ¬ ((match tr with | .local_ _ _ (.message ..) => True | _ => False) ∧
      ev (Set_.min_ (evCreated st.sched.pendingm dest src msg)) dest src msg =
        stepRemoved tr)) :
    let st' := nextSt crypto addr codec st tr
    (evCreated st'.sched.pendingm dest src msg).card > 0 ∧
    Set_.min_ (evCreated st'.sched.pendingm dest src msg) =
      Set_.min_ (evCreated st.sched.pendingm dest src msg) := by
  intro st'
  obtain ⟨_, _, hkeep, hnew, _⟩ := net_step crypto (addr := addr) codec st tr h1.dir
  have hcr : ∀ e, e ∈ st.sched.pendingm → e.created ≤ st.sched.time :=
      h1.net.created
  set created := evCreated st.sched.pendingm dest src msg with hcd
  have hm := min_le created (Set_.min_ created) (Set_.min_mem created h2)
  have he : ev (Set_.min_ created) dest src msg ∈ st.sched.pendingm :=
    (evCreated_in _ _ _ _ _).mp hm.1
  have he' : ev (Set_.min_ created) dest src msg ∈ st'.sched.pendingm :=
      hkeep _ ⟨he, h3⟩
  have hin' : Set_.min_ created ∈ evCreated st'.sched.pendingm dest src msg :=
    (evCreated_in _ _ _ _ _).mpr he'
  refine ⟨Finset.card_pos.mpr ⟨_, hin'⟩, min_eq _ _ hin' ?_⟩
  intro y hy
  have hy' := (evCreated_in _ _ _ _ _).mp hy
  by_cases hold : ev y dest src msg ∈ st.sched.pendingm
  · exact (min_le created y ((evCreated_in _ _ _ _ _).mpr hold)).2
  · have := hnew _ ⟨hy', hold⟩
    have := hcr _ he
    simp only [ev] at *
    omega

theorem ev_delivered {Nonce : Type} (st : State)
    (tr : Transition Nonce) (e : EnumeratedNetwork.MessageEvent)
    (h1 : e ∈ st.sched.pendingm ∧ e.sigs = [])
    (h2 : SimpleNetwork.Fair (.messageF e) st tr) :
    ((match tr with | .local_ _ _ (.message ..) => True | _ => False) ∧
        e = stepRemoved tr) ∧
    (match tr with
     | .local_ dest _ (.message _ src msg presigs) =>
       dest = e.dest ∧ src = e.src ∧ msg = e.msg ∧ presigs.length = 0
     | _ => True) := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact (h2 h1.1).elim
  · cases l with
    | message created src msg presigs =>
      obtain ⟨hd, hc, hs, hm, hp⟩ := h2 h1.1
      have hlen : presigs.length = 0 := by
        rw [← EnumeratedNetwork.presigsMessages_spec presigs, hp, h1.2]; rfl
      refine ⟨⟨trivial, ?_⟩, hd, hs, hm, hlen⟩
      cases e
      simp only [stepRemoved] at *
      subst hd hc hs hm
      rw [hp]
    | _ => exact (h2 h1.1).elim

theorem p9_mc_ev_phase {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : State) (tr : Transition Nonce)
    (dest src : NodeID) (msg : Runtime.Message)
    (h1 : Invar crypto addr codec cparams st)
    (h2 : (evCreated st.sched.pendingm dest src msg).card > 0)
    (h3 : ¬ SimpleNetwork.Fair
      (.messageF (ev (Set_.min_ (evCreated st.sched.pendingm dest src msg)) dest
          src msg)) st tr) :
    (evCreated (nextSt crypto addr codec st tr).sched.pendingm dest src msg).card >
      0 ∧ Set_.min_
      (evCreated (nextSt crypto addr codec st tr).sched.pendingm dest src msg) =
      Set_.min_ (evCreated st.sched.pendingm dest src msg) :=
  ev_min_stable crypto (addr := addr) codec cparams st tr dest src msg h1 h2
    (fun hr => h3 (mc_fair_removed st tr _ hr))

theorem p9_mc_ev_fair_step {Nonce : Type} (st : State)
    (tr : Transition Nonce) (dest src : NodeID)
    (msg : Runtime.Message) (x : Nat)
    (h1 : ev x dest src msg ∈ st.sched.pendingm)
    (h2 : SimpleNetwork.Fair (.messageF (ev x dest src msg)) st tr) :
    ∃ ctx created s presigs, tr =
      .local_ dest ctx (.message created s msg presigs) ∧
      presigs.length = 0 := by
  have := ev_delivered st tr (ev x dest src msg) ⟨h1, rfl⟩ h2
  rcases tr with g | ⟨d, ctx, l⟩
  · exact this.1.1.elim
  · cases l with
    | message created s m p =>
      obtain ⟨-, hd, -, hm, hp⟩ := this
      subst hd hm
      exact ⟨ctx, created, s, p, rfl, hp⟩
    | _ => exact this.1.1.elim

theorem p9_mc_natNat_zero (a : Nat × Nat) (h : a.1 ≥ 1 ∨ a = (0, 1)) :
    Orders.NatNat (0, 0) a := by
  rcases h with h | rfl
  · left; exact h
  · right; exact ⟨rfl, Nat.zero_lt_one⟩

theorem gossip_deliver_fair {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : State) (tr : Transition Nonce)
    (src : NodeID) (dest : NodeID) (epoch : Nat)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (h3 : GossipActive st src dest epoch)
    (h4 : let sn := st.nodes[src]!.get!
      match tr with
      | .local_ d ctx (.message _ _ msg presigs) =>
        presigs.length = 0 ∧ d = dest ∧ msg = gossipMsg codec sn ∧
        ctx.checkEpoch sn.epoch sn.ecert () = true
      | _ => False) :
    AbstractCoreReq.FairHelper (privateCall crypto codec) crypto codec
      (.gossipF src dest epoch) (aState codec cparams st)
        (aTrans crypto addr codec cparams st tr) := by
  rcases tr with g | ⟨d, ctx, l⟩
  · exact h4.elim
  cases l with
  | timeout _ => exact h4.elim
  | interrupt => exact h4.elim
  | message created s msg presigs =>
  obtain ⟨hpl, hd, hm, hce⟩ := h4
  have : presigs = [] := List.eq_nil_of_length_eq_zero hpl
  subst this hm hd
  obtain ⟨-, -, -, hdl, hds, hse, hde⟩ := h3
  have hbase := mc_aTrans_base (addr := addr) crypto codec cparams st d ctx
    (.message created s (gossipMsg codec st.nodes[src]!.get!) [])
  have hevt : EnumeratedNetwork.transitionEvent crypto (.local_ d ctx
      (.message created s (gossipMsg codec st.nodes[src]!.get!) []) :
        Transition Nonce) =
      .message (gossipMsg codec st.nodes[src]!.get!) [] := by
    simp [EnumeratedNetwork.transitionEvent, EnumeratedNetwork.signMessages, Dafny.Seq.gen]
  have hGF : AbstractCoreReq.epochCertOf codec (gossipMsg codec st.nodes[src]!.get!) =
      some (st.nodes[src]!.get!.epoch, st.nodes[src]!.get!.ecert) := by
    unfold AbstractCoreReq.epochCertOf gossipMsg
    rw [decodes codec _ h1]
  unfold AbstractCoreReq.FairHelper
  simp only [hbase, hevt]
  intro _
  refine ⟨trivial, ?_, ?_⟩
  · simp only [AbstractCoreReq.LearnOk, hbase]
    have hpc : (privateCall crypto codec).epochcert
        (gossipMsg codec st.nodes[src]!.get!) =
        some (st.nodes[src]!.get!.epoch, st.nodes[src]!.get!.ecert) := hGF
    rw [hpc]
    have hA := (a_nodeAt codec cparams st d).2.2 ⟨hdl, hds⟩
    rw [hA]
    refine ⟨rfl, ?_, hce⟩
    show st.nodes[d]!.get!.epoch < st.nodes[src]!.get!.epoch
    rw [hse]; exact hde
  · have hpc : (privateCall crypto codec).epochcert
        (gossipMsg codec st.nodes[src]!.get!) =
        some (st.nodes[src]!.get!.epoch, st.nodes[src]!.get!.ecert) := hGF
    show ((privateCall crypto codec).epochcert
        (gossipMsg codec st.nodes[src]!.get!)).get!.1 ≥ epoch
    rw [hpc]
    exact Nat.le_of_eq hse.symm

theorem p9_mc_gossipMeasure_off
    (codec : Codec.Bytes Message)
    (st : State) (src dest : NodeID) (epoch : Nat)
    (h : ¬ GossipActive st src dest epoch) :
    gossipMeasure codec st src dest epoch = ((0, 0), .stabilizeF) := by
  simp only [gossipMeasure, h, not_false_eq_true, ↓reduceIte]

theorem p9_mc_gossipMeasure_pend
    (codec : Codec.Bytes Message)
    (st : State) (src dest : NodeID) (epoch : Nat)
    (h1 : GossipActive st src dest epoch)
    (h2 : (evCreated st.sched.pendingm dest src
        (gossipMsg codec st.nodes[src]!.get!)).card > 0) :
    gossipMeasure codec st src dest epoch =
      ((0, 1), .messageF (ev (Set_.min_ (evCreated st.sched.pendingm dest src
        (gossipMsg codec st.nodes[src]!.get!))) dest src
          (gossipMsg codec st.nodes[src]!.get!))) := by
  simp only [gossipMeasure, h1, not_true_eq_false, ↓reduceIte, h2]

theorem p9_mc_gossipMeasure_wait
    (codec : Codec.Bytes Message)
    (st : State) (src dest : NodeID) (epoch : Nat)
    (h1 : GossipActive st src dest epoch)
    (h2 : ¬ (evCreated st.sched.pendingm dest src
        (gossipMsg codec st.nodes[src]!.get!)).card > 0) :
    gossipMeasure codec st src dest epoch =
      timerMeasure st src st.nodes[src]!.get! 0 := by
  simp only [gossipMeasure, h1, not_true_eq_false, ↓reduceIte, h2]

theorem gossip_task {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : State) (tr : Transition Nonce)
    (src : NodeID) (dest : NodeID) (epoch : Nat)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (h3 : AbstractCoreReq.GossipEnabled (aState codec cparams st)
      (aTrans crypto addr codec cparams st tr) src dest epoch)
    (h4 : ¬ AbstractCoreReq.FairHelper
      (privateCall crypto codec) crypto codec
      (.gossipF src dest epoch) (aState codec cparams st)
      (aTrans crypto addr codec cparams st tr)) :
    let st' := nextSt crypto addr codec st tr
    let (amu, ctask) := gossipMeasure codec st src dest epoch
    let (amu', ctask') := gossipMeasure codec st' src dest epoch
    Orders.NatNat amu' amu ∨
      (¬ SimpleNetwork.Fair ctask st tr ∧ amu = amu' ∧ ctask = ctask') := by
  intro st'
  simp only [st']
  clear st'
  rw [AbstractCoreReq.gossipEnabled_iff] at h3
  obtain ⟨hsl, hss, hdl, hds, hse, hde, hclk, hce, hst⟩ := h3
  have hA0 := a_nodeAt codec cparams st 0
  rw [hA0.1] at hsl hdl
  have hAs := a_nodeAt codec cparams st src
  have hAd := a_nodeAt codec cparams st dest
  have hss' : st.nodes[src]!.isSome = true := by rw [← hAs.2.1 hsl]; exact hss
  have hds' : st.nodes[dest]!.isSome = true := by rw [← hAd.2.1 hdl]; exact hds
  rw [hAs.2.2 ⟨hsl, hss'⟩] at hse hclk hce
  rw [hAd.2.2 ⟨hdl, hds'⟩] at hde
  have hse' : st.nodes[src]!.get!.epoch = epoch := hse
  have hde' : st.nodes[dest]!.get!.epoch < epoch := hde
  have hinv := h2.nodes src ⟨hsl, hss'⟩
  have hsz := hinv.size
  have hGA : GossipActive st src dest epoch :=
      ⟨hst, hsl, hss', hdl, hds', hse', hde'⟩
  obtain ⟨hl', hs', hnok, hpar, htmo, hoth⟩ :=
    node_step_facts crypto (addr := addr) codec cparams st tr src h2 ⟨hsl, hss'⟩
  have hsame : GossipActive (nextSt crypto addr codec st tr) src dest epoch →
      gossipMsg codec (nextSt crypto addr codec st tr).nodes[src]!.get! =
        gossipMsg codec st.nodes[src]!.get! := by
    intro hGA'
    have hep2 : (nextSt crypto addr codec st tr).nodes[src]!.get!.epoch =
        st.nodes[src]!.get!.epoch := by rw [hGA'.2.2.2.2.2.1, hse']
    have hec : (nextSt crypto addr codec st tr).nodes[src]!.get!.ecert =
        st.nodes[src]!.get!.ecert := by
      rcases tr with g | ⟨d, ctx, l⟩
      · rw [hnok (fun h => h.1)]
      by_cases hok : d = src ∧ EnumeratedNetwork.TransitionOk st (.local_ d ctx l :
          Transition Nonce)
      · obtain ⟨hdh, hok'⟩ := hok
        cases l with
        | timeout ltime =>
          have ht := htmo ⟨hdh, hok'⟩
          dsimp only at ht
          split at ht
          · rw [ht]
          · rw [ht.1, suspect_fields]
        | interrupt => exact ((hoth ⟨⟨hdh, hok'⟩, by simp⟩).2.2 hep2).1
        | message created s msg presigs =>
          exact ((hoth ⟨⟨hdh, hok'⟩, by simp⟩).2.2 hep2).1
      · rw [hnok hok]
    simp only [gossipMsg, hep2, hec]
  have hfst : 0 + 1 ≤ (timerMeasure st src st.nodes[src]!.get! 0).1.1 :=
    CoreTimer.measure_fst st src _ 0
  by_cases hC : (evCreated st.sched.pendingm dest src
      (gossipMsg codec st.nodes[src]!.get!)).card > 0
  · have hnf : ¬ SimpleNetwork.Fair
        (.messageF (ev (Set_.min_ (evCreated st.sched.pendingm dest src
        (gossipMsg codec st.nodes[src]!.get!))) dest src
          (gossipMsg codec st.nodes[src]!.get!)))
        st tr := by
      intro hf
      obtain ⟨ctx, created, s, presigs, htr, hp⟩ :=
        p9_mc_ev_fair_step st tr _ _ _ _
          ((evCreated_in _ _ _ _ _).mp (Set_.min_mem _ hC)) hf
      subst htr
      have hb :=
        mc_aTrans_base (addr := addr) crypto codec cparams st dest ctx (.message created s
        (gossipMsg codec st.nodes[src]!.get!) presigs)
      simp only [hb] at hce
      have hce' := hce trivial
      rw [← hse'] at hce'
      exact h4
        (gossip_deliver_fair crypto (addr := addr) codec cparams st _ src dest epoch h1 h2 hGA
        ⟨hp, rfl, rfl, hce'⟩)
    obtain ⟨hC', hmin⟩ :=
        p9_mc_ev_phase crypto (addr := addr) codec cparams st tr _ _ _ h2 hC hnf
    rw [p9_mc_gossipMeasure_pend codec st src dest epoch hGA hC]
    by_cases hGA' : GossipActive (nextSt crypto addr codec st tr) src dest epoch
    · have hM := hsame hGA'
      rw [p9_mc_gossipMeasure_pend codec _ src dest epoch hGA'
          (by rw [hM]; exact hC'), hM, hmin]
      right; exact ⟨hnf, rfl, rfl⟩
    · rw [p9_mc_gossipMeasure_off codec _ src dest epoch hGA']
      left; exact p9_mc_natNat_zero _ (Or.inr rfl)
  · rw [p9_mc_gossipMeasure_wait codec st src dest epoch hGA hC]
    by_cases hGA' : GossipActive (nextSt crypto addr codec st tr) src dest epoch
    · have hM := hsame hGA'
      by_cases hC' :
          (evCreated (nextSt crypto addr codec st tr).sched.pendingm dest src
          (gossipMsg codec st.nodes[src]!.get!)).card > 0
      · rw [p9_mc_gossipMeasure_pend codec _ src dest epoch hGA'
            (by rw [hM]; exact hC')]
        revert hfst
        rcases timerMeasure st src st.nodes[src]!.get! 0 with ⟨⟨a1, a2⟩, ct⟩
        intro hfst
        left; left; simp only at hfst ⊢; omega
      · rw [p9_mc_gossipMeasure_wait codec _ src dest epoch hGA'
            (by rw [hM]; exact hC')]
        have hnidle : ∀ c, ¬ Idle st.nodes[src]!.get! c := by
          intro c hi
          have : st.nodes[src]!.get!.held.size > 0 :=
            (KeyMap.size_pos_iff_toMap _).2 hclk
          have haw : st.nodes[src]!.get!.awake = true := by
            cases haw : st.nodes[src]!.get!.awake
            · have h0 := congrArg (fun n => n.held.size) (hinv.asleep haw)
              simp only [CoreReqImplementation.init] at h0
              rw [h0] at this
              exact absurd this (by decide)
            · rfl
          unfold Idle CoreReqImplementation.idle at hi
          simp only [haw, Bool.not_true, Bool.false_or, Bool.and_eq_true,
            beq_iff_eq] at hi
          exact absurd hi.1.1 (Nat.pos_iff_ne_zero.1 this)
        refine timer_step crypto (addr := addr) codec cparams st tr src 0 h2 ⟨hsl, hss'⟩
            ⟨hl', hs', hpar, ?_⟩
        rcases tr with g | ⟨d, ctx, l⟩
        · rw [hnok (fun h => h.1)]; exact ⟨rfl, trivial⟩
        by_cases hok : d = src ∧ EnumeratedNetwork.TransitionOk st (.local_ d ctx l :
            Transition Nonce)
        · obtain ⟨hdh, hok'⟩ := hok
          subst d
          cases l with
          | timeout ltime =>
            have ht := htmo ⟨rfl, hok'⟩
            dsimp only at ht
            simp only [hnidle ctx, ↓reduceIte] at ht
            obtain ⟨hn', hpendT⟩ := ht
            generalize hT : (if ltime > st.nodes[src]!.get!.time then ltime
              else st.nodes[src]!.get!.time) = T at hn' hpendT
            have hndue : ¬ st.nodes[src]!.get!.sent +
                st.nodes[src]!.get!.params.duration < T := by
              intro hdue
              apply hC'
              apply Finset.card_pos.mpr
              refine ⟨st.sched.time, (evCreated_in _ _ _ _ _).mpr ?_⟩
              have hin : Tx.mk dest
                  (gossipMsg codec st.nodes[src]!.get!) [] ∈
                  timeoutTxs codec st.nodes[src]!.get! ctx T := by
                unfold timeoutTxs
                simp only [Finset.mem_union]
                left
                rw [ite_eq_left ⟨hdue, by rw [hse']; omega,
                  (KeyMap.size_pos_iff_toMap _).2 hclk⟩]
                simp only [gossipTxs, allTxs, Dafny.Set.mem_ofFn]
                exact ⟨dest, by rw [hsz]; exact hdl, rfl⟩
              exact hpendT hst _ hin
            refine
                ⟨by rw [hn']; simp only [ite_eq_right hndue],
                     fun ⟨_, hle, _⟩ => ?_⟩
            rw [← hT] at hndue
            unfold Time at *
            split_ifs at hndue <;> omega
          | interrupt => exact ⟨(hoth ⟨⟨rfl, hok'⟩, by simp⟩).1, trivial⟩
          | message created s msg presigs =>
            exact ⟨(hoth ⟨⟨rfl, hok'⟩, by simp⟩).1, trivial⟩
        · rw [hnok hok]
          refine ⟨rfl, ?_⟩
          cases l with
          | timeout ltime =>
            rintro ⟨rfl, hle, _⟩
            exact absurd ⟨rfl, hsl, hss', hle⟩ hok
          | _ => trivial
    · rw [p9_mc_gossipMeasure_off codec _ src dest epoch hGA']
      revert hfst
      rcases timerMeasure st src st.nodes[src]!.get! 0 with ⟨⟨a1, a2⟩, ct⟩
      intro hfst
      left; left; simp only at hfst ⊢; omega

end CoreReqRemoveNetwork
