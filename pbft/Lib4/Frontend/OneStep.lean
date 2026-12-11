import Lib4.Frontend.Query

open Runtime (NodeID Time Event)
open ProtocolDefinitions (ViewProof Counter)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace FrontendRemoveNetwork

theorem net_stepK {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (st : FrontendNetwork.State) (tr : FrontendNetwork.Transition Nonce)
    (hD : NodesAtDir crypto addr st) :
    let st' := nextSt crypto addr codec st tr
    (st.sched.stable = true → st'.sched.stable = true) ∧
    st'.sched.time =
      (if tr = .global .tick ∧ EnumeratedNetwork.TickOk st.sched st.nodes.length then st.sched.time + 1
       else st.sched.time) ∧
    (∀ e, e ∈ st.sched.pendingm ∧
        ¬ ((match tr with | .local_ _ _ (.message ..) => True | _ => False) ∧
            e = removed tr) →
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
  have hN := net_step crypto (addr := addr) codec st tr hD
  have hP := (pending_step crypto (addr := addr) codec st tr hD).2.1
  exact ⟨hN.1, hN.2.1, hP, hN.2.2.1, hN.2.2.2.1, hN.2.2.2.2⟩

theorem submitFinal_allot (n : FrontendImplementation.Node) (e b : Nat)
    (h : n.submitted < submitFinal n e b) : submitFinal n e b ≤
      e + n.params.allotment := by
  revert h
  simp only [submitFinal]
  split_ifs <;> fomega

theorem ownTx_event (codec : Codec.Bytes FrontendAPI.Message)
    (issued : Dafny.Map FrontendAPI.Counter Runtime.Message)
    (src : NodeID) (c d time : Nat) :
    ({ created := time, dest := (ownTx codec issued src c d).dest, src := src,
       msg := (ownTx codec issued src c d).msg, sigs :=
         (ownTx codec issued src c d).sigs } :
      EnumeratedNetwork.MessageEvent) = reqEvent codec (issuedAt issued c) src c d time :=
  rfl

theorem other_sends {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes FrontendAPI.Message)
    (st : FrontendNetwork.State) (dest : Nat) (ctx : FrontendAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hlt : ∀ t, l ≠ .timeout t)
    (hNI : NodeInvar st st.nodes[dest]!.get! dest) :
    let n := st.nodes[dest]!.get!
    let h := stepOwn crypto codec st (.local_ dest ctx l)
    (h.1.submitted = n.submitted → h.1.time = n.time ∧ h.1.sent = n.sent) ∧
    (n.submitted < h.1.submitted →
      h.1.submitted ≤ stepE crypto codec st (.local_ dest ctx l) + n.params.allotment) ∧
    (∀ c, n.submitted ≤ c → n.low ≤ c → c < h.1.submitted →
      FrontendImplementation.primary n < st.nodes.length →
      ownTx codec h.1.issued dest c (FrontendImplementation.primary n) ∈ h.2) ∧
    (h.1.sent = n.sent ∨
      stepE crypto codec st (.local_ dest ctx l) = n.submitted) := by
  intro n h
  obtain ⟨hsz, hid, -, -, hdom, hsubn, -, -, -⟩ := hNI
  have hsys := stepInput_netSys crypto st (.local_ dest ctx l)
  have hev : ∀ t, (stepInput crypto st (.local_ dest ctx l)).evt ≠
      .timeout t := by
    intro t ht
    cases l with
    | timeout t' => exact hlt t' rfl
    | _ => cases ht
  have hH := handle_other codec n (stepInput crypto st (.local_ dest ctx l))
    hsys rfl hev (stepE crypto codec st (.local_ dest ctx l))
  have hshape : h = FrontendImplementation.ownStep codec n
      (stepInput crypto st (.local_ dest ctx l))
      (stepE crypto codec st (.local_ dest ctx l)) := rfl
  have hctx : (stepInput crypto st (.local_ dest ctx l)).ctx = ctx := rfl
  rw [hctx] at hH
  rw [hshape, hH]
  obtain ⟨f1, f2, f3, f4, f5, f6, -, f8⟩ := issueStep_fields n ctx
    (stepInput crypto st (.local_ dest ctx l)).evt
  have hdom1 := f8 hdom
  generalize issued1 n ctx (stepInput crypto st (.local_ dest ctx l)).evt = n1 at *
  have hsub1 : n1.submitted ≤ n1.nextCounter := by
    rw [f4]; exact Nat.le_trans hsubn f6
  have hfin := submitFinal_le n1 (stepE crypto codec st (.local_ dest ctx l)) (budget1 n1) hsub1
  have hall := submitFinal_allot n1 (stepE crypto codec st (.local_ dest ctx l)) (budget1 n1)
  generalize submitFinal n1 (stepE crypto codec st (.local_ dest ctx l)) (budget1 n1) = fin at *
  have hS : ∀ x : FrontendImplementation.Node × TxBuf,
      x = (if fin > n1.submitted then
        FrontendImplementation.prune
          { n1 with submitted := fin,
                    time := (if (stepInput crypto st (.local_ dest ctx l)).sys.clock ()
                      > n1.time then (stepInput crypto st (.local_ dest ctx l)).sys.clock ()
                      else n1.time),
                    sent := if stepE crypto codec st (.local_ dest ctx l) ==
                        n1.submitted then
                      (if (stepInput crypto st (.local_ dest ctx l)).sys.clock ()
                        > n1.time then (stepInput crypto st (.local_ dest ctx l)).sys.clock ()
                        else n1.time) else n1.sent }
            (stepE crypto codec st (.local_ dest ctx l))
      else FrontendImplementation.prune { n1 with submitted := fin }
        (stepE crypto codec st (.local_ dest ctx l)),
        routed (below st.nodes.length)
          (ownTxsTo codec n1.live n1.params.id n1.submitted fin
            (FrontendImplementation.primary n))) →
      x.1.submitted = fin ∧ x.1.issued = n1.issued ∧
      (¬ fin > n1.submitted → x.1.time = n1.time ∧ x.1.sent = n1.sent) ∧
      (x.1.sent = n1.sent ∨
        stepE crypto codec st (.local_ dest ctx l) = n1.submitted) := by
    intro x hx
    rw [hx]
    by_cases hf : fin > n1.submitted
    · rw [ite_eq_left hf]
      refine ⟨rfl, rfl, fun h => absurd hf h, ?_⟩
      by_cases hq : stepE crypto codec st (.local_ dest ctx l) = n1.submitted
      · exact Or.inr hq
      · left
        show (if stepE crypto codec st (.local_ dest ctx l) == n1.submitted
          then _ else n1.sent) = n1.sent
        rw [ite_eq_right (by simpa only [beq_iff_eq] using hq)]
    · rw [ite_eq_right hf]
      exact ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩, Or.inl rfl⟩
  obtain ⟨g1, g2, g3, g4⟩ := hS _ rfl
  refine ⟨fun he => ?_, fun hlt' => ?_, fun c hc1 hc2 hc3 hd => ?_,
    by rcases g4 with g4 | g4
       · exact Or.inl (by rw [g4, f3])
       · exact Or.inr (by rw [g4, f4])⟩
  · rw [g1] at he
    have hnf : ¬ fin > n1.submitted := by rw [he, f4]; exact lt_irrefl _
    rw [← f2, ← f3]
    exact g3 hnf
  · rw [g1] at hlt' ⊢
    rw [← f1]
    exact hall (by rw [f4]; exact hlt')
  · rw [g1] at hc3
    rw [g2]
    have hc : c ∈ n1.issued := (hdom1 c).2 (Nat.lt_of_lt_of_le hc3 hfin)
    apply hroute_mem _ _ _ _ hd
    have hm := hownTo_mem codec n1 _ _ c (FrontendImplementation.primary n)
      (f4 ▸ hc1) (f5 ▸ hc2) hc3 hc
    simpa only [show n1.params.id = dest from f1 ▸ hid] using hm

theorem replyNode_stepOwn_notified {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes FrontendAPI.Message)
    (st : FrontendNetwork.State) (dest : Nat) (ctx : FrontendAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) :
    (FrontendImplementation.replyNode codec st.nodes[dest]!.get!
        (stepOwn crypto codec st (.local_ dest ctx l)).1
        (stepInput crypto st (.local_ dest ctx l))).notified =
      stepE crypto codec st (.local_ dest ctx l) := by
  have hk : (stepOwn crypto codec st (.local_ dest ctx l)).1.notified =
      st.nodes[dest]!.get!.notified :=
    (ownStep_keeps codec st.nodes[dest]!.get!
      (stepInput crypto st (.local_ dest ctx l))
      (stepE crypto codec st (.local_ dest ctx l))).1
  unfold FrontendImplementation.replyNode FrontendImplementation.replyNodeCol
  simp only [stepE, FrontendImplementation.notifiedOf]
  by_cases hs : FrontendImplementation.skipsReplies st.nodes[dest]!.get!
      (stepInput crypto st (.local_ dest ctx l)) = true
  · simp only [hs, ↓reduceIte]
    exact hk
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]

theorem timeout_sends {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes FrontendAPI.Message)
    (st : FrontendNetwork.State) (dest : Nat) (ctx : FrontendAPI.Context)
    (t : Time) (hNI : NodeInvar st st.nodes[dest]!.get! dest)
    (hs0 : st.nodes[dest]!.get!.submitted > 0) :
    let n := st.nodes[dest]!.get!
    let h := stepOwn crypto codec st (.local_ dest ctx (.timeout t))
    let time := if t > n.time then t else n.time
    h.1 = { n with time := time,
                   sent := if n.sent + n.params.duration < time then time
                     else n.sent } ∧
    (n.sent + n.params.duration < time → ∀ c d, n.notified ≤ c →
      n.low ≤ c → c < n.submitted → d < st.nodes.length →
      d ∈ n.params.replicas →
      ownTx codec n.issued dest c d ∈ h.2) := by
  intro n h time
  obtain ⟨-, hid, -, -, hdom, hsubn, -, -, -⟩ := hNI
  have hsys := stepInput_netSys crypto st (.local_ dest ctx (.timeout t))
  have hT := handle_timeout codec n
    (stepInput crypto st (.local_ dest ctx (.timeout t))) hsys rfl t rfl n.notified
  have hshape : h = FrontendImplementation.ownStep codec n
      (stepInput crypto st (.local_ dest ctx (.timeout t))) n.notified := rfl
  have hni : ¬ FrontendImplementation.idle n = true := by
    simp only [FrontendImplementation.idle, beq_iff_eq]
    exact Nat.pos_iff_ne_zero.1 hs0
  rw [ite_eq_right hni] at hT
  rw [hshape, hT]
  refine ⟨?_, fun hdue c d he hlo hsub hd hdr => ?_⟩
  · simp only [decide_eq_true_eq]
    rfl
  · have hcond : (decide (n.sent + n.params.duration < time) &&
        decide (n.notified < n.submitted)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hdue, Nat.lt_of_le_of_lt he hsub⟩
    dsimp only
    rw [ite_eq_left hcond]
    have hc : c ∈ n.issued := (hdom c).2 (Nat.lt_of_lt_of_le hsub hsubn)
    apply hroute_mem _ _ _ _ hd
    rw [← hid]
    apply hown_mem _ _ _ _ _ _ he hlo _ hc hdr
    rw [Nat.add_sub_cancel' (Nat.le_trans he (Nat.le_of_lt hsub))]
    exact hsub

theorem not_ok_frame {Nonce : Type} (st : FrontendNetwork.State)
    (tr : FrontendNetwork.Transition Nonce) (src : NodeID)
    (hok : ¬ ((match tr with | .local_ dest _ _ => dest = src | .global _ => False) ∧
      EnumeratedNetwork.TransitionOk st tr)) :
    ¬ (match (generalizing := false) tr with
        | .local_ dest _ _ => EnumeratedNetwork.TransitionOk st tr ∧ src = dest
        | .global _ => False) := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact fun h => h
  · rintro ⟨htok, hdi⟩
    exact hok ⟨hdi.symm, htok⟩

theorem src_step {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (tr : FrontendNetwork.Transition Nonce)
    (src : NodeID) (h1 : Invar crypto addr codec cparams st)
    (h2 : src < st.nodes.length ∧ st.nodes[src]!.isSome = true) :
    let st' := nextSt crypto addr codec st tr
    let n := st.nodes[src]!.get!
    let ok :=
      (match tr with | .local_ dest _ _ => dest = src | .global _ => False) ∧
      EnumeratedNetwork.TransitionOk st tr
    src < st'.nodes.length ∧ st'.nodes[src]!.isSome = true ∧
    (let n' := st'.nodes[src]!.get!
     n'.params = n.params ∧
     n'.submitted ≥ n.submitted ∧
     (∀ c, c ∈ n.issued → c ∈ n'.issued ∧ n'.issued.get! c = n.issued.get! c) ∧
     (¬ ok → n' = n) ∧
     (match tr with
      | .local_ _ _ l =>
        ok ∧ ¬ (match l with | .timeout _ => True | _ => False) →
          if n'.submitted = n.submitted then
            n'.time = n.time ∧ n'.sent = n.sent
          else
            n'.submitted ≤ stepE crypto codec st tr + n.params.allotment ∧
            (st.sched.stable = true → ∀ c : Nat,
              n.submitted ≤ c ∧ n.low ≤ c ∧ c < n'.submitted ∧
                FrontendImplementation.primary n < st.nodes.length →
                reqEvent codec (issuedAt n'.issued c) src c
                  (FrontendImplementation.primary n) st.sched.time ∈
                  st'.sched.pendingm) ∧
            (n'.sent = n.sent ∨ n'.notified = n.submitted)
      | .global _ => True) ∧
     (match tr with
      | .local_ _ _ (.timeout ltime) =>
        ok ∧ n.submitted > 0 →
          let time := if ltime > n.time then ltime else n.time
          let expected := n.notified
          n'.time = time ∧
          (if n.sent + n.params.duration < time then
            n'.sent = time ∧
            (expected < n.submitted ∧ st.sched.stable = true → ∀ c d : Nat,
              expected ≤ c ∧ n.low ≤ c ∧ c < n.submitted ∧ d < st.nodes.length ∧
                d ∈ n.params.replicas →
                reqEvent codec (issuedAt n.issued c) src c d st.sched.time ∈
                  st'.sched.pendingm)
          else
            n'.sent = n.sent)
      | _ => True)) := by
  intro st' n ok
  have hI := invar_next crypto (addr := addr) codec cparams st tr h1
  simp only at hI
  obtain ⟨-, hlen, hsome, -, -, -, -⟩ := hI
  have hsome' : st'.nodes[src]!.isSome = true := by
    show (nextSt crypto addr codec st tr).nodes[src]!.isSome = true
    rw [hsome src h2.1]; exact h2.2
  refine ⟨?_, hsome', ?_⟩
  · show src < (nextSt crypto addr codec st tr).nodes.length
    rw [hlen]; exact h2.1
  by_cases hok : ok
  · rcases tr with g | ⟨dest, ctx, l⟩
    · exact hok.1.elim
    obtain ⟨hdi, htok⟩ := hok
    simp only at hdi
    subst hdi
    have hn' : st'.nodes[dest]!.get! =
        (stepHandle crypto codec st (.local_ dest ctx l)).1 :=
      ((step_view crypto (addr := addr) codec st (.local_ dest ctx l) h1.2.2.2.1).2.2.2 htok).1
    have hNI := h1.1 dest h2
    have hSN := stepNode crypto codec st dest ctx l hNI
    simp only [stepHandle_eq, replyNode_params, replyNode_submitted,
      replyNode_issued, replyNode_time, replyNode_low,
      replyNode_nextCounter] at hSN hn'
    obtain ⟨s1, s2, s3, s4, -, s6, -, -, -, -, -⟩ := hSN
    have hPS := (pending_step crypto (addr := addr) codec st (.local_ dest ctx l)
      h1.2.2.2.1).2.2.2.2.2.1
    simp only at hPS
    dsimp only
    rw [hn']
    have hdomn := hNI.2.2.2.2.1
    simp only [replyNode_params, replyNode_submitted, replyNode_issued,
      replyNode_time, replyNode_sent]
    refine ⟨s1, s6, fun c hc => ?_, fun h => absurd ⟨rfl, htok⟩ h, ?_, ?_⟩
    · have hcn : c < n.nextCounter := (hdomn c).1 hc
      have hc' : c ∈ (stepOwn crypto codec st (.local_ dest ctx l)).1.issued :=
        (s4 c).2 (Nat.lt_of_lt_of_le hcn s2)
      have he := s3 c hcn
      have hc0 : c ∈ st.nodes[dest]!.get!.issued := hc
      simp only [issuedAt, hc0, hc', ↓reduceIte] at he
      exact ⟨hc', he⟩
    · rintro ⟨-, hnt⟩
      have hlt : ∀ t, l ≠ .timeout t := by
        intro t ht; subst ht; exact hnt trivial
      obtain ⟨o1, o2, o3, o4⟩ := other_sends crypto codec st dest ctx l hlt hNI
      split
      · next he => exact o1 he
      · next hne =>
        have hlt' : n.submitted <
            (stepOwn crypto codec st (.local_ dest ctx l)).1.submitted :=
          Nat.lt_of_le_of_ne s6 (Ne.symm hne)
        refine ⟨o2 hlt', fun hst c ⟨hc1, hc2, hc3, hd⟩ => ?_, ?_⟩
        swap
        · rcases o4 with o4 | o4
          · exact Or.inl o4
          · exact Or.inr ((replyNode_stepOwn_notified crypto codec st dest ctx
              l).trans o4)
        have := hPS ⟨htok, hst⟩ _ ((stepHandle_txs crypto codec st dest ctx l _).2
          (Or.inl (o3 c hc1 hc2 hc3 hd)))
        rwa [ownTx_event] at this
    · cases l with
      | timeout t =>
        rintro ⟨-, hs0⟩
        obtain ⟨o1, o2⟩ := timeout_sends crypto codec st dest ctx t hNI hs0
        rw [o1]
        dsimp only
        refine ⟨rfl, ?_⟩
        by_cases hdue : st.nodes[dest]!.get!.sent +
            st.nodes[dest]!.get!.params.duration <
            (if t > st.nodes[dest]!.get!.time then t else st.nodes[dest]!.get!.time)
        · rw [ite_eq_left hdue, ite_eq_left hdue]
          refine ⟨rfl, fun hh c d hcs => ?_⟩
          obtain ⟨hc1, hc2, hc3, hd, hdr⟩ := hcs
          have := hPS ⟨htok, hh.2⟩ _
            ((stepHandle_txs crypto codec st dest ctx (.timeout t) _).2
              (Or.inl (o2 hdue c d hc1 hc2 hc3 hd hdr)))
          rwa [ownTx_event] at this
        · rw [ite_eq_right hdue, ite_eq_right hdue]
      | _ => trivial
  · have hframe := not_ok_frame st tr src hok
    have hfr := (step_frame crypto (addr := addr) codec st tr src h2 hframe h1.2.2.2.1).1
    have hn' : st'.nodes[src]!.get! = n := by
      show (nextSt crypto addr codec st tr).nodes[src]!.get! = _
      rw [hfr]
    dsimp only
    rw [hn']
    refine ⟨rfl, le_refl _, fun c hc => ⟨hc, rfl⟩, fun _ => rfl, ?_, ?_⟩
    · rcases tr with g | ⟨dest, ctx, l⟩
      · trivial
      · exact fun h => absurd h.1 hok
    · rcases tr with g | ⟨dest, ctx, l⟩
      · trivial
      · cases l with
        | timeout t => exact fun h => absurd h.1 hok
        | _ => trivial

end FrontendRemoveNetwork
