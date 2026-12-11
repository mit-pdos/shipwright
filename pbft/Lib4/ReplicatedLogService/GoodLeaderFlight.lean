import Lib4.ReplicatedLogService.GoodLeader

open Runtime (NodeID Event)
open ProtocolDefinitions (SeqNum ViewValue ViewProof Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical
open CoreStep

namespace ReplicatedLogServiceRestriction

theorem p1_ctxOk {M P1 P2 P4 Nonce : Type} {wf : Runtime.Message → Bool}
    {pcall0 : PrePrivateCall M P1 P2 P4} {cparams : List (Option Parameters3)}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (Message M)}
    {st : State P1 P2 P4} {tr : Transition P1 P2 P4 Nonce} {qy : Option Query}
    {src : NodeID} {cnt : Counter} {at_ : NodeID}
    (h : P1Ctx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False) :
    CtxOk st (stepCtx (M := M) tr) :=
  ctxOk_of_contextStep wf codec st tr _ h1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem p1_incoming {M P1 P2 P4 Nonce : Type} {wf : Runtime.Message → Bool}
    {pcall0 : PrePrivateCall M P1 P2 P4} {cparams : List (Option Parameters3)}
    {crypto : Cryptosystem Nonce} {codec : Codec.Bytes (Message M)}
    {st : State P1 P2 P4} {tr : Transition P1 P2 P4 Nonce} {qy : Option Query}
    {src : NodeID} {cnt : Counter} {at_ : NodeID}
    (h : P1Ctx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (h1 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False) :
    match tr.base with
    | .local_ _ ctx l =>
      (match l with
       | .message _ _ _ _ => ctx.incoming () = none
       | _ => True)
    | .global _ => True :=
  incoming_of_contextStep wf codec st tr _ h1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem gl_first_prop_cons (node : AbstractCoreReq.Node)
    (e : CoreAPI.ExpectedQ) (i : Nat) (h : i < node.arrivals.length) :
    (AbstractCoreReq.proposables node e i).head? =
      if node.arrivals[i]! ∈ node.held ∧ node.arrivals[i]! ∉ node.inflight ∧
          (node.arrivals[i]!).2 = e (node.arrivals[i]!).1 then
        some ((node.held.get! node.arrivals[i]!).1,
          (node.held.get! node.arrivals[i]!).2, node.arrivals[i]!)
      else (AbstractCoreReq.proposables node e (i + 1)).head? := by
  rw [AbstractCoreReq.proposables, dite_eq_right_of_eq_false
      (eq_false (by omega))]
  rw [getElem!_pos node.arrivals i h]
  by_cases hk : node.arrivals[i] ∈ node.held ∧
          node.arrivals[i] ∉ node.inflight ∧
          (node.arrivals[i]).2 = e (node.arrivals[i]).1
  · have := Dafny.Map.get_eq_get? _ _ hk.1
    simp only [hk, not_false_eq_true, and_self, ↓reduceDIte, ↓reduceIte,
      Dafny.Map.get!, this, Option.get!_some, List.head?_cons]
  · simp only [hk, ↓reduceDIte, ↓reduceIte]

theorem firstProposable_fresh (node : AbstractCoreReq.Node)
    (e : CoreAPI.ExpectedQ) (i : Nat) :
    let r := (AbstractCoreReq.proposables node e i).head?
    r.isSome = true → r.get!.2.2 ∉ node.inflight ∧
      r.get!.2.2.2 = e r.get!.2.2.1 := by
  intro r hr
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hr
  simp only [r] at hx ⊢
  rw [hx, Option.get!_some]
  exact (proposables_mem node e i x (List.mem_of_mem_head? hx)).2.2

theorem admitting_some (params : AbstractCoreReq.Parameters) (node : AbstractCoreReq.Node)
    (size : NodeID) (expected : CoreAPI.ExpectedQ) (wf : Runtime.Message → Bool)
    (oc : Option CoreAPI.Candidate)
    (r : ProtocolDefinitions.Value × ViewProof × CoreAPI.Key)
    (h : AbstractCoreReq.admitting params node size expected wf oc = some r) :
    ∃ c, oc = some c ∧ AbstractCoreReq.AdmitOk params node size expected wf oc ∧
      c.key.2 = expected c.key.1 ∧ r = (c.val, c.proof, c.key) := by
  unfold AbstractCoreReq.admitting at h
  split_ifs at h with hok
  rcases oc with _ | c
  · cases h
  · simp only at h
    split_ifs at h with hx
    simp only [Option.some.injEq] at h
    exact ⟨c, rfl, hok, hx, h.symm⟩

theorem offer_offered {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (ctx : ReplicatedLogServiceAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (abs : ExtraTransition P1 P2 P4)
    (q : Query) (l' : EnumeratedNetwork.LocalTransition Nonce)
    (h1 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h5 : ¬ (match l with | .timeout _ => True | _ => False))
    (h3 : ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st id
          (EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l)) q)
    (hinc : match (generalizing := false) l with
      | .message _ _ _ _ => ctx.incoming () = none
      | _ => True)
    (hT : crTr wf crypto codec (⟨.local_ id ctx l, abs⟩ : Transition P1 P2 P4 Nonce) q =
      ⟨.local_ id (ReplicatedLogServiceImplementation.contextJ wf codec
        (EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l)) q ctx).first.second.second
        l', abs.first.second.second⟩) :
    ReplicatedLogServiceImplementation.offer (mqy q) ctx =
      AbstractCoreReq.offered (cpc pcall0 codec)
        (ReplicatedLogServiceImplementation.contextJ wf codec
          (EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l)) q ctx).first.second.second
        (EnumeratedNetwork.transitionEvent crypto (.local_ id
          (ReplicatedLogServiceImplementation.contextJ wf codec
            (EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l)) q ctx).first.second.second
          l')) := by
  have hQ := (query_leaf_parts wf pcall0 crypto codec st id _ q h3 h1).2
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, hRD, -⟩, hrel, -⟩ := hQ
  simp only [crTr, tr2Of_eq] at hT
  injection hT with hT; injection hT with _ _ hl
  subst hl
  unfold ReplicatedLogServiceImplementation.offer
  cases l with
  | timeout t => exact absurd trivial h5
  | interrupt =>
    simp only [EnumeratedNetwork.transitionEvent] at hRD
    rw [coreLabel_interrupt, relabel_interrupt]
    simp only [EnumeratedNetwork.transitionEvent, AbstractCoreReq.offered, mqy_relayed, hRD]
    have hI : (ReplicatedLogServiceImplementation.contextJ wf codec Event.interrupt q
        ctx).first.second.second.incoming () = ctx.incoming () := rfl
    rw [hI]; cases ctx.incoming () <;> rfl
  | message c sr msg ps =>
    simp only [EnumeratedNetwork.transitionEvent] at hRD
    dsimp only at hinc
    have hCI : (ReplicatedLogServiceImplementation.contextJ wf codec
        (EnumeratedNetwork.transitionEvent crypto (.local_ id ctx (.message c sr msg ps))) q
          ctx).first.second.second.incoming () = none := by
      simp only [ReplicatedLogServiceImplementation.contextJ, ReplicatedLogServiceImplementation.ctxFn,
        ReplicatedLogServiceImplementation.crCtx]
      generalize ReplicatedLogServiceImplementation.coreEvent _ _ = ev
      cases ev <;> first | rfl | exact hinc
    simp only [hinc, mqy_relayed, hRD, hrel]
    by_cases hcl : ∃ x, (coreCodec codec).dec msg = some (JoinProgram2Sum.U2.client x)
    · have hmc : IsMCMsg codec msg := by
        by_contra hn
        obtain ⟨x, hx⟩ := hcl
        rw [coreCodec_is, ite_eq_right_of_eq_false _ _ (eq_false hn)] at hx; cases hx
      rw [coreLabel_keep _ _ _ _ _ hmc, relabel_keep _ _ hcl]
      simp only [EnumeratedNetwork.transitionEvent, AbstractCoreReq.offered, hrel]
      rfl
    · have hr : AbstractCoreReq.relayOf (AbstractProtocol2Sum.codec2 (coreCodec codec)) msg =
          none := by
        simp only [AbstractCoreReq.relayOf, AbstractProtocol2Sum.codec2, AbstractProtocol2Sum.decode2,
          SumCodec2.decode2]
        rcases h : (coreCodec codec).dec msg with _ | (_ | x)
        all_goals simp
        exact absurd ⟨x, h⟩ hcl
      rcases coreLabel_message codec c sr msg ps with h | h <;> rw [h] <;> dsimp only <;>
        simp only [relabel_drop _ _ _ _ _ hcl, relabel_interrupt,
          EnumeratedNetwork.transitionEvent, AbstractCoreReq.offered, hr] <;> exact hCI.symm

theorem held_not_run {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (id : NodeID) (ctx : ReplicatedLogServiceAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (abs : ExtraTransition P1 P2 P4)
    (q : Query)
    (h1 : id < st.nodes.length ∧ st.nodes[id]!.isSome = true)
    (h5 : ¬ (match l with | .timeout _ => True | _ => False))
    (h3 : ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
          crypto codec pcall0) st id
          (EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l)) q)
    (k : CoreAPI.Key)
    (hk : k.2 = stepExpected wf codec (EnumeratedNetwork.transitionEvent crypto
      (.local_ id ctx l)) q ctx.checkRequest k.1)
    (hci : CoreInvar codec st := by core_invar) :
    k ∉ (cCtx wf crypto codec ⟨.local_ id ctx l, abs⟩ q).first.second.executed := by
  have hLQ := (query_parts wf pcall0 cparams crypto codec st id _ q h3 h1).2.2.2.2.2.2.2.1
  have hC3 := cCtx_shape3 wf crypto codec ⟨.local_ id ctx l, abs⟩ q trivial
  dsimp only at hC3
  intro hin
  rw [hC3.2.1] at hin
  unfold stepExpected at hk
  cases l with
  | timeout t => exact absurd trivial h5
  | interrupt => simp [EnumeratedNetwork.transitionEvent] at hin
  | message c sr msg ps =>
    simp only [EnumeratedNetwork.transitionEvent, ↓reduceIte] at hin
    simp only [EnumeratedNetwork.transitionEvent,
      ReplicatedLogServiceImplementation.expected, ↓reduceIte] at hk
    rw [hLQ.2.1] at hin
    leaf_norm at *; rw [hLQ.2.2.2.1] at hk
    simp only [ExecutionLedger.step, ExecutionLedger.run, ↓reduceIte] at hin hk
    have hA := executed_above wf _ id _ _ _ _ hin
    exact absurd hk (Nat.ne_of_lt hA)

theorem stepHeld_kept {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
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
    (h4 : LiveInvar pcall0 codec st)
    (h5 : match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False)
    (h6 : match tr.base, qy with
      | .local_ _ ctx _, some q =>
          (stepHeld wf codec (EnumeratedNetwork.transitionEvent crypto tr.base)
          q ctx).isSome = true
      | _, _ => False)
    (hinc : match tr.base with
      | .local_ _ ctx l =>
        (match l with
         | .message _ _ _ _ => ctx.incoming () = none
         | _ => True)
      | .global _ => True)
    (hci : CoreInvar codec st := by core_invar) :
    match tr.base, qy with
    | .local_ id ctx _, some q =>
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      let evt := EnumeratedNetwork.transitionEvent crypto tr.base
      let mn := st.nodes[id]!.get!.first.second.second
      let held := stepHeld wf codec evt q ctx
      let e := stepExpected wf codec evt q ctx.checkRequest
      let n4 := LeafStep.crNode4 (cpc pcall0 codec) crypto (crSt st)
        (crTr wf crypto codec tr q) mn
      st'.nodes.length = st.nodes.length ∧ st'.nodes[id]!.isSome = true ∧
      held.get!.2.2 ∈ n4.held ∧
      n4.held.get! held.get!.2.2 = (held.get!.1, held.get!.2.1) ∧
      held.get!.2.2.2 = e held.get!.2.2.1 ∧
      (held.get!.2.2 ∈ mn.held → mn.held.get! held.get!.2.2 =
          (held.get!.1, held.get!.2.1)) ∧
      (held.get!.2.2 ∉ mn.held ↔
        (q.first.second.second.heldBatch e).head?.isNone = true) ∧
      ((q.first.second.second.heldBatch e).head?.isSome = true →
        held.get!.2.2 ∈ mn.held ∧ held.get!.2.2 ∉ mn.inflight)
    | _, _ => True := by
  rcases tr with ⟨base, abs⟩
  rcases base with g | ⟨id, ctx, l⟩
  · exact h1.elim
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp h2
  dsimp only at h1 h3 h5 h6 hinc ⊢
  obtain ⟨-, -, -, -, -, -, -, -, hHR, -, -, hADM, -⟩ :=
    (query_parts wf pcall0 cparams crypto codec st id _ q h3 h1).2.2.2.2.2.2.1
  have hLI := liveInvar_at pcall0 codec st id h4 h1
  obtain ⟨hlen, hsome, -⟩ :=
    stepViewsL_at wf pcall0 cparams crypto codec st ⟨.local_ id ctx l, abs⟩ (some q) h1 rfl
  refine ⟨hlen, (hsome id h1.1).trans h1.2, ?_⟩
  obtain ⟨l', hT, hl'⟩ := crTr_local wf crypto codec id ctx l abs q h5
  have hOF := offer_offered wf pcall0 crypto codec st id ctx l abs q l' h1 h5 h3 hinc hT
  rw [hT]
  set CC := (ReplicatedLogServiceImplementation.contextJ wf codec
    (EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l)) q ctx).first.second.second
    with hCC
  have hAlloc : LeafStep.AllocOk st.nodes[id]!.get!.first.second.second
      (crSt st).extra.params.issuers (crSt st).extra.params.allotment := hLI.1
  obtain ⟨hL3a, hL3b, hL3c⟩ := LeafStep.crNode2_live (crSt st) id CC l'
    abs.first.second.second _ _ _ hAlloc
  obtain ⟨-, hL4b, hL4c, hL4d⟩ := LeafStep.crNode4_live (cpc pcall0 codec) crypto
    (crSt st) id CC l' abs.first.second.second _ hL3a
  have hX : CC.executed =
      (cCtx wf crypto codec ⟨.local_ id ctx l, abs⟩ q).first.second.executed := rfl
  rw [hX] at hL3b hL3c
  have hCe := (cCtx_shape_fe wf crypto codec ⟨.local_ id ctx l, abs⟩ q trivial).2.2
  dsimp only at hCe
  rw [stepCheck_local] at hCe
  generalize hE : stepExpected wf codec (EnumeratedNetwork.transitionEvent crypto
    (.local_ id ctx l)) q ctx.checkRequest = e at hCe ⊢
  have hSH : stepHeld wf codec (EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l))
      q ctx = if (q.first.second.second.heldBatch e).head?.isSome then
        (q.first.second.second.heldBatch e).head?
      else q.first.second.second.admitting e wf
        (ReplicatedLogServiceImplementation.offer (mqy q) ctx) := by rw [← hE]; rfl
  rw [hSH] at h6 ⊢
  by_cases hh : (q.first.second.second.heldBatch e).head?.isSome = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hh)] at h6 ⊢
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hh
    rw [hr]
    simp only [Option.get!_some]
    have hrm : r ∈ AbstractCoreReq.proposables st.nodes[id]!.get!.first.second.second e 0 := by
      rw [← hHR e]; exact List.mem_of_mem_head? hr
    obtain ⟨hFH1, hFH2, hFF1, hFF2⟩ := proposables_mem _ e 0 r hrm
    have hne := held_not_run wf pcall0 cparams crypto codec st id ctx l abs q h1 h5 h3 r.2.2
      (hE ▸ hFF2)
    have hn2 := hL3c _ ⟨hFH1, hne⟩
    have hv2 := (hL3b _ hn2).2.2
    have hn4 := hL4c _ hn2
    refine ⟨hn4, ?_, hFF2, fun _ => hFH2.symm,
      ⟨fun h => absurd hFH1 h, fun h => by simp at h⟩, fun _ => ⟨hFH1, hFF1⟩⟩
    rcases hL4b _ hn4 with ⟨-, hv4⟩ | ⟨hok, hk⟩
    · rw [hv4, hv2, ← hFH2]
    · exfalso
      obtain ⟨c, hoc, hkc⟩ := hk
      rw [hoc] at hok
      simp only [AbstractCoreReq.AdmitOk] at hok
      exact hok.2.1 (hkc ▸ hn2)
  · have hh' : (q.first.second.second.heldBatch e).head? = none := by simpa using hh
    rw [ite_eq_right_of_eq_false _ _ (eq_false hh), hADM, hOF] at h6 ⊢
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h6
    obtain ⟨c, hoc, hok, hx, rfl⟩ := admitting_some _ _ _ _ _ _ _ hr
    rw [hr]
    simp only [Option.get!_some]
    have hok2 := admitOk_mono _ _ _ _ _ _ _ ⟨hAlloc, hL3a⟩ (fun k hk => (hL3b k hk).1) hok
    have hnin : c.key ∉ st.nodes[id]!.get!.first.second.second.held := by
      have hok' := hok; rw [hoc] at hok'; exact hok'.2.1
    obtain ⟨h4a, h4b⟩ := hL4d c hoc (by
      have hCw : CC.wellformed = wf := rfl
      have hCe' : CC.expected = e := hCe
      rw [hCw, hCe']; exact hok2)
    exact ⟨h4a, h4b, hx, fun h => absurd h hnin,
      ⟨fun _ => by simp [hh'], fun _ => hnin⟩, fun h => by simp [hh'] at h⟩

theorem stepRest_kept {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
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
    (h4 : LiveInvar pcall0 codec st)
    (h5 : match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False)
    (hci : CoreInvar codec st := by core_invar) :
    match tr.base, qy with
    | .local_ id ctx _, some q =>
      let evt := EnumeratedNetwork.transitionEvent crypto tr.base
      let mn := st.nodes[id]!.get!.first.second.second
      let e := stepExpected wf codec evt q ctx.checkRequest
      let n4 := LeafStep.crNode4 (cpc pcall0 codec) crypto (crSt st)
        (crTr wf crypto codec tr q) mn
      ∀ r ∈ (q.first.second.second.heldBatch e),
      r.2.2 ∈ n4.held ∧
      n4.held.get! r.2.2 = (r.1, r.2.1) ∧
      r.2.2.2 = e r.2.2.1 ∧
      r.2.2 ∈ mn.held ∧ mn.held.get! r.2.2 = (r.1, r.2.1) ∧
      r.2.2 ∉ mn.inflight
    | _, _ => True := by
  rcases tr with ⟨base, abs⟩
  rcases base with g | ⟨id, ctx, l⟩
  · exact h1.elim
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp h2
  dsimp only at h1 h3 h5 ⊢
  obtain ⟨-, -, -, -, -, -, -, -, hHR, -⟩ :=
    (query_parts wf pcall0 cparams crypto codec st id _ q h3 h1).2.2.2.2.2.2.1
  have hLI := liveInvar_at pcall0 codec st id h4 h1
  obtain ⟨l', hT, hl'⟩ := crTr_local wf crypto codec id ctx l abs q h5
  rw [hT]
  set CC := (ReplicatedLogServiceImplementation.contextJ wf codec
    (EnumeratedNetwork.transitionEvent crypto (.local_ id ctx l)) q ctx).first.second.second
    with hCC
  obtain ⟨hL3a, hL3b, hL3c⟩ := LeafStep.crNode2_live (crSt st) id CC l'
    abs.first.second.second _ _ _ hLI.1
  obtain ⟨-, hL4b, hL4c, -⟩ := LeafStep.crNode4_live (cpc pcall0 codec) crypto
    (crSt st) id CC l' abs.first.second.second _ hL3a
  have hX : CC.executed =
      (cCtx wf crypto codec ⟨.local_ id ctx l, abs⟩ q).first.second.executed := rfl
  rw [hX] at hL3b hL3c
  intro r hr
  rw [hHR] at hr
  obtain ⟨hFH1, hFH2, hFF1, hFF2⟩ := proposables_mem _ _ 0 r hr
  have hne := held_not_run wf pcall0 cparams crypto codec st id ctx l abs q h1 h5 h3 r.2.2 hFF2
  have hn2 := hL3c _ ⟨hFH1, hne⟩
  have hv2 := (hL3b _ hn2).2.2
  have hn4 := hL4c _ hn2
  refine ⟨hn4, ?_, hFF2, hFH1, hFH2.symm, hFF1⟩
  rcases hL4b _ hn4 with ⟨-, hv4⟩ | ⟨hok, hk⟩
  · rw [hv4, hv2, ← hFH2]
  · exfalso
    obtain ⟨c, hoc, hkc⟩ := hk
    rw [hoc] at hok
    simp only [AbstractCoreReq.AdmitOk] at hok
    exact hok.2.1 (hkc ▸ hn2)

theorem gl_proposalValue_one (s : SeqNum) (v : ViewValue) (pf : ViewProof) :
    AbstractLog.proposalValue [(s, v, pf)] s = v := by
  rw [AbstractLog.proposalValue]; simp

theorem glf_good_l_sends_at {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (src at_ : NodeID)
    (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src)
    (h3 : match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False) :
    qy.isSome = true ∧
    match tr.base, qy with
    | .local_ dest _ _, some q =>
      let e := maxEpoch st
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      let c := cCtx wf crypto codec tr q
      let marks := c.first.second.proposed
      let props := c.first.first.proposals ()
      let low := st.nodes[dest]!.get!.first.second.first.ledger.low
      (∀ n : SeqNum, n ≥ low →
        (Dafny.IMap.Mem st'.extra.first.first.sent (n, e) ↔
          (Dafny.IMap.Mem st.extra.first.first.sent (n, e) ∨
              n ∈ markSlots marks))) ∧
      (∀ k, Dafny.IMap.Mem st.extra.first.first.sent k ∧ k.1 ≥ low →
        Dafny.IMap.Mem st'.extra.first.first.sent k ∧
          (st'.extra.first.first.sent k).get! =
          (st.extra.first.first.sent k).get!) ∧
      (∀ n : SeqNum,
        n ∈ markSlots marks ∧ n ≥ low ∧
          ¬ Dafny.IMap.Mem st.extra.first.first.sent (n, e) →
        (st'.extra.first.first.sent (n, e)).get! =
          AbstractLog.proposalValue props n)
    | _, _ => True := by
  have hQ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy h1.1.1.2.1 h1.2.2.1
  have hPre :=
      good_l_props_pre wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 h3
  have hL : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨h1.2.1.1.2.2.1, h1.2.1.1.2.2.2.1⟩
  have hinv := h1.1.1.1
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨d, ctx, l⟩
  · exact h2.1.elim
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hQ.1
  refine ⟨rfl, ?_⟩
  have hd : d = gLeader st := h2.1
  subst hd
  have hqyp := hQ.2
  dsimp only at hqyp hPre
  have hDist := lead_props_distinct wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx l, abs⟩ (some q) ⟨hL, rfl⟩ hqyp
  have hLO := glf_leaderOf st (glf_inv hinv).2.2.2.2.2 hL
  exact good_l_sends wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx l, abs⟩ (some q)
    (maxEpoch st) hL rfl hqyp hinv h3 hPre.2.1 ⟨hLO.1, hLO.2⟩ hDist

theorem glf_proposalAt_slots (props : List LogAPI.Proposal)
    (n : SeqNum) (h1 : n ∈ AbstractLog.slotsOf props) :
    (LogImplementation.proposalAt props n).isSome = true := by
  induction props with
  | nil => obtain ⟨i, hi, -⟩ := h1; simp at hi
  | cons p ps ih =>
    rw [LogImplementation.proposalAt]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero]
    split
    · rfl
    next hp =>
      apply ih
      obtain ⟨i, hi, he⟩ := h1
      cases i with
      | zero => simp at he; exact absurd he hp
      | succ i => exact ⟨i, by simp at hi; omega, by simpa using he⟩

theorem glf_proposalValue_cat (a b : List LogAPI.Proposal)
    (s : SeqNum) (h1 : s ∉ AbstractLog.slotsOf a) :
    AbstractLog.proposalValue (a ++ b) s = AbstractLog.proposalValue b s := by
  induction a with
  | nil => simp
  | cons p a ih =>
    have hp : p.1 ≠ s := fun h => h1 ⟨0, by simp, by simp [h]⟩
    have ha : s ∉ AbstractLog.slotsOf a := fun ⟨i, hi, he⟩ =>
      h1 ⟨i + 1, by simp; omega, by simpa using he⟩
    rw [List.cons_append, AbstractLog.proposalValue]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero, hp,
      ↓reduceIte, List.drop_succ_cons, List.drop_zero]
    exact ih ha

theorem glf_fresh_nonempty {M : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (Message M)) (evt : Event) (q : Query)
    (ctx : ReplicatedLogServiceAPI.Context)
    (h : (stepFresh wf codec evt q ctx).length > 0) : stepFresh wf codec evt q ctx =
      ReplicatedLogServiceImplementation.freshProposal (stepHeld wf codec evt q ctx)
        (stepRest wf codec evt q ctx.checkRequest)
        (stepFslot codec evt q) (stepFill codec evt q) (stepEpoch codec evt q)
        (stepPayCert codec evt q) ∧ stepFslot codec evt q < stepLimit codec evt q := by
  unfold stepFresh at h ⊢
  dsimp only at h ⊢
  split at h
  · next hc =>
    simp only [hc, ↓reduceIte, true_and]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.2.1
  · simp at h

theorem glf_reqat {M : Type} (wf : Runtime.Message → Bool)
    (codec : Codec.Bytes (Message M)) (evt : Event) (q : Query)
    (ctx : ReplicatedLogServiceAPI.Context)
    (s : SeqNum) (k : CoreAPI.Key)
    (h : stepReqat wf codec evt q ctx = some (s, k)) :
    (stepFresh wf codec evt q ctx).length > 0 ∧
      (stepHeld wf codec evt q ctx).isSome = true ∧
      stepFslot codec evt q = s ∧ (stepHeld wf codec evt q ctx).get!.2.2 = k := by
  unfold stepReqat at h
  dsimp only at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨hc.1, hc.2, h.1, h.2⟩
  · simp at h

theorem good_l_new_flight_a {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (src at_ : NodeID)
    (cnt : Counter) (s : SeqNum) (k : CoreAPI.Key) (i : Nat)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src)
    (h3 : match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False)
    (h4 : match qy with
      | some q =>
        let marks := (cCtx wf crypto codec tr q).first.second.proposed
        i < marks.length ∧ marks[i]! = (s, some k)
      | none => False)
    (hC : ¬ GSC pcall0 codec st src) :
    match qy with
    | some q =>
      let e := maxEpoch st
      let mn := st.nodes[gLeader st]!.get!.first.second
      let xn := st.nodes[gLeader st]!.get!.first.second.first.ledger
      let held := stepHeld wf codec (EnumeratedNetwork.transitionEvent crypto tr.base) q (stepCtx (M := M) tr)
      let rest := stepRest wf codec (EnumeratedNetwork.transitionEvent crypto tr.base) q (stepCheck tr)
      let bv := (ReplicatedLogServiceImplementation.batchOf held.get! rest).1
      let props := (cCtx wf crypto codec tr q).first.first.proposals ()
      let om := stepOm codec (EnumeratedNetwork.transitionEvent crypto tr.base) q
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      held.isSome = true ∧ (∃ r ∈ held.toList ++ rest, r.2.2 = k) ∧
      s = stepFslot codec (EnumeratedNetwork.transitionEvent crypto tr.base) q ∧
      k ∉ mn.inflight ∧
      st'.nodes.length = st.nodes.length ∧
          st'.nodes[gLeader st]!.isSome = true ∧
      (k ∈ st'.nodes[gLeader st]!.get!.first.second.second.inflight →
        k ∈ st'.nodes[gLeader st]!.get!.first.second.second.held ∧
        (st'.nodes[gLeader st]!.get!.first.second.second.held.get! k).1 ∈
          ClientValueCodec.batchValues bv) ∧
      (k.1 < issuers st →
        ExecutionLedger.expected st'.nodes[gLeader st]!.get!.first.second.first.ledger
          k.1 ≥ k.2) ∧
      (k ∈ mn.held → (mn.held.get! k).1 ∈ ClientValueCodec.batchValues bv) ∧
      AbstractLog.proposalValue props s = some bv ∧
      AbstractLog.DistinctSlots props ∧
      stepEpoch codec (EnumeratedNetwork.transitionEvent crypto tr.base) q = e ∧
      s ≥ xn.exec ∧ s ∉ mn.proposed ∧ s ∉ xn.log ∧
          ¬ (om.isSome = true ∧ s ∈ om.get!.m) ∧
      (∀ m, xn.exec ≤ m ∧ m < s →
        m ∈ mn.proposed ∨ m ∈ xn.log ∨ (om.isSome = true ∧ m ∈ om.get!.m)) ∧
      s < stepLimit codec (EnumeratedNetwork.transitionEvent crypto tr.base) q
    | none => True := by
  have hQ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy h1.1.1.2.1 h1.2.2.1
  have hPre :=
      good_l_props_pre wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 h3
  have hOm :=
      glf_good_l_stepOm (hC := hC) wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 h3
  have hPool :=
      good_l_pool wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 h3
  have hL : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨h1.2.1.1.2.2.1, h1.2.1.1.2.2.2.1⟩
  have hinv := h1.1.1.1
  have hctx := p1_ctxOk h1.1.1 h1.2.2.1
  have hinc := p1_incoming h1.1.1 h1.2.2.1
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨d, ctx, l⟩
  · exact h2.1.elim
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hQ.1
  have hd : d = gLeader st := h2.1
  subst hd
  have hqyp := hQ.2
  dsimp only [stepCtx_local, stepCheck_local] at hqyp hPre h3 h4 hOm hPool ⊢
  obtain ⟨hAd, hEp, -, -, -, -, -, -, hSE⟩ := hPre
  obtain ⟨-, hLd, -, hlx, hOmLow, -⟩ := hOm
  have hM :=
      cCtx_marks wf crypto codec ⟨.local_ (gLeader st) ctx l, abs⟩ q trivial
  have hPS := proposals_shape wf crypto codec
      ⟨.local_ (gLeader st) ctx l, abs⟩ q trivial
  dsimp only [stepCtx_local, stepCheck_local] at hM hPS hctx hinc ⊢
  obtain ⟨hi, hmi⟩ := h4
  rw [hM] at hi hmi
  obtain ⟨r0, hr0, hs0, hk0⟩ := allMarks_key _ _ _ _ i hi (by rw [hmi]; rfl)
  rw [hmi] at hs0 hk0
  simp only [Option.get!_some] at hs0 hk0
  obtain ⟨hfp, hheld, hs, hk⟩ := glf_reqat wf codec _ q ctx r0.1 r0.2 hr0
  rw [← hs0] at hs
  obtain ⟨hFr, hlim⟩ := glf_fresh_nonempty wf codec _ q ctx hfp
  have hFS :=
    good_fresh_slot_w wf pcall0 cparams crypto codec st (gLeader st) _ q hqyp hL
    (fun h => le_trans (hOmLow h) hlx)
  dsimp only at hFS
  obtain ⟨-, hf1, hf2, hf3, hf4, hf5⟩ := hFS
  rw [hs] at hf1 hf2 hf3 hf4 hf5 hlim
  have hnr : s ∉ AbstractLog.slotsOf (stepRepro codec
      (EnumeratedNetwork.transitionEvent crypto (.local_ (gLeader st) ctx l)) q) := by
    intro hin
    unfold stepRepro at hin
    dsimp only at hin
    split at hin
    · next hc =>
      simp only [Bool.and_eq_true] at hc
      exact hf4 ⟨hc.2, repro_in_merged _ _ _ _ _ _ _ s hin⟩
    · obtain ⟨j, hj, -⟩ := hin; simp at hj
  have hDist := lead_props_distinct wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx l, abs⟩ (some q) ⟨hL, rfl⟩ hqyp
  dsimp only at hDist
  have hPV : AbstractLog.proposalValue ((cCtx wf crypto codec
      ⟨.local_ (gLeader st) ctx l, abs⟩ q).first.first.proposals ()) s =
      some (ReplicatedLogServiceImplementation.batchOf
        (stepHeld wf codec
          (EnumeratedNetwork.transitionEvent crypto (.local_ (gLeader st) ctx l))
          q ctx).get! (stepRest wf codec
          (EnumeratedNetwork.transitionEvent crypto (.local_ (gLeader st) ctx l))
          q ctx.checkRequest)).1 := by
    rw [hPS.2, glf_proposalValue_cat _ _ _ hnr, hFr, hs]
    obtain ⟨hv, hhv⟩ := Option.isSome_iff_exists.mp hheld
    rw [hhv]
    simp only [ReplicatedLogServiceImplementation.freshProposal,
        Option.get!_some]
    exact gl_proposalValue_one _ _ _
  have hHP := held_pcall_aux wf pcall0 cparams crypto codec st (gLeader st) _ q
    ctx hqyp hL hctx
  obtain ⟨hv, hhv⟩ := Option.isSome_iff_exists.mp hheld
  have hBV :
      ClientValueCodec.batchValues (ReplicatedLogServiceImplementation.batchOf
      (stepHeld wf codec
        (EnumeratedNetwork.transitionEvent crypto (.local_ (gLeader st) ctx l)) q ctx).get!
      (stepRest wf codec
        (EnumeratedNetwork.transitionEvent crypto (.local_ (gLeader st) ctx l)) q ctx.checkRequest)).1 =
      hv.1 :: (stepRest wf codec
        (EnumeratedNetwork.transitionEvent crypto (.local_ (gLeader st) ctx l)) q ctx.checkRequest).map
          (·.1) := by
    rw [hhv, Option.get!_some]
    apply ReplicatedLogServiceImplementation.batchValues_batchOf
    exact (hctx.2.2.2.2.2 _ _ (hHP hv (by rw [hhv]; simp)).1).2
  have hSHK := stepHeld_kept wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx l, abs⟩
    (some q) hL rfl hqyp (glf_inv hinv).2.2.1 h3 hheld hinc
  have hSRK := stepRest_kept wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx l, abs⟩
    (some q) hL rfl hqyp (glf_inv hinv).2.2.1 h3
  dsimp only at hSHK hSRK
  obtain ⟨hlen, hsome, hn4in, hn4eq, hexp, hmnheld, hiff, hhr⟩ := hSHK
  rw [hhv, Option.get!_some] at hn4in hn4eq hexp hmnheld hiff hhr
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hP19,
      hP20, -⟩ := hPool
  obtain ⟨r, hrm, hrk, hr4in, hr4eq, hrexp, hrmn, hrnin, hrv⟩ :
      ∃ r ∈ (stepHeld wf codec (EnumeratedNetwork.transitionEvent crypto
          (.local_ (gLeader st) ctx l)) q ctx).toList ++
        stepRest wf codec (EnumeratedNetwork.transitionEvent crypto
          (.local_ (gLeader st) ctx l)) q ctx.checkRequest,
      r.2.2 = k ∧
      r.2.2 ∈ (LeafStep.crNode4 (cpc pcall0 codec) crypto (crSt st)
        (crTr wf crypto codec ⟨.local_ (gLeader st) ctx l, abs⟩ q)
        st.nodes[gLeader st]!.get!.first.second.second).held ∧
      (LeafStep.crNode4 (cpc pcall0 codec) crypto (crSt st)
        (crTr wf crypto codec ⟨.local_ (gLeader st) ctx l, abs⟩ q)
        st.nodes[gLeader st]!.get!.first.second.second).held.get! r.2.2 =
          (r.1, r.2.1) ∧
      r.2.2.2 = stepExpected wf codec (EnumeratedNetwork.transitionEvent crypto
          (.local_ (gLeader st) ctx l)) q ctx.checkRequest r.2.2.1 ∧
      (r.2.2 ∈ st.nodes[gLeader st]!.get!.first.second.second.held →
        st.nodes[gLeader st]!.get!.first.second.second.held.get! r.2.2 =
          (r.1, r.2.1)) ∧
      r.2.2 ∉ st.nodes[gLeader st]!.get!.first.second.second.inflight ∧
      r.1 ∈ ClientValueCodec.batchValues
        (ReplicatedLogServiceImplementation.batchOf
        (stepHeld wf codec
          (EnumeratedNetwork.transitionEvent crypto (.local_ (gLeader st) ctx l))
          q ctx).get! (stepRest wf codec
          (EnumeratedNetwork.transitionEvent crypto (.local_ (gLeader st) ctx l))
          q ctx.checkRequest)).1 := by
    rw [hBV]
    rcases hk0 with hk0 | hk0
    ·
      refine ⟨hv, by rw [hhv]; simp, by
          rw [hhv, Option.get!_some] at hk; rw [hk, hk0], hn4in, hn4eq, hexp,
        hmnheld, ?_, List.mem_cons_self ..⟩
      by_cases hh : (q.first.second.second.heldBatch (stepExpected wf codec
          (EnumeratedNetwork.transitionEvent crypto (.local_ (gLeader st) ctx l))
            q ctx.checkRequest)).head?.isSome = true
      · exact (hhr hh).2
      · have hnh := hiff.2 (by simpa using hh)
        have hAO := ((glf_inv hinv).2.2.2.2.2.2.1 _ hL).2.2.2
        exact fun hin => hnh (hAO.2.2.2 _ hin)
    ·
      have hex : stepExtra wf codec (EnumeratedNetwork.transitionEvent crypto
          (.local_ (gLeader st) ctx l)) q ctx =
          (stepRest wf codec (EnumeratedNetwork.transitionEvent crypto
            (.local_ (gLeader st) ctx l)) q ctx.checkRequest).map (·.2.2) := by
        unfold stepExtra
        simp [hfp, hheld]
      rw [hex] at hk0
      obtain ⟨r, hr, hrk⟩ := List.mem_map.1 hk0
      have hr' : r ∈ q.first.second.second.heldBatch (stepExpected wf codec
          (EnumeratedNetwork.transitionEvent crypto (.local_ (gLeader st) ctx l)) q ctx.checkRequest) :=
        List.mem_of_mem_drop (ReplicatedLogServiceImplementation.mem_of_mem_capRest hr)
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hSRK r hr'
      exact ⟨r, List.mem_append_right _ hr, hrk, a1, a2, a3, fun _ => a5, a6,
        List.mem_cons_of_mem _ (List.mem_map_of_mem hr)⟩
  rw [hrk] at hr4in hr4eq hrmn hrnin
  have hcnt : k.1 < issuers st →
      ExecutionLedger.expected (nextState wf pcall0 cparams crypto codec st
        ⟨.local_ (gLeader st) ctx l, abs⟩
          (some q)).nodes[gLeader st]!.get!.first.second.first.ledger k.1 ≥ k.2 := by
    intro hk1
    have hGe := stepLedger_ge wf pcall0 cparams crypto codec st
      ⟨.local_ (gLeader st) ctx l, abs⟩ (some q) hL rfl hqyp hinv h3
    have hX := stepViewsX_at (hcore := by core_step_ok) wf pcall0 cparams crypto codec st
      ⟨.local_ (gLeader st) ctx l, abs⟩ (some q) hL rfl
    unfold StepViewsX at hX
    dsimp only at hGe hX
    obtain ⟨-, -, hled, -⟩ := hX
    have hled' : (nextState wf pcall0 cparams crypto codec st
        ⟨.local_ (gLeader st) ctx l, abs⟩
          (some q)).nodes[gLeader st]!.get!.first.second.first.ledger =
        stepLedger wf pcall0 codec st (gLeader st)
          (EnumeratedNetwork.transitionEvent crypto (.local_ (gLeader st) ctx l)) q ctx.checkRequest := by
      rw [hled]
      cases l with
      | timeout t => exact absurd trivial h3
      | _ => rfl
    rw [hled']
    refine le_trans ?_ (hGe k.1 hk1)
    rw [← hrk, hrexp, hSE]
    rfl
  refine ⟨hheld, ⟨r, hrm, hrk⟩, hs.symm, hrnin, hlen, hsome, fun hin => ?_,
    hcnt, fun hin => ?_, hPV, hDist, hEp, hf1, hf2, hf3, hf4, hf5, hlim⟩
  · have hkh := hP20 k hin
    refine ⟨hkh, ?_⟩
    rw [(hP19 k hkh).2, hr4eq]
    exact hrv
  · rw [hrmn hin]; exact hrv

theorem good_l_pool_stab {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src)
    (h3 : match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False)
    (hC : ¬ GSC pcall0 codec st src) :
    match qy with
    | some q =>
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      let l := gLeader st
      let mn := st.nodes[l]!.get!.first.second
      let marks := (cCtx wf crypto codec tr q).first.second.proposed
      let node2 := LeafStep.crNode2 (crSt st) (crTr wf crypto codec tr q) mn.second
      let key :=
          (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger
          src)
      st'.nodes.length = st.nodes.length ∧ st'.nodes[l]!.isSome = true ∧
      let n' := st'.nodes[l]!.get!.first.second
      (key ∈ mn.arrivals → ∀ x, x ∈ aheadSet n'.arrivals key ∧ x ∈ mn.inflight ∧
            mn.inflight.get! x ≥ n'.ledger.low → x ∈ n'.inflight) ∧
      (∀ i : Nat, 0 ≤ i ∧ i < marks.length ∧ (marks[i]!).2.isSome = true ∧
          (marks[i]!).2.get! ∈ node2.held ∧ (marks[i]!).1 ≥ n'.ledger.low →
        (marks[i]!).2.get! ∈ n'.inflight ∨ (marks[i]!).2.get! ∉ n'.arrivals)
    | none => True := by
  have hQ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy h1.1.1.2.1 h1.2.2.1
  have hNA :=
      good_l_no_adopt wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 h3
  have hNR :=
      good_l_not_run wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 h3
  have hUF :=
      good_l_unflight wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 h3
  have hKS :=
      good_l_key_not_stale wf pcall0 cparams crypto codec st tr qy src at_ cnt h1
  have hA := good_common_a wf pcall0 cparams crypto codec st tr qy src at_ cnt h1.1
      h1.2.1 h1.2.2.1
  have hL : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨h1.2.1.1.2.2.1, h1.2.1.1.2.2.2.1⟩
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨d, ctx, l⟩
  · exact h2.1.elim
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hQ.1
  have hd : d = gLeader st := h2.1
  subst hd
  have hLK := cr_installed_low wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx l, abs⟩ q hL hQ.2 h3
  dsimp only at hNA hNR hUF hKS hA hLK ⊢
  obtain ⟨-, ⟨hNA2, hNA3, hn'⟩, hNA4, hlen, hsome, -⟩ := hNA
  obtain ⟨-, -, -, -, hKS⟩ := hKS
  obtain ⟨-, -, -, -, -, -, hinv', -⟩ := hA
  have hl' : gLeader st < (nextState wf pcall0 cparams crypto codec st
      ⟨.local_ (gLeader st) ctx l, abs⟩ (some q)).nodes.length ∧
      (nextState wf pcall0 cparams crypto codec st
        ⟨.local_ (gLeader st) ctx l, abs⟩ (some q)).nodes[gLeader st]!.isSome =
          true :=
    ⟨hlen ▸ hL.1, hsome⟩
  have hLive := ((glf_inv hinv').2.2.1 _ hl').2.1
  have hArr := ((glf_inv hinv').2.2.2.2.2 |>.2.1 _ hl').2.2.2
  have hArrHeld : ∀ x, x ∈ (nextState wf pcall0 cparams crypto codec st
      ⟨.local_ (gLeader st) ctx l, abs⟩
        (some q)).nodes[gLeader st]!.get!.first.second.second.arrivals →
      x ∈ (nextState wf pcall0 cparams crypto codec st
        ⟨.local_ (gLeader st) ctx l, abs⟩
          (some q)).nodes[gLeader st]!.get!.first.second.second.held := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := hArr.1 i hi
    rwa [getElem!_pos _ i hi] at this
  have hM :=
      cCtx_marks wf crypto codec ⟨.local_ (gLeader st) ctx l, abs⟩ q trivial
  dsimp only at hM
  obtain ⟨l', hT, hl'⟩ := crTr_local wf crypto codec (gLeader st) ctx l abs q h3
  set CC := (ReplicatedLogServiceImplementation.contextJ wf codec
    (EnumeratedNetwork.transitionEvent crypto (.local_ (gLeader st) ctx l)) q
      ctx).first.second.second with hCC
  rw [hT] at hNA2 hNA3 hn'
  rw [hT]
  dsimp only at hNA2
  obtain ⟨-, -, hnc⟩ := hNA2
  leaf_norm at hLive hArrHeld ⊢
  rw [hn'] at hLive hArrHeld ⊢
  have hPS := good_pool_step (cpc pcall0 codec) crypto (crSt st)
    ⟨.local_ (gLeader st) CC l', abs.first.second.second⟩
    st.nodes[gLeader st]!.get!.first.second.second
    (src, ExecutionLedger.expected st.nodes[at_]!.get!.first.second.first.ledger src)
      hl' hnc hNA3 hNR hNA4 hUF
  dsimp only at hPS
  have hCP : CC.proposed = (cCtx wf crypto codec
      ⟨.local_ (gLeader st) ctx l, abs⟩ q).first.second.proposed := rfl
  rw [hCP] at hPS
  have hPP : ∀ key : CoreAPI.Key, _ := fun key =>
    good_pool_post (cpc pcall0 codec) crypto
      (AbstractProtocol2Sum.codec2 (coreCodec codec)) (crSt st)
      ⟨.local_ (gLeader st) CC l', abs.first.second.second⟩
      st.nodes[gLeader st]!.get!.first.second.second key _ _ _ hl' hLK
        hPS.2.2.2.2.2.2.2.2.2.1
  dsimp only at hPP
  obtain ⟨-, -, s3, s4, -, -, s7, -, -, -, -, -⟩ := hPS
  refine ⟨hlen, hsome, ?_, ?_⟩
  · rintro hkarr x ⟨hxA, hxin, hxge⟩
    obtain ⟨hxarr, -⟩ := good_ahead_in _ _ x hxA
    have hx4A := ((hPP _).2.2.2.2.2.2.2.2.2.2 hKS).2.1 hxA
    have hx4 := s3 hkarr x ⟨hx4A, hxin⟩
    have heq :
        (LeafStep.crNode4 (cpc pcall0 codec) crypto (crSt st)
          ⟨.local_ (gLeader st) CC l', abs.first.second.second⟩
          st.nodes[gLeader st]!.get!.first.second.second).inflight.get! x =
        st.nodes[gLeader st]!.get!.first.second.second.inflight.get! x := by
      rcases s4 x hx4 with ⟨-, h⟩ | ⟨j, -, hj, hmj⟩
      · exact h
      · exfalso
        have hNF := good_l_new_flight_a (hC := hC) wf pcall0 cparams crypto codec st
          ⟨.local_ (gLeader st) ctx l, abs⟩ (some q) src at_ cnt _ x j h1
            h2 h3 ⟨hj, hmj⟩
        exact hNF.2.2.2.1 hxin
    have hxP := (hPP x).2.2.2.2.2.2.2.2.2.2 (hLive x (hArrHeld x hxarr))
    exact (hxP.2.2.2 ⟨hx4, by rw [heq]; exact hxge⟩).1
  · rintro i ⟨-, hi, hsi, hheld2, hge⟩
    by_cases hk : ((((cCtx wf crypto codec ⟨.local_ (gLeader st) ctx l, abs⟩
        q).first.second.proposed)[i]!).2.get!
        ∈ (AbstractCoreReq.nextNodeLocal (cpc pcall0 codec) crypto
          (AbstractProtocol2Sum.codec2 (coreCodec codec)) (crSt st)
          ⟨.local_ (gLeader st) CC l', abs.first.second.second⟩
          st.nodes[gLeader st]!.get!.first.second.second).arrivals)
    · left
      have hmi : ((cCtx wf crypto codec ⟨.local_ (gLeader st) ctx l, abs⟩
          q).first.second.proposed)[i]! =
          ((((cCtx wf crypto codec ⟨.local_ (gLeader st) ctx l, abs⟩
            q).first.second.proposed)[i]!).1, some
              ((((cCtx wf crypto codec ⟨.local_ (gLeader st) ctx l, abs⟩
                q).first.second.proposed)[i]!).2.get!)) := by
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsi
        ext1
        · rfl
        · simp only [hv, Option.get!_some]
      have hNF := good_l_new_flight_a (hC := hC) wf pcall0 cparams crypto codec st
        ⟨.local_ (gLeader st) ctx l, abs⟩ (some q) src at_ cnt _ _ i h1
          h2 h3 ⟨hi, hmi⟩
      have hk4 := s7 i ⟨Nat.zero_le _, hi, hsi, hheld2⟩
      rcases s4 _ hk4 with ⟨hin, -⟩ | ⟨j, -, hj, hmj⟩
      · exact absurd hin hNF.2.2.2.1
      have hsj : (((cCtx wf crypto codec ⟨.local_ (gLeader st) ctx l, abs⟩
          q).first.second.proposed)[j]!).2.isSome = true := by rw [hmj]; rfl
      obtain ⟨ri, hri, hsi', -⟩ := allMarks_key _ _ _ _ i (hM ▸ hi) (hM ▸ hsi)
      obtain ⟨rj, hrj, hsj', -⟩ := allMarks_key _ _ _ _ j (hM ▸ hj) (hM ▸ hsj)
      rw [← hM] at hsi' hsj'
      rw [hmj] at hsj'
      have hrr : ri = rj := Option.some.inj (hri.symm.trans hrj)
      have hslot := hsi'.trans ((congrArg Prod.fst hrr).trans hsj'.symm)
      simp only at hslot
      have hKP := (hPP _).2.2.2.2.2.2.2.2.2.2 (hLive _ (hArrHeld _ hk))
      exact (hKP.2.2.2 ⟨hk4, by rw [← hslot]; exact hge⟩).1
    · right; exact hk

theorem good_l_new_flight_b {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (src at_ : NodeID)
    (cnt : Counter) (s : SeqNum) (k : CoreAPI.Key) (i : Nat)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src)
    (h3 : match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False)
    (h4 : match qy with
      | some q =>
        let marks := (cCtx wf crypto codec tr q).first.second.proposed
        i < marks.length ∧ marks[i]! = (s, some k)
      | none => False)
    (h5 : let st' := nextState wf pcall0 cparams crypto codec st tr qy
      st'.nodes.length = st.nodes.length ∧
           st'.nodes[gLeader st]!.isSome = true ∧
      k ∈ st'.nodes[gLeader st]!.get!.first.second.second.inflight)
    (hC : ¬ GSC pcall0 codec st src) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let e := maxEpoch st
    st'.nodes.length = st.nodes.length ∧ st'.nodes[gLeader st]!.isSome = true ∧
    let mn' := st'.nodes[gLeader st]!.get!.first.second
    k ∈ mn'.held ∧
    ¬ Dafny.IMap.Mem st.extra.first.first.sent (s, e) ∧
    Dafny.IMap.Mem st'.extra.first.first.sent (s, e) ∧
    (∃ x, (st'.extra.first.first.sent (s, e)).get! = some x ∧
      (mn'.held.get! k).1 ∈ ClientValueCodec.batchValues x) := by
  have hQ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy h1.1.1.2.1 h1.2.2.1
  have hA :=
      good_l_new_flight_a (hC := hC) wf pcall0 cparams crypto codec st tr qy src at_ cnt s
      k i h1 h2 h3 h4
  have hOm :=
      glf_good_l_stepOm (hC := hC) wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 h3
  have hSA := glf_good_l_sends_at wf pcall0 cparams crypto codec st tr qy
      src at_ cnt h1 h2 h3
  have hCG := h1.2.1.2.2.2.2.2.2.1
  simp only [CGStages, h2.2, hC, ↓reduceIte] at hCG
  have hSent := hCG.1
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨d, ctx, l⟩
  · exact h2.1.elim
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hQ.1
  have hd : d = gLeader st := h2.1
  subst hd
  dsimp only at hA hOm hSA h4 h5 ⊢
  obtain ⟨hlen, hsome, hkin⟩ := h5
  obtain ⟨-, -, -, -, -, -, hfl, -, -, hPV, -, -, hge, hnp, -⟩ := hA
  obtain ⟨-, -, -, hlx, -⟩ := hOm
  obtain ⟨hS1, -, hS3⟩ := hSA.2
  obtain ⟨hkh, hkv⟩ := hfl hkin
  have hlow : s ≥ st.nodes[gLeader st]!.get!.first.second.first.ledger.low :=
      le_trans hlx hge
  have hns : ¬ Dafny.IMap.Mem st.extra.first.first.sent (s, maxEpoch st) :=
    fun h => hnp ((hSent s hlow).1 h)
  have hms := markSlots_has _ i h4.1
  rw [h4.2] at hms
  refine ⟨hlen, hsome, hkh, hns, (hS1 s hlow).2 (Or.inr hms), _,
    by rw [hS3 s ⟨hms, hlow, hns⟩, hPV], hkv⟩

theorem good_l_new_flight_c {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (src at_ : NodeID)
    (cnt : Counter) (s : SeqNum) (k : CoreAPI.Key) (i : Nat)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src)
    (h3 : match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False)
    (h4 : match qy with
      | some q =>
        let marks := (cCtx wf crypto codec tr q).first.second.proposed
        i < marks.length ∧ marks[i]! = (s, some k)
      | none => False)
    (hC : ¬ GSC pcall0 codec st src) :
    match qy with
    | some q =>
      let e := maxEpoch st
      let mn := st.nodes[gLeader st]!.get!.first.second
      edgeCheckEpoch q e mn.ecert () = true ∧
          (edgeMerge q e mn.ecert).isSome = true ∧
      s ∉ (edgeMerge q e mn.ecert).get!.m ∧
      (edgeMerge q e mn.ecert).get!.low ≤ s
    | none => True := by
  have hQ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy h1.1.1.2.1 h1.2.2.1
  have hA :=
      good_l_new_flight_a (hC := hC) wf pcall0 cparams crypto codec st tr qy src at_ cnt s
      k i h1 h2 h3 h4
  have hPre :=
      good_l_props_pre wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 h3
  have hOm :=
      glf_good_l_stepOm (hC := hC) wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 h3
  have hL : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨h1.2.1.1.2.2.1, h1.2.1.1.2.2.2.1⟩
  have hinv := h1.1.1.1
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨d, ctx, l⟩
  · exact h2.1.elim
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hQ.1
  have hd : d = gLeader st := h2.1
  subst hd
  have hqyp := hQ.2
  dsimp only at hqyp hA hPre hOm ⊢
  obtain ⟨hAd, hEp, hmcE, hmcEc, -⟩ := hPre
  obtain ⟨-, -, hs, -⟩ := hA
  obtain ⟨-, hLd, -⟩ := hOm
  have hEC := ecert_checks wf pcall0 cparams crypto codec st (gLeader st)
      _ q hqyp hL hinv
  leaf_norm at hmcE hmcEc
  rw [hmcE, hmcEc] at hEC
  have hSO := glf_stepOm_is codec _ q hLd hAd
  rw [hEp, hmcEc] at hSO
  have hFN :=
    fresh_not_merged wf pcall0 cparams crypto codec st (gLeader st) _ q hqyp hL
    (hSO ▸ hEC.2)
  dsimp only at hFN
  rw [hSO, ← hs] at hFN
  exact ⟨hEC.1, hEC.2, hFN.1, hFN.2.1⟩

theorem good_lMerge {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src)
    (h3 : match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False) :
    match qy with
    | some q =>
      let st' := nextState wf pcall0 cparams crypto codec st tr qy
      let e := maxEpoch st
      let l := gLeader st
      let mn := st.nodes[l]!.get!.first.second
      st'.nodes.length = st.nodes.length ∧ st'.nodes[l]!.isSome = true ∧
      st'.nodes[l]!.get!.first.second.second.ecert = mn.ecert ∧
      let om := stateMerge (pcall0.second (epochCodec codec))
          st'.extra.second.priv e mn.ecert
      (e > 0 → om.isSome = true ∧
        om = stateMerge (pcall0.second (epochCodec codec))
          st.extra.second.priv e mn.ecert) ∧
      stateMerge (pcall0.second (epochCodec codec)) st.extra.second.priv e
          mn.ecert = edgeMerge q e mn.ecert
    | none => True := by
  have hQ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy h1.1.1.2.1 h1.2.2.1
  have hPre :=
      good_l_props_pre wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 h3
  have hL : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨h1.2.1.1.2.2.1, h1.2.1.1.2.2.2.1⟩
  have hinv := h1.1.1.1
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨d, ctx, l⟩
  · exact h2.1.elim
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hQ.1
  have hd : d = gLeader st := h2.1
  subst hd
  have hqyp := hQ.2
  dsimp only at hqyp hPre h3 ⊢
  have hMS := mc_lead_shape wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx l, abs⟩ (some q) hL rfl hqyp hinv
  have hSC := state_checks_step wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx l, abs⟩ (some q) hL rfl hqyp hinv
  have hSP :=
      step_checks_pointwise wf pcall0 cparams crypto codec st _ _ q hqyp hL
  dsimp only at hMS hSC hSP
  obtain ⟨hlen, hsome, -, hNA, -⟩ := hMS
  have hnt := glf_evt_nt crypto (gLeader st) ctx l h3
  have hnt' :
      ¬ (match EnumeratedNetwork.transitionEvent crypto (.local_ (gLeader st) ctx l) with
      | .timeout _ => True | _ => False) := by
    generalize EnumeratedNetwork.transitionEvent crypto (.local_ (gLeader st) ctx l) =
        ev at hnt ⊢
    cases ev with
    | timeout t => exact absurd rfl (hnt t)
    | _ => simp
  obtain ⟨-, hec, -⟩ := hNA ⟨hnt', hPre.1⟩
  have hmE : st.nodes[gLeader st]!.get!.first.second.second.epoch = maxEpoch st :=
    le_antisymm ((maxEpoch_is st _ hL).1 _ hL) (Nat.le_of_not_lt h2.2)
  refine ⟨hlen, hsome, hec, fun he => ?_, (hSP.2.1 _ _).symm⟩
  have hsm := (((glf_inv hinv).2.1 _ hL).2 (hmE ▸ he)).2
  rw [hmE] at hsm
  rw [hSC.2.1 _ _ hsm]
  exact ⟨hsm, rfl⟩

theorem good_l_flight_old {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (src at_ : NodeID)
    (cnt : Counter) (k : CoreAPI.Key)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src)
    (h3 : match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False)
    (h4 : let st' := nextState wf pcall0 cparams crypto codec st tr qy
      let l := gLeader st
      let mn := st.nodes[l]!.get!.first.second
      st'.nodes.length = st.nodes.length ∧ st'.nodes[l]!.isSome = true ∧
      k ∈ st'.nodes[l]!.get!.first.second.second.inflight ∧ k ∈ mn.inflight ∧
      st'.nodes[l]!.get!.first.second.second.inflight.get! k = mn.inflight.get! k ∧
      k ∈ mn.held ∧ k ∈ st'.nodes[l]!.get!.first.second.second.held ∧
      st'.nodes[l]!.get!.first.second.second.held.get! k = mn.held.get! k)
    (hC : ¬ GSC pcall0 codec st src) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let e := maxEpoch st
    let l := gLeader st
    let ml := st'.nodes[l]!.get!.first.second
    let sent := st'.extra.first.first.sent
    let om := stateMerge (pcall0.second (epochCodec codec))
        st'.extra.second.priv e ml.ecert
    k ∈ ml.inflight ∧
    k ∈ ml.held ∧
    Dafny.IMap.Mem sent (ml.inflight.get! k, e) ∧
    (∃ x, (sent (ml.inflight.get! k, e)).get! = some x ∧
      (ml.held.get! k).1 ∈ ClientValueCodec.batchValues x) ∧
    (e > 0 ∧ om.isSome = true → ml.inflight.get! k ∉ om.get!.m) := by
  have hQ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy h1.1.1.2.1 h1.2.2.1
  have hSA := glf_good_l_sends_at wf pcall0 cparams crypto codec st tr qy
      src at_ cnt h1 h2 h3
  have hGM :=
      good_lMerge wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 h3
  have hCG := h1.2.1.2.2.2.2.2.2.1
  simp only [CGStages, h2.2, hC, ↓reduceIte] at hCG
  obtain ⟨-, hFl, hWF⟩ := hCG
  obtain ⟨hlen, hsome, hki', hki, hkeq, hkh, hkh', hheq⟩ := h4
  obtain ⟨hF1, -⟩ := hFl
  obtain ⟨hn1, hn2, hn3, hn4⟩ := hF1 k hki
  have hlow := hWF.2.2.2.1 k hki
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨d, ctx, l⟩
  · exact h2.1.elim
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hQ.1
  have hd : d = gLeader st := h2.1
  subst hd
  dsimp only at hSA hGM ⊢
  obtain ⟨-, hS2, -⟩ := hSA.2
  obtain ⟨-, -, hec, hom, -⟩ := hGM
  leaf_norm at *; rw [hkeq, hheq, hec]
  obtain ⟨hm', hv'⟩ := hS2 _ ⟨hn2, hlow⟩
  refine ⟨hki', hkh', hm', by
    obtain ⟨x, hx, hxm⟩ :=
        hn3; exact ⟨x, hv'.trans hx, hxm⟩, fun ⟨he, hs⟩ => ?_⟩
  rw [(hom he).2] at hs ⊢
  exact hn4 ⟨he, hs⟩

theorem good_l_flight_new {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (src at_ : NodeID)
    (cnt : Counter) (k : CoreAPI.Key) (i : Nat)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src)
    (h3 : match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False)
    (h4 : let st' := nextState wf pcall0 cparams crypto codec st tr qy
      let l := gLeader st
      match qy with
      | some q =>
        let marks := (cCtx wf crypto codec tr q).first.second.proposed
        st'.nodes.length = st.nodes.length ∧ st'.nodes[l]!.isSome = true ∧
        k ∈ st'.nodes[l]!.get!.first.second.second.inflight ∧
        i < marks.length ∧ marks[i]! =
            (st'.nodes[l]!.get!.first.second.second.inflight.get! k, some k)
      | none => False)
    (hC : ¬ GSC pcall0 codec st src) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let e := maxEpoch st
    let l := gLeader st
    let ml := st'.nodes[l]!.get!.first.second
    let sent := st'.extra.first.first.sent
    let om := stateMerge (pcall0.second (epochCodec codec))
        st'.extra.second.priv e ml.ecert
    k ∈ ml.inflight ∧
    k ∈ ml.held ∧
    Dafny.IMap.Mem sent (ml.inflight.get! k, e) ∧
    (∃ x, (sent (ml.inflight.get! k, e)).get! = some x ∧
      (ml.held.get! k).1 ∈ ClientValueCodec.batchValues x) ∧
    (e > 0 ∧ om.isSome = true → ml.inflight.get! k ∉ om.get!.m) := by
  have hQ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy h1.1.1.2.1 h1.2.2.1
  have hGM :=
      good_lMerge wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 h3
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨d, ctx, l⟩
  · exact h2.1.elim
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hQ.1
  have hd : d = gLeader st := h2.1
  subst hd
  dsimp only at h4 hGM ⊢
  obtain ⟨hlen, hsome, hkin, hi, hmi⟩ := h4
  have hB := good_l_new_flight_b (hC := hC) wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx l, abs⟩
    (some q) src at_ cnt _ k i h1 h2 h3 ⟨hi, hmi⟩ ⟨hlen, hsome, hkin⟩
  have hCx := good_l_new_flight_c (hC := hC) wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx l, abs⟩ (some q) src at_ cnt _ k i h1 h2 h3 ⟨hi, hmi⟩
  dsimp only at hB hC
  obtain ⟨-, -, hkh, -, hm, hv⟩ := hB
  obtain ⟨-, -, hnm, -⟩ := hCx
  obtain ⟨-, -, hec, hom, hSE⟩ := hGM
  refine ⟨hkin, hkh, hm, hv, fun ⟨he, hs⟩ => ?_⟩
  leaf_norm at *; rw [hec] at hs ⊢
  rw [(hom he).2, hSE] at hs ⊢
  exact hnm

private theorem glf_query_at_leader {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce)
    (qy : Option Query) (q : Query) (y : NodeID)
    (h1 : ProofBuilder.QueryValidity crypto codec
      ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
        crypto codec pcall0) st tr.base qy)
    (h2 : match tr.base with
      | .local_ dest _ _ => dest < st.nodes.length ∧
          st.nodes[dest]!.isSome = true
      | .global _ => False)
    (h3 : match tr.base with | .local_ dest _ _ => dest =
                              y | .global _ => False)
    (h4 : qy = some q) :
    ((cVx (P1 := P1) (P2 := P2) (P4 := P4) (M := M) (Nonce := Nonce) wf).Qyp
      crypto codec pcall0) st y (EnumeratedNetwork.transitionEvent crypto tr.base) q := by
  have h := (query_at_local wf pcall0 cparams crypto codec st tr qy h1 h2).2
  subst h4
  cases tr with
  | mk base ext =>
    cases base with
    | global g => exact h3.elim
    | local_ dest a l =>
      simp only at h h3
      subst h3
      exact h

private theorem glf_stages_not5 {M P1 P2 P4 : Type}
    (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (src at_ : NodeID)
    (h1 : CurrentGoodAt wf pcall0 codec st src at_) (h2 : ¬ GS5 st src)
    (hC : ¬ GSC pcall0 codec st src) :
    CGSent wf st src ∧ CGFlight pcall0 codec st src at_ ∧
      CGWinFacts wf pcall0 codec st src at_ := by
  have h := h1.2.2.2.2.2.2.1
  simp only [CGStages, h2, hC, ↓reduceIte] at h
  exact h

private theorem fold_passes_aux (wf : Runtime.Message → Bool)
    (lg : SeqNum → Option ViewValue)
    (size : Nat) (s e' : SeqNum) (x : CoreAPI.Key) (v : Runtime.Message)
    (h1 : s < e' ∧ Dafny.IMap.Mem lg s ∧ (lg s).get! = some v)
    (h2 : ∃ cv ∈ ClientValueCodec.decodeBatch v,
      ClientValueCodec.keyOf cv = x ∧ x.1 < size ∧ wf cv.pay = true)
    (h3 : ((fold wf lg size s).done[x.1]!).length ≥ x.2) :
    ((fold wf lg size e').done[x.1]!).length > x.2 := by
  obtain ⟨hlt, hmem, hv⟩ := h1
  obtain ⟨cv, hcv, hk, hsz, hwf⟩ := h2
  simp only [ClientValueCodec.keyOf] at hk
  have hsrc : cv.src = x.1 := by rw [← hk]
  have hcnt : cv.cnt = x.2 := by rw [← hk]
  have hf1 : ((fold wf lg size (s + 1)).done[x.1]!).length > x.2 := by
    rw [fold_step]
    simp only [hmem, ↓reduceIte, hv, applyValue]
    rw [← hsrc, ← hcnt]
    exact foldl_passes wf size cv (hsrc ▸ hsz) hwf _ _ hcv (fold_size _ _ _ _)
      (by rw [hsrc, hcnt]; exact h3)
  have hfm := fold_monotone wf lg size (s + 1) e' (by unfold SeqNum at *; omega)
  dsimp only at hfm
  have := (hfm.2.2 x.1 hsz).1
  omega

theorem flight_exec_stale {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (src at_ : NodeID)
    (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_)
    (x : CoreAPI.Key)
    (h2 :
        (match tr.base with | .local_ dest _ _ => dest =
                             gLeader st | .global _ => False) ∧ ¬ GS5 st src)
    (h3 : let st' := nextState wf pcall0 cparams crypto codec st tr qy
      let mn := st.nodes[gLeader st]!.get!.first.second
      st'.nodes.length = st.nodes.length ∧
        st'.nodes[gLeader st]!.isSome = true ∧
      x ∈ mn.inflight ∧ mn.inflight.get! x <
        st'.nodes[gLeader st]!.get!.first.second.first.ledger.exec)
    (hC : ¬ GSC pcall0 codec st src) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    x.1 < issuers st ∧
    ExecutionLedger.expected st'.nodes[gLeader st]!.get!.first.second.first.ledger
      x.1 > x.2 := by
  intro st'
  have hInv : InvarHelper wf pcall0 codec st := h1.1.1.1
  have hNs : NodesOk wf st := hInv.2.2.2.1
  have hbase : GBase st src at_ := h1.2.1.1
  have hL : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨hbase.2.2.1, hbase.2.2.2.1⟩
  have hst := glf_stages_not5 (hC := hC) wf pcall0 codec st src at_ h1.2.1 h2.2
  dsimp only at h3
  obtain ⟨hlen3, hsome3, hfl, hlt⟩ := h3
  obtain ⟨hheld, -⟩ := hst.2.1.1 x hfl
  obtain ⟨hexs, hexx⟩ := hst.2.1.2.1 x hfl
  have hsub := (hInv.2.2.2.2.2.2.2.2.2.2.2.1 (gLeader st) hL x hheld).1
  have hwf := hInv.2.2.2.2.2.2.2.2.2.2.2.2.1 (gLeader st) hL x hheld
  obtain ⟨hlen, hsome, -, -, -, hinv', hext, -⟩ :=
    p2_pre wf pcall0 cparams crypto codec st tr qy src cnt at_ h1.1
  have hL' : gLeader st <
      (nextState wf pcall0 cparams crypto codec st tr qy).nodes.length ∧
      (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
          st]!.isSome = true :=
    ⟨hlen ▸ hL.1, hsome3⟩
  have hok' := (hinv'.2.2.2.1 (gLeader st) hL').1
  have hslot :
      HasSlot (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
      st]!.get!.first.second.first.ledger
      (st.nodes[gLeader st]!.get!.first.second.second.inflight.get! x) := by
    by_cases hlo : st.nodes[gLeader st]!.get!.first.second.second.inflight.get! x <
        (nextState wf pcall0 cparams crypto codec st tr qy).nodes[gLeader
            st]!.get!.first.second.first.ledger.low
    · exact Or.inr hlo
    · exact Or.inl (hok'.2.2.2.2.1 _ ⟨Nat.le_of_not_lt hlo, hlt⟩)
  have hq :=
      query_at_local wf pcall0 cparams crypto codec st tr qy h1.1.1.2.1 h1.2.2.1
  have hlog :=
    good_rec_log wf pcall0 cparams crypto codec st tr qy _ h1.2.2.1 hq.1
    (by
      obtain ⟨q, hqy⟩ := Option.isSome_iff_exists.mp hq.1
      subst hqy
      have hqp := glf_query_at_leader wf pcall0 cparams crypto codec st tr
        (some q) q (gLeader st) h1.1.1.2.1 h1.2.2.1 h2.1 rfl
      have h2a := h2.1
      cases tr with
      | mk base ext =>
        cases base with
        | global g => exact h2a.elim
        | local_ d c l =>
          have hd : d = gLeader st := h2a
          subst hd
          exact hqp) hInv ⟨gLeader st, hL'.1, hL'.2, hslot⟩
  obtain ⟨q, hqy⟩ := Option.isSome_iff_exists.mp hq.1
  have hqp :=
    glf_query_at_leader wf pcall0 cparams crypto codec st tr qy q (gLeader st)
    h1.1.1.2.1 h1.2.2.1 h2.1 hqy
  have hdec :=
    good_inflight_decided wf pcall0 cparams crypto codec st (gLeader st)
    _ q src at_ x hqp hL
    hInv ⟨hbase, h1.2.1.2.2.2.1, h2.2, hst.2.1⟩ hst.2.2 ⟨hfl, hheld⟩ hlog
  dsimp only at hdec
  obtain ⟨xv, hxv, hxm⟩ := hdec
  obtain ⟨hmem', hval'⟩ := hext _ hlog
  have hfa := good_fold_at wf st
    (nextState wf pcall0 cparams crypto codec st tr qy).extra.first.first.log
    x.1 (gLeader st) (st.nodes[gLeader st]!.get!.first.second.second.inflight.get! x)
      hNs ⟨hwf.1, hL⟩ hexs hext
  dsimp only at hfa
  have hp := fold_passes_aux wf
    (nextState wf pcall0 cparams crypto codec st tr qy).extra.first.first.log
    (issuers st) _ _ x xv
    ⟨hlt, hmem', by rw [hval', hxv]⟩
    ⟨_, ClientValueCodec.mem_decodeBatch_of_mem _ _ hxm, hsub, hwf.1, hwf.2⟩
    (le_trans hexx hfa.2)
  refine ⟨hwf.1, ?_⟩
  have he := hok'.2.2.2.2.2.2 x.1
    ((issuers_step wf pcall0 cparams crypto codec st tr qy).symm ▸ hwf.1)
  rw [he, issuers_step]
  exact hp

private theorem glf_front_old {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (src at_ : NodeID)
    (cnt : Counter) (k : CoreAPI.Key)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src)
    (h3 : match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False)
    (h4 : let st' := nextState wf pcall0 cparams crypto codec st tr qy
      let l := gLeader st
      match qy with
      | some q =>
        st'.nodes.length = st.nodes.length ∧ st'.nodes[l]!.isSome = true ∧
        k ∈ st'.nodes[l]!.get!.first.second.second.inflight ∧
            k ∈ st'.nodes[l]!.get!.first.second.second.held ∧
        (∀ i : Nat, 0 ≤ i ∧
          i < ((cCtx wf crypto codec tr q).first.second.proposed).length →
          ((cCtx wf crypto codec tr q).first.second.proposed)[i]! ≠
            (st'.nodes[l]!.get!.first.second.second.inflight.get! k, some k))
      | none => False)
    (hC : ¬ GSC pcall0 codec st src) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let ml := st'.nodes[gLeader st]!.get!.first.second
    ml.ledger.exec ≤ ml.inflight.get! k ∧
        ExecutionLedger.expected ml.ledger k.1 ≥ k.2 := by
  have hQ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy h1.1.1.2.1 h1.2.2.1
  have hCA := good_common_a wf pcall0 cparams crypto codec st tr qy src at_ cnt h1.1
      h1.2.1 h1.2.2.1
  have hPool :=
      good_l_pool wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 h3
  have hL : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨h1.2.1.1.2.2.1, h1.2.1.1.2.2.2.1⟩
  have hinv := h1.1.1.1
  have hst := glf_stages_not5 (hC := hC) wf pcall0 codec st src at_ h1.2.1 h2.2
  have hCG := counts_grow wf pcall0 cparams crypto codec st tr qy (gLeader st)
      hinv h1.1.1.2.1 hL
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hQ.1
  dsimp only at h4 hPool hCA hCG ⊢
  obtain ⟨hlen, hsome, hkin, hkh, hnm⟩ := h4
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hun, -⟩ :=
      hPool
  obtain ⟨-, -, -, -, -, -, hinv', -⟩ := hCA
  obtain ⟨-, hfl, hEq⟩ :=
      hun k ⟨hkin, fun ⟨i, _, hi, hmi⟩ => hnm i ⟨Nat.zero_le _, hi⟩ hmi⟩
  obtain ⟨hheld, -⟩ := hst.2.1.1 k hfl
  obtain ⟨hexs, hexx⟩ := hst.2.1.2.1 k hfl
  have hk1 : k.1 < issuers st := ((glf_inv hinv).2.2.2.2.1 _ hL k hheld).1
  have hgrow := hCG.2.2 k.1 hk1
  rw [hEq]
  refine ⟨?_, le_trans hexx hgrow⟩
  apply Nat.le_of_not_lt
  intro hlt
  have hfe := flight_exec_stale (hC := hC) wf pcall0 cparams crypto codec st _ (some q)
    src at_ cnt h1 k h2 ⟨hlen, hsome, hfl, hlt⟩
  have hL' : gLeader st <
      (nextState wf pcall0 cparams crypto codec st tr (some q)).nodes.length ∧
      (nextState wf pcall0 cparams crypto codec st tr
        (some q)).nodes[gLeader st]!.isSome = true := ⟨hlen ▸ hL.1, hsome⟩
  have hlv :=
      (liveInvar_at pcall0 codec _ (gLeader st) (glf_inv hinv').2.2.1 hL').2.1 k
      hkh
  exact absurd hlv (Nat.not_le.mpr hfe.2)

private theorem glf_front_new {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (src at_ : NodeID)
    (cnt : Counter) (k : CoreAPI.Key) (i : Nat)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src)
    (h3 : match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False)
    (h4 : let st' := nextState wf pcall0 cparams crypto codec st tr qy
      let l := gLeader st
      match qy with
      | some q =>
        let marks := (cCtx wf crypto codec tr q).first.second.proposed
        st'.nodes.length = st.nodes.length ∧ st'.nodes[l]!.isSome = true ∧
        k ∈ st'.nodes[l]!.get!.first.second.second.inflight ∧
        i < marks.length ∧ marks[i]! =
            (st'.nodes[l]!.get!.first.second.second.inflight.get! k, some k)
      | none => False)
    (hC : ¬ GSC pcall0 codec st src) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let ml := st'.nodes[gLeader st]!.get!.first.second
    ml.ledger.exec ≤ ml.inflight.get! k ∧
        ExecutionLedger.expected ml.ledger k.1 ≥ k.2 := by
  have hQ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy h1.1.1.2.1 h1.2.2.1
  have hOm :=
      glf_good_l_stepOm (hC := hC) wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 h3
  have hCA := good_common_a wf pcall0 cparams crypto codec st tr qy src at_ cnt h1.1
      h1.2.1 h1.2.2.1
  have hL : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨h1.2.1.1.2.2.1, h1.2.1.1.2.2.2.1⟩
  have hinv := h1.1.1.1
  have hCG := h1.2.1.2.2.2.2.2.2.1
  simp only [CGStages, h2.2, hC, ↓reduceIte] at hCG
  have hSent := hCG.1
  have hVote := h1.2.1.2.2.2.1
  have hStat := h1.2.1.1.2.2
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨d, ctx, l⟩
  · exact h2.1.elim
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hQ.1
  have hd : d = gLeader st := h2.1
  subst hd
  have hqyp := hQ.2
  dsimp only at h4 hqyp hOm hCA ⊢
  obtain ⟨hlen, hsome, hkin, hi, hmi⟩ := h4
  have hA := good_l_new_flight_a (hC := hC) wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx l, abs⟩ (some q) src at_ cnt _ k i h1 h2 h3 ⟨hi, hmi⟩
  dsimp only at hA
  obtain ⟨-, -, -, -, -, -, hfl, hcnt, -, -, -, -, hge, hnp, -, hnm, -, -⟩ := hA
  obtain ⟨-, -, hOmEq, hlx, hOmLow, -⟩ := hOm
  obtain ⟨-, -, -, -, -, -, hinv', -⟩ := hCA
  set st' := nextState wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx l, abs⟩ (some q)
    with hst'
  have hL' : gLeader st < st'.nodes.length ∧
      st'.nodes[gLeader st]!.isSome = true := ⟨hlen ▸ hL.1, hsome⟩
  have hkh := (hfl hkin).1
  have hk1 : k.1 < issuers st := by
    rw [← show issuers st' = issuers st from issuers_step _ _ _ _ _ _ _ _]
    exact ((glf_inv hinv').2.2.2.2.1 _ hL' k hkh).1
  refine ⟨?_, hcnt hk1⟩
  apply Nat.le_of_not_lt
  intro hlt
  set sl := st'.nodes[gLeader st]!.get!.first.second.second.inflight.get! k with hsl
  have hNO := ((glf_inv hinv').1 (gLeader st) hL').1
  obtain ⟨-, -, -, -, hlog', -⟩ := hNO
  have hHS : HasSlot st'.nodes[gLeader st]!.get!.first.second.first.ledger sl := by
    by_cases hlo : sl < st'.nodes[gLeader st]!.get!.first.second.first.ledger.low
    · exact Or.inr hlo
    · exact Or.inl (hlog' sl ⟨Nat.le_of_not_lt hlo, hlt⟩)
  have hRS : RecordedSomewhere st' sl := ⟨gLeader st, hL'.1, hL'.2, hHS⟩
  have hRL := good_rec_log wf pcall0 cparams crypto codec st
    ⟨.local_ (gLeader st) ctx l, abs⟩ (some q) sl hL rfl hqyp hinv hRS
  have hlow : sl ≥ st.nodes[gLeader st]!.get!.first.second.first.ledger.low :=
      le_trans hlx hge
  have hGD := good_decided wf pcall0 cparams crypto codec st (gLeader st) _ q
    sl hqyp hL hinv ⟨hVote, hStat⟩ hRL hlow
  dsimp only at hGD
  rcases hGD with ⟨hm, -⟩ | ⟨he, hall⟩
  · exact hnp ((hSent sl hlow).1 hm)
  · have hmE : st.nodes[gLeader st]!.get!.first.second.second.epoch = maxEpoch st :=
      le_antisymm ((maxEpoch_is st _ hL).1 _ hL) (Nat.le_of_not_lt h2.2)
    have hEc := ((glf_inv hinv).2.1 _ hL).2 (hmE ▸ he)
    rw [hmE] at hEc
    have hSP :=
        step_checks_pointwise wf pcall0 cparams crypto codec st _ _ q hqyp hL
    dsimp only at hSP
    have hc1 : edgeCheckEpoch q (maxEpoch st)
        st.nodes[gLeader st]!.get!.first.second.second.ecert () = true := by
      rw [hSP.1]; exact hEc.1
    have hc2 : edgeMerge q (maxEpoch st)
        st.nodes[gLeader st]!.get!.first.second.second.ecert =
        stateMerge (pcall0.second (epochCodec codec))
          st.extra.second.priv (maxEpoch st)
          st.nodes[gLeader st]!.get!.first.second.second.ecert := hSP.2.1 _ _
    rw [hOmEq] at hOmLow hnm
    have hin := hall st.nodes[gLeader st]!.get!.first.second.second.ecert
      ⟨hc1, hc2 ▸ hEc.2, by rw [hc2]; exact le_trans (hOmLow hEc.2) hlow⟩
    rw [hc2] at hin
    exact hnm ⟨hEc.2, hin⟩

theorem good_l_front {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src)
    (h3 : match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False)
    (hC : ¬ GSC pcall0 codec st src) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let l := gLeader st
    st'.nodes.length = st.nodes.length ∧ st'.nodes[l]!.isSome = true ∧
    let ml := st'.nodes[l]!.get!.first.second
    ∀ k, k ∈ ml.inflight → ml.ledger.exec ≤ ml.inflight.get! k ∧
        ExecutionLedger.expected ml.ledger k.1 ≥ k.2 := by
  have hQ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy h1.1.1.2.1 h1.2.2.1
  have hPool :=
      good_l_pool wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 h3
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hQ.1
  dsimp only at hPool ⊢
  obtain ⟨hlen, hsome, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      hfh, -, -⟩ := hPool
  refine ⟨hlen, hsome, fun k hk => ?_⟩
  by_cases hm : ∃ i : Nat, 0 ≤ i ∧
      i < ((cCtx wf crypto codec tr q).first.second.proposed).length ∧
      ((cCtx wf crypto codec tr q).first.second.proposed)[i]! =
        ((nextState wf pcall0 cparams crypto codec st tr (some q)).nodes[gLeader
          st]!.get!.first.second.second.inflight.get! k, some k)
  · obtain ⟨i, -, hi, hmi⟩ := hm
    exact glf_front_new (hC := hC) wf pcall0 cparams crypto codec st tr (some q) src at_
      cnt k i h1 h2 h3 ⟨hlen, hsome, hk, hi, hmi⟩
  · exact glf_front_old (hC := hC) wf pcall0 cparams crypto codec st tr (some q)
      src at_ cnt k h1 h2 h3 ⟨hlen, hsome, hk, hfh k hk, fun i ⟨_, hi⟩ hmi => hm
          ⟨i, Nat.zero_le _, hi, hmi⟩⟩

theorem good_l_stepOm {M P1 P2 P4 Nonce : Type} (wf : Runtime.Message → Bool)
    (pcall0 : PrePrivateCall M P1 P2 P4) (cparams : List (Option Parameters3))
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes (Message M))
    (st : State P1 P2 P4) (tr : Transition P1 P2 P4 Nonce) (qy : Option Query)
    (src at_ : NodeID) (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src)
    (h3 : match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False)
    (hC : ¬ GSC pcall0 codec st src) :
    qy.isSome = true ∧
    match qy with
    | some q =>
      let evt := (EnumeratedNetwork.transitionEvent crypto tr.base)
      let mn := st.nodes[gLeader st]!.get!.first.second
      let om := stepOm codec evt q
      stepLeads codec evt q = true ∧
      om = stateMerge (pcall0.second (epochCodec codec)) st.extra.second.priv
          (maxEpoch st) mn.ecert ∧
      mn.ledger.low ≤ mn.ledger.exec ∧
      (om.isSome = true → om.get!.low ≤ mn.ledger.low) ∧
      stepLimit codec evt q = win st
    | none => True :=
  glf_good_l_stepOm (hC := hC) wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 h3

theorem proposalAt_slots (props : List LogAPI.Proposal)
    (n : SeqNum) (h1 : n ∈ AbstractLog.slotsOf props) :
    (LogImplementation.proposalAt props n).isSome = true :=
  glf_proposalAt_slots props n h1

theorem lead_repro_covers {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (src at_ : NodeID)
    (cnt : Counter) (n : SeqNum)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src ∧
      (match tr.base with
       | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
       | .global _ => False))
    (h3 : CGWinFacts wf pcall0 codec st src at_ ∧ maxEpoch st > 0)
    (h4 : (lMerge pcall0 codec st).isSome = true ∧
        n ∈ (lMerge pcall0 codec st).get!.m)
    (h5 : st.nodes[gLeader st]!.get!.first.second.first.ledger.exec ≤ n ∧ n < win st)
    (h6 : n ∉ st.nodes[gLeader st]!.get!.first.second.second.proposed ∧
      n ∉ st.nodes[gLeader st]!.get!.first.second.first.ledger.log)
    (hC : ¬ GSC pcall0 codec st src) :
    qy.isSome = true ∧
    match qy with
    | some q => n ∈ AbstractLog.slotsOf
        (stepRepro codec (EnumeratedNetwork.transitionEvent crypto tr.base) q)
    | none => True := by
  have hQ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy h1.1.1.2.1 h1.2.2.1
  have hOm :=
      glf_good_l_stepOm (hC := hC) wf pcall0 cparams crypto codec st tr qy src at_ cnt h1
      ⟨h2.1, h2.2.1⟩ h2.2.2
  have hL : gLeader st < st.nodes.length ∧
      st.nodes[gLeader st]!.isSome = true := ⟨h1.2.1.1.2.2.1, h1.2.1.1.2.2.2.1⟩
  have hinv := h1.1.1.1
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨d, ctx, l⟩
  · exact h2.1.elim
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hQ.1
  refine ⟨rfl, ?_⟩
  have hd : d = gLeader st := h2.1
  subst hd
  have hqyp := hQ.2
  dsimp only at hqyp hOm ⊢
  obtain ⟨-, hLd, hOmEq, hlx, hOmLow, hLim⟩ := hOm
  have hmE : st.nodes[gLeader st]!.get!.first.second.second.epoch = maxEpoch st :=
    le_antisymm ((maxEpoch_is st _ hL).1 _ hL) (Nat.le_of_not_lt h2.2.1)
  have hOmL :
      stepOm codec (EnumeratedNetwork.transitionEvent crypto (.local_ (gLeader st) ctx l))
      q = lMerge pcall0 codec st := hOmEq
  have hFS :=
    good_fresh_slot_w wf pcall0 cparams crypto codec st (gLeader st) _ q hqyp hL
    (fun h => le_trans (hOmLow h) hlx)
  dsimp only at hFS
  have hStart := hFS.1
  obtain ⟨hWlow, hWhi⟩ := h3.1.1 ⟨h3.2, h4.1⟩
  have hEc := ((glf_inv hinv).2.1 _ hL).2 (hmE ▸ h3.2)
  rw [hmE] at hEc
  have hSP :=
      step_checks_pointwise wf pcall0 cparams crypto codec st _ _ q hqyp hL
  dsimp only at hSP
  have hc1 : edgeCheckEpoch q (maxEpoch st)
      st.nodes[gLeader st]!.get!.first.second.second.ecert () = true := by
    rw [hSP.1]; exact hEc.1
  have hc2 :
      edgeMerge q (maxEpoch st) st.nodes[gLeader st]!.get!.first.second.second.ecert =
      lMerge pcall0 codec st := hSP.2.1 _ _
  have hMC := merged_checks wf pcall0 cparams crypto codec st (gLeader st) _
    q (maxEpoch st)
    st.nodes[gLeader st]!.get!.first.second.second.ecert hqyp hL hinv ⟨hc1, hc2 ▸ h4.1⟩
  dsimp only at hMC
  rw [hc2] at hMC
  have hQP := query_parts wf pcall0 cparams crypto codec st _ _ q hqyp hL
  obtain ⟨-, -, -, -, -, -, hwk, -⟩ := hQP.2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, hrec, -⟩ := hQP.2.2.2.2.2.2.2.1
  have hnw : ¬ ReplicatedLogServiceImplementation.woken (mqy q) n =
      true := by
    simp only [ReplicatedLogServiceImplementation.woken, mqy_woken, mqy_recorded, hwk, hrec,
      Bool.or_eq_true, AbstractCoreReq.WokenAt]
    rintro (h | h)
    · exact h6.1 (by simpa using h)
    · exact h6.2 ((Dafny.Map.mem_iff_contains _ _).2 h)
  unfold stepRepro
  dsimp only
  rw [hOmL]
  simp only [hLd, h4.1, Bool.and_self, ↓reduceIte]
  rw [hStart, hLim]
  exact repro_covers _ _ _ _ _ _ _ n ⟨h5.1, hWhi n h4.2, h5.2, h4.2, hnw⟩
      (hMC n h4.2)

theorem good_l_flight_entries {M P1 P2 P4 Nonce : Type}
    (wf : Runtime.Message → Bool) (pcall0 : PrePrivateCall M P1 P2 P4)
    (cparams : List (Option Parameters3)) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes (Message M)) (st : State P1 P2 P4)
    (tr : Transition P1 P2 P4 Nonce) (qy : Option Query) (src at_ : NodeID)
    (cnt : Counter)
    (h1 : GoodStepCtx wf pcall0 cparams crypto codec st tr qy src cnt at_) (h2 :
      (match tr.base with | .local_ dest _ _ => dest =
                           gLeader st | .global _ => False) ∧
      ¬ GS5 st src)
    (h3 : match tr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False)
    (hC : ¬ GSC pcall0 codec st src) :
    let st' := nextState wf pcall0 cparams crypto codec st tr qy
    let e := maxEpoch st
    let l := gLeader st
    st'.nodes.length = st.nodes.length ∧ st'.nodes[l]!.isSome = true ∧
    let ml := st'.nodes[l]!.get!.first.second
    let sent := st'.extra.first.first.sent
    let om := stateMerge (pcall0.second (epochCodec codec))
        st'.extra.second.priv e ml.ecert
    ∀ k, k ∈ ml.inflight → k ∈ ml.held ∧
      Dafny.IMap.Mem sent (ml.inflight.get! k, e) ∧
      (∃ x, (sent (ml.inflight.get! k, e)).get! = some x ∧
      (ml.held.get! k).1 ∈ ClientValueCodec.batchValues x) ∧
      (e > 0 ∧ om.isSome = true → ml.inflight.get! k ∉ om.get!.m) := by
  have hQ :=
      query_at_local wf pcall0 cparams crypto codec st tr qy h1.1.1.2.1 h1.2.2.1
  have hPool :=
      good_l_pool wf pcall0 cparams crypto codec st tr qy src at_ cnt h1 h2 h3
  obtain ⟨base, abs⟩ := tr
  rcases base with g | ⟨d, ctx, l⟩
  · exact h2.1.elim
  obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hQ.1
  have hd : d = gLeader st := h2.1
  subst hd
  dsimp only at hPool ⊢
  obtain ⟨hlen, hsome, -, -, -, -, -, -, -, -, -, -, -, -, hP15, hP16, -, -, -,
      hP20, hP21, -⟩ := hPool
  refine ⟨hlen, hsome, fun k hk => ?_⟩
  by_cases hex : ∃ i : Nat, 0 ≤ i ∧
      i < ((cCtx wf crypto codec ⟨.local_ (gLeader st) ctx l, abs⟩
      q).first.second.proposed).length ∧
        ((cCtx wf crypto codec ⟨.local_ (gLeader st) ctx l, abs⟩
      q).first.second.proposed)[i]! =
        ((nextState wf pcall0 cparams crypto codec st
        ⟨.local_ (gLeader st) ctx l, abs⟩
          (some q)).nodes[gLeader st]!.get!.first.second.second.inflight.get! k,
          some k)
  · obtain ⟨i, -, hi, hmi⟩ := hex
    exact (good_l_flight_new (hC := hC) wf pcall0 cparams crypto codec st
      ⟨.local_ (gLeader st) ctx l, abs⟩
      (some q) src at_ cnt k i h1 h2 h3 ⟨hlen, hsome, hk, hi, hmi⟩).2
  · obtain ⟨hn2, hmi, heq⟩ := hP21 k ⟨hk, hex⟩
    have hkh := hP20 k hk
    exact (good_l_flight_old (hC := hC) wf pcall0 cparams crypto codec st
      ⟨.local_ (gLeader st) ctx l, abs⟩ (some q) src at_ cnt k h1 h2 h3
      ⟨hlen, hsome, hk, hmi, heq, hP15 k hn2, hkh, hP16 k ⟨hkh, hn2⟩⟩).2

end ReplicatedLogServiceRestriction
