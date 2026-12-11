import Lib4.Frontend.Transition

open Runtime (NodeID Time Signature)
open ProtocolDefinitions (SeqNum ViewProof)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace FrontendRemoveNetwork

theorem reachCreated_in (codec : Codec.Bytes FrontendAPI.Message)
    (pm : Finset EnumeratedNetwork.MessageEvent) (k : Key) (d : NodeID) (x : Nat) :
    x ∈ reachCreated codec pm k d ↔
      ∃ e, e ∈ pm ∧ e.dest = d ∧ e.src = k.1 ∧ reqKeyOf codec e.msg = some k ∧
        e.created = x := by
  simp [reachCreated, and_assoc]

theorem min_add_ (xs : Finset Nat) (ys : Finset Nat) (t : Nat)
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

theorem dl_get_q {K V : Type} [DecidableEq K] [Inhabited V]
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

theorem dl_honest_next {Nonce : Type} {crypto : Cryptosystem Nonce} {addr : EnumeratedNetwork.Addresses crypto.members}
    {codec : Codec.Bytes FrontendAPI.Message}
    {cparams : List (Option FrontendAPI.Parameters)}
    {st : FrontendNetwork.State} (tr : FrontendNetwork.Transition Nonce)
    (h : Invar crypto addr codec cparams st) (i : Nat) :
    HonestAt (nextSt crypto addr codec st tr).nodes i ↔ HonestAt st.nodes i := by
  have hI := invar_next crypto (addr := addr) codec cparams st tr h
  simp only at hI
  simp only [HonestAt, hI.2.1]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, (hI.2.2.1 i h1) ▸ h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, (hI.2.2.1 i h1).symm ▸ h2⟩

theorem dl_clocks_get (st : FrontendNetwork.State) (i : Nat) :
    (clocksOf st).get? i =
      if HonestAt st.nodes i then st.sched.donet.get? i else none := by
  simp [clocksOf, Dafny.Map.get?_filter]

theorem clocks_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (tr : FrontendNetwork.Transition Nonce)
    (h : Invar crypto addr codec cparams st) :
    let st' := nextSt crypto addr codec st tr
    if
      (match tr with | .local_ dest _ _ => HonestAt st.nodes dest
                      | .global _ => False) then
      clocksOf st' = AbstractFrontend.nextClocks (aState codec cparams st)
          (aTrans crypto addr codec cparams st tr)
    else
      clocksOf st' = clocksOf st := by
  intro st'
  have hN := net_step crypto (addr := addr) codec st tr h.2.2.2.1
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
    simp only [AbstractFrontend.nextClocks, aTrans_base]
    cases l with
    | timeout t =>
      simp only
      by_cases ht : t ≤ st.sched.time
      · have h5 := hN5 ht
        have hmem : dest ∈ (aState codec cparams st).extra.clocks ↔
            dest ∈ st.sched.donet := by
          show dest ∈ clocksOf st ↔ _
          simp [clocksOf, hhon]
        have hcond : (t ≤ (aState codec cparams st).time ∧
            (dest ∉ (aState codec cparams st).extra.clocks ∨
              ∃ h : dest ∈ (aState codec cparams st).extra.clocks,
                t > (aState codec cparams st).extra.clocks.get dest h)) ↔
            (dest ∉ st.sched.donet ∨ t > st.sched.donet.get! dest) := by
          have hT : (aState codec cparams st).time = st.sched.time := rfl
          have hg : ∀ hm : dest ∈ (aState codec cparams st).extra.clocks,
              (aState codec cparams st).extra.clocks.get dest hm =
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

theorem dl_opt_get {V : Type} [Inhabited V] (x : Option V)
    (h : x.isSome = true) : x.get h = x.get! := by
  cases x with
  | none => simp at h
  | some v => rfl

theorem dl_opt_mem_get {K V : Type} [Inhabited V] (m : K → Option V)
    (k : K) (r : Option V)
    (h : m k = r) : (Dafny.IMap.Mem m k ↔ r.isSome = true) ∧
    (∀ h : Dafny.IMap.Mem m k, Dafny.IMap.get m k h = r.get!) := by
  subst h
  refine ⟨Iff.rfl, fun hm => ?_⟩
  simp only [Dafny.IMap.get]
  exact dl_opt_get (m k) hm

theorem dl_aTrans_abs {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (tr : FrontendNetwork.Transition Nonce) :
    (aTrans crypto addr codec cparams st tr).abs.reach =
      reachOf codec (nextSt crypto addr codec st tr) ∧
    (aTrans crypto addr codec cparams st tr).abs.priv =
      Private.mk (nextSt crypto addr codec st tr).nodes
        (nextSt crypto addr codec st tr).sched.signed := by
  simp [aTrans, interpretTransition]

theorem dl_win (m t dl : Nat) (h1 : m ≤ t) (h2 : t ≤ m + dl + 1) :
    t ≤ m + dl + 1 ∧ m + dl ≤ t + dl := ⟨h2, by omega⟩

theorem dl_min_add_case (m t dl : Nat) : (if m < t then m else t) + dl =
      (if m + dl < t + dl then m + dl else t + dl) := by
  split_ifs <;> omega

theorem dl_reachOf_at
    (codec : Codec.Bytes FrontendAPI.Message)
    (st : FrontendNetwork.State) (k : Key) (d : NodeID) :
    reachOf codec st (k, d) =
      if HonestAt st.nodes d ∧
        (reachCreated codec st.sched.pendingm k d).card > 0 then
        some (Set_.min_ (reachCreated codec st.sched.pendingm k d) +
            st.sched.delay)
      else none := rfl

theorem stepped_interp {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (dest : Nat) (ctx : FrontendAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : Invar crypto addr codec cparams st)
    (hok : EnumeratedNetwork.TransitionOk st
        (.local_ dest ctx l : FrontendNetwork.Transition Nonce)) :
    AbstractFrontend.nextNodeLocal crypto (aState codec cparams st)
        (aTrans crypto addr codec cparams st (.local_ dest ctx l))
        (interpretNodeHelper st.nodes[dest]!.get!)
        (AbstractFrontend.notifiedAfter (privateCall crypto codec) crypto
          (aState codec cparams st) (aTrans crypto addr codec cparams st (.local_ dest ctx l))
          (interpretNodeHelper st.nodes[dest]!.get!)) =
      interpretNodeHelper (stepOwn crypto codec st (.local_ dest ctx l)).1 := by
  rw [← notified_eq crypto (addr := addr) codec cparams st dest ctx l h hok]
  cases l with
  | timeout t =>
    exact (node_next_timeout crypto (addr := addr) codec cparams st (.local_ dest ctx (.timeout t))
      h ⟨trivial, hok⟩ _).symm
  | interrupt =>
    exact (node_next_other crypto (addr := addr) codec cparams st (.local_ dest ctx .interrupt)
      h ⟨trivial, hok⟩ _).symm
  | message c s m p =>
    exact (node_next_other crypto (addr := addr) codec cparams st
      (.local_ dest ctx (.message c s m p)) h ⟨trivial, hok⟩ _).symm

theorem hown_mem (codec : Codec.Bytes FrontendAPI.Message)
    (n : FrontendImplementation.Node) (lo hi c d' : Nat)
    (h1 : lo ≤ c) (h2 : n.low ≤ c) (h3 : c < hi) (h4 : c ∈ n.issued)
    (h5 : d' ∈ n.params.replicas) :
    ownTx codec n.issued n.params.id c d' ∈
      ownTxs codec n.live n.params.id n.params.replicas lo hi := by
  rw [ownTxs_live]
  simp only [ownTxs, Finset.mem_image, Finset.mem_product, Finset.mem_filter,
    Finset.mem_range, List.mem_toFinset, Prod.exists]
  exact ⟨c, d', ⟨⟨h3, (ite_lt_le_iff _ _ _).2 ⟨h1, h2⟩, h4⟩, h5⟩, rfl⟩

theorem hownTo_mem (codec : Codec.Bytes FrontendAPI.Message)
    (n : FrontendImplementation.Node) (lo hi c d' : Nat)
    (h1 : lo ≤ c) (h2 : n.low ≤ c) (h3 : c < hi) (h4 : c ∈ n.issued) :
    ownTx codec n.issued n.params.id c d' ∈
      ownTxsTo codec n.live n.params.id lo hi d' := by
  rw [ownTxsTo_live]
  simp only [ownTxsTo, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  exact ⟨c, ⟨h3, (ite_lt_le_iff _ _ _).2 ⟨h1, h2⟩, h4⟩, rfl⟩

theorem below_dest {n : Nat} {t tx : Tx} (h : below n t.dest = some tx.dest) :
    tx.dest = t.dest ∧ t.dest < n := by
  unfold below at h
  split at h
  · next hlt => exact ⟨(Option.some.inj h).symm, hlt⟩
  · cases h

theorem step_sends_timeout {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (dest : Nat) (ctx : FrontendAPI.Context)
    (t : Time)
    (h : Invar crypto addr codec cparams st) (h1 : Codec.Invertible codec)
    (hok : EnumeratedNetwork.TransitionOk st
        (.local_ dest ctx (.timeout t) : FrontendNetwork.Transition Nonce)) :
    (∀ tx ∈ (stepOwn crypto codec st (.local_ dest ctx (.timeout t))).2,
      ∃ c, reqKeyOf codec tx.msg = some (dest, c) ∧
      AbstractFrontend.SendsOwn (privateCall crypto codec) crypto (aState codec cparams st)
        (aTrans crypto addr codec cparams st (.local_ dest ctx (.timeout t))) (dest, c) tx.dest) ∧
    (∀ k d', AbstractFrontend.SendsOwn (privateCall crypto codec) crypto (aState codec cparams st)
        (aTrans crypto addr codec cparams st (.local_ dest ctx (.timeout t))) k d' →
      k.1 = dest ∧ (d' < st.nodes.length →
        ∃ tx ∈ (stepOwn crypto codec st (.local_ dest ctx (.timeout t))).2,
          tx.dest = d' ∧ reqKeyOf codec tx.msg = some k)) := by
  obtain ⟨-, hid, hdur, -, hdom, hsubn, -, -, -, hrep⟩ := h.1 dest ⟨hok.1, hok.2.1⟩
  have hb := aTrans_base (addr := addr) crypto codec cparams st dest ctx (.timeout t)
  have hA : (aState codec cparams st).nodes[dest]!.get! =
      interpretNodeHelper st.nodes[dest]!.get! :=
    (a_nodeAt codec cparams st dest).2.2 ⟨hok.1, hok.2.1⟩
  have hsys := stepInput_netSys crypto st (.local_ dest ctx (.timeout t))
  generalize hN : st.nodes[dest]!.get! = node at *
  have hTD : AbstractFrontend.TicksDue (aState codec cparams st)
      (aTrans crypto addr codec cparams st (.local_ dest ctx (.timeout t)))
      (interpretNodeHelper node) ↔
      FrontendImplementation.idle node = false ∧
      node.sent + node.params.duration <
        (if t > node.time then t else node.time) := by
    simp only [AbstractFrontend.TicksDue, hb]
    have hdur' : (aState codec cparams st).extra.params.duration =
        node.params.duration := hdur.symm
    rw [hdur']
    constructor
    · rintro ⟨hc, -, hs⟩
      refine ⟨?_, hs⟩
      have : node.submitted > 0 := hc
      simp only [FrontendImplementation.idle, beq_eq_false_iff_ne, ne_eq]
      exact Nat.pos_iff_ne_zero.1 this
    · rintro ⟨hc, hs⟩
      refine ⟨?_, hok.2.2, hs⟩
      show node.submitted > 0
      simp only [FrontendImplementation.idle, beq_eq_false_iff_ne, ne_eq] at hc
      exact Nat.pos_of_ne_zero hc
  have hSO : ∀ k d', AbstractFrontend.SendsOwn (privateCall crypto codec) crypto (aState codec cparams st)
      (aTrans crypto addr codec cparams st (.local_ dest ctx (.timeout t))) k d' ↔
      k.1 = dest ∧ (AbstractFrontend.TicksDue (aState codec cparams st)
          (aTrans crypto addr codec cparams st (.local_ dest ctx (.timeout t)))
          (interpretNodeHelper node) ∧
        node.notified ≤ k.2 ∧ node.low ≤ k.2 ∧ k.2 < node.submitted ∧
        d' ∈ node.params.replicas) := by
    intro k d'
    have hpr : (aState codec cparams st).extra.params.replicas =
        node.params.replicas := hrep.symm
    simp only [AbstractFrontend.SendsOwn, hb]
    rw [hA, hpr]
    try simp only [not_true_eq_false, false_and, false_or]
    try rfl
  have hT := handle_timeout codec node
    (stepInput crypto st (.local_ dest ctx (.timeout t))) hsys rfl t rfl
    node.notified
  have htxs : (stepOwn crypto codec st (.local_ dest ctx (.timeout t))).2 =
      if FrontendImplementation.idle node = true then ∅ else
      if (decide (node.sent + node.params.duration <
          (if t > node.time then t else node.time)) &&
          decide (node.notified < node.submitted)) = true then
        routed (below st.nodes.length)
          (ownTxs codec node.live node.params.id node.params.replicas (node.notified)
            (node.notified + (node.submitted - node.notified)))
      else ∅ := by
    show (FrontendImplementation.ownStep codec st.nodes[dest]!.get!
      (stepInput crypto st (.local_ dest ctx (.timeout t)))
      st.nodes[dest]!.get!.notified).2 = _
    rw [hN, hT]
    split <;> rfl
  rw [htxs]
  refine ⟨fun tx htx => ?_, fun k d'' hk => ?_⟩
  · by_cases hi : FrontendImplementation.idle node = true
    · rw [ite_eq_left hi] at htx; exact absurd htx (Finset.notMem_empty _)
    rw [ite_eq_right hi] at htx
    by_cases hc : (decide (node.sent + node.params.duration <
          (if t > node.time then t else node.time)) &&
          decide (node.notified < node.submitted)) = true
    swap
    · rw [ite_eq_right hc] at htx; exact absurd htx (Finset.notMem_empty _)
    rw [ite_eq_left hc] at htx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨t', ht', hr, hm, -⟩ := (mem_routed _ _ _).1 htx
    obtain ⟨c, hc1, hc2, hc3, -, hdt, he⟩ :=
      mem_ownTxs_live codec _ _ _ _ _ t' ht'
    refine ⟨c, ?_, ?_⟩
    · rw [hm, he]
      simp only [ownTx]
      rw [hid]
      exact (reqMsg_dec codec h1 _ dest c).2
    · rw [hSO]
      refine ⟨rfl, hTD.2 ⟨by simpa using hi, hc.1⟩, hc1, hc2, ?_,
        (below_dest hr).1 ▸ hdt⟩
      rw [Nat.add_sub_cancel' (Nat.le_of_lt hc.2)] at hc3
      exact hc3
  · rw [hSO] at hk
    obtain ⟨hk1, htd, he, hlo, hsub, hdr⟩ := hk
    refine ⟨hk1, fun hd' => ?_⟩
    generalize d'' = d' at *
    obtain ⟨hni, hdue⟩ := hTD.1 htd
    have hc : k.2 ∈ node.issued := (hdom k.2).2 (Nat.lt_of_lt_of_le hsub hsubn)
    refine ⟨ownTx codec node.issued dest k.2 d', ?_, rfl, ?_⟩
    · rw [ite_eq_right (by simp [hni])]
      have hcond : (decide (node.sent + node.params.duration <
          (if t > node.time then t else node.time)) &&
          decide (node.notified < node.submitted)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hdue, Nat.lt_of_le_of_lt he hsub⟩
      rw [ite_eq_left hcond]
      apply hroute_mem _ _ _ _ hd'
      rw [← hid]
      apply hown_mem _ _ _ _ _ _ he hlo _ hc hdr
      rw [Nat.add_sub_cancel' (Nat.le_trans he (Nat.le_of_lt hsub))]
      exact hsub
    · simp only [ownTx]
      rw [(reqMsg_dec codec h1 _ dest k.2).2, ← hk1]

theorem step_sends_other {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (dest : Nat) (ctx : FrontendAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hlt : ∀ t, l ≠ .timeout t)
    (h : Invar crypto addr codec cparams st) (h1 : Codec.Invertible codec)
    (hok : EnumeratedNetwork.TransitionOk st
        (.local_ dest ctx l : FrontendNetwork.Transition Nonce)) :
    (∀ tx ∈ (stepOwn crypto codec st (.local_ dest ctx l)).2,
      ∃ c, reqKeyOf codec tx.msg = some (dest, c) ∧
      AbstractFrontend.SendsOwn (privateCall crypto codec) crypto (aState codec cparams st)
        (aTrans crypto addr codec cparams st (.local_ dest ctx l)) (dest, c) tx.dest) ∧
    (∀ k d', AbstractFrontend.SendsOwn (privateCall crypto codec) crypto (aState codec cparams st)
        (aTrans crypto addr codec cparams st (.local_ dest ctx l)) k d' →
      k.1 = dest ∧ (d' < st.nodes.length →
        ∃ tx ∈ (stepOwn crypto codec st (.local_ dest ctx l)).2,
          tx.dest = d' ∧ reqKeyOf codec tx.msg = some k)) := by
  obtain ⟨hsz, hid, -, -, hdom, hsubn, -, -, -⟩ := h.1 dest ⟨hok.1, hok.2.1⟩
  have hb := aTrans_base (addr := addr) crypto codec cparams st dest ctx l
  have hA : (aState codec cparams st).nodes[dest]!.get! =
      interpretNodeHelper st.nodes[dest]!.get! :=
    (a_nodeAt codec cparams st dest).2.2 ⟨hok.1, hok.2.1⟩
  have hnext := stepped_interp crypto (addr := addr) codec cparams st dest ctx l h hok
  have hsys := stepInput_netSys crypto st (.local_ dest ctx l)
  have hpr : (aTrans crypto addr codec cparams st (.local_ dest ctx l)).abs.primary =
      FrontendImplementation.primary st.nodes[dest]!.get! := rfl
  have hSO : ∀ k d', AbstractFrontend.SendsOwn (privateCall crypto codec) crypto (aState codec cparams st)
      (aTrans crypto addr codec cparams st (.local_ dest ctx l)) k d' ↔
      k.1 = dest ∧ (st.nodes[dest]!.get!.submitted ≤ k.2 ∧
        st.nodes[dest]!.get!.low ≤ k.2 ∧
        k.2 < (stepOwn crypto codec st (.local_ dest ctx l)).1.submitted ∧
        d' = FrontendImplementation.primary st.nodes[dest]!.get!) := by
    intro k d'
    cases l with
    | timeout t => exact absurd rfl (hlt t)
    | _ =>
      simp only [AbstractFrontend.SendsOwn, hb, AbstractFrontend.TicksDue]
      rw [hA, hnext, hpr]
      simp only [not_false_eq_true, true_and, false_and, or_false]
      rfl
  have hev : ∀ t, (stepInput crypto st (.local_ dest ctx l)).evt ≠
      .timeout t := by
    intro t ht
    cases l with
    | timeout t' => exact hlt t' rfl
    | _ => cases ht
  generalize hE : FrontendImplementation.notifiedOf st.nodes[dest]!.get!
    (stepInput crypto st (.local_ dest ctx l))
    (FrontendImplementation.collectEvt codec st.nodes[dest]!.get!
      (stepInput crypto st (.local_ dest ctx l))) = E
  have hH := handle_other codec st.nodes[dest]!.get!
    (stepInput crypto st (.local_ dest ctx l)) hsys rfl hev E
  have hshape : stepOwn crypto codec st (.local_ dest ctx l) =
      FrontendImplementation.ownStep codec st.nodes[dest]!.get!
        (stepInput crypto st (.local_ dest ctx l)) E := by rw [← hE]; rfl
  rw [hshape] at hSO ⊢
  rw [hH] at hSO ⊢
  have hctx : (stepInput crypto st (.local_ dest ctx l)).ctx = ctx := rfl
  rw [hctx] at hSO ⊢
  obtain ⟨f1, -, -, f4, f5, f6, -, f8⟩ := issueStep_fields st.nodes[dest]!.get!
    ctx (stepInput crypto st (.local_ dest ctx l)).evt
  have hdom1 := f8 hdom
  generalize issued1 st.nodes[dest]!.get! ctx
    (stepInput crypto st (.local_ dest ctx l)).evt = n1 at *
  have hsub1 : n1.submitted ≤ n1.nextCounter := by
    rw [f4]; exact Nat.le_trans hsubn f6
  have hfin := submitFinal_le n1 E (budget1 n1) hsub1
  have hsubq : ∀ x : FrontendImplementation.Node × TxBuf,
      x = (if submitFinal n1 E (budget1 n1) > n1.submitted then
        FrontendImplementation.prune
          { n1 with submitted := submitFinal n1 E (budget1 n1),
                    time := (if stepTime st dest > n1.time then stepTime st dest
                      else n1.time),
                    sent := if E == n1.submitted then
                      (if stepTime st dest > n1.time then stepTime st dest
                        else n1.time) else n1.sent } E
      else FrontendImplementation.prune
        { n1 with submitted := submitFinal n1 E (budget1 n1) }
        E, x.2) →
      x.1.submitted = submitFinal n1 E (budget1 n1) := by
    intro x hx
    rw [hx]
    split <;> rfl
  rw [hsubq _ rfl] at hSO
  generalize submitFinal n1 E (budget1 n1) = fin at *
  dsimp only
  refine ⟨fun tx htx => ?_, fun k d' hk => ?_⟩
  · obtain ⟨t', ht', hr, hm, -⟩ := (mem_routed _ _ _).1 htx
    obtain ⟨c, hc1, hc2, hc3, -, hdt, he⟩ :=
      mem_ownTxsTo_live codec _ _ _ _ _ t' ht'
    refine ⟨c, ?_, ?_⟩
    · rw [hm, he]
      simp only [ownTx]
      rw [show n1.params.id = dest from f1 ▸ hid]
      exact (reqMsg_dec codec h1 _ dest c).2
    · rw [hSO]
      exact ⟨rfl, f4 ▸ hc1, f5 ▸ hc2, hc3, (below_dest hr).1.trans hdt⟩
  · rw [hSO] at hk
    obtain ⟨hk1, hs1, hl1, hs2, hdp⟩ := hk
    refine ⟨hk1, fun hd' => ?_⟩
    have hc : k.2 ∈ n1.issued := (hdom1 k.2).2 (Nat.lt_of_lt_of_le hs2 hfin)
    refine ⟨ownTx codec n1.issued dest k.2 d', ?_, rfl, ?_⟩
    · apply hroute_mem _ _ _ _ hd'
      have e : n1.params.id = dest := f1 ▸ hid
      have hm := hownTo_mem codec n1 _ _ _ d' (f4 ▸ hs1) (f5 ▸ hl1) hs2 hc
      rw [hdp] at hm ⊢
      simpa only [e] using hm
    · simp only [ownTx]
      rw [(reqMsg_dec codec h1 _ dest k.2).2, ← hk1]

theorem step_sends {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (dest : Nat) (ctx : FrontendAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : Invar crypto addr codec cparams st) (h1 : Codec.Invertible codec)
    (hok : EnumeratedNetwork.TransitionOk st
        (.local_ dest ctx l : FrontendNetwork.Transition Nonce)) :
    (∀ tx ∈ (stepOwn crypto codec st (.local_ dest ctx l)).2,
      ∃ c, reqKeyOf codec tx.msg = some (dest, c) ∧
      AbstractFrontend.SendsOwn (privateCall crypto codec) crypto (aState codec cparams st)
        (aTrans crypto addr codec cparams st (.local_ dest ctx l)) (dest, c) tx.dest) ∧
    (∀ k d', AbstractFrontend.SendsOwn (privateCall crypto codec) crypto (aState codec cparams st)
        (aTrans crypto addr codec cparams st (.local_ dest ctx l)) k d' →
      k.1 = dest ∧ (d' < st.nodes.length →
        ∃ tx ∈ (stepOwn crypto codec st (.local_ dest ctx l)).2,
          tx.dest = d' ∧ reqKeyOf codec tx.msg = some k)) := by
  cases l with
  | timeout t => exact step_sends_timeout crypto (addr := addr) codec cparams st dest ctx t h h1 hok
  | interrupt =>
    exact step_sends_other crypto (addr := addr) codec cparams st dest ctx _
      (fun t h => by cases h) h h1 hok
  | message c s m p =>
    exact step_sends_other crypto (addr := addr) codec cparams st dest ctx _
      (fun t h => by cases h) h h1 hok

theorem stepHandle_txs {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes FrontendAPI.Message)
    (st : FrontendNetwork.State) (dest : Nat) (ctx : FrontendAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (tx : Tx) :
    tx ∈ (stepHandle crypto codec st (.local_ dest ctx l)).2 ↔
      tx ∈ (stepOwn crypto codec st (.local_ dest ctx l)).2 ∨
      tx ∈ routed (below st.nodes.length) (replyBuf codec st.nodes[dest]!.get!
        (stepInput crypto st (.local_ dest ctx l))) := by
  rw [stepHandle_eq]; exact Finset.mem_union

theorem replyTx_keys (codec : Codec.Bytes FrontendAPI.Message)
    (h1 : Codec.Invertible codec) (id : NodeID) (ep : Nat)
    (kr : FrontendAPI.Key × Runtime.Message) :
    reqKeyOf codec (replyTx codec id ep kr).msg = none ∧
    repKeyOf codec (replyTx codec id ep kr).msg = some (id, kr.1.1, kr.1.2) := by
  simp [replyTx, reqKeyOf, repKeyOf, repRaw, decodes codec _ h1]

theorem replyBuf_routed (codec : Codec.Bytes FrontendAPI.Message)
    (node0 : FrontendImplementation.Node)
    (rt : NodeRuntime.Input TxBuf FrontendAPI.Context LazySignature)
    (n : Nat) (tx : Tx) (h : tx ∈ routed (below n) (replyBuf codec node0 rt)) :
    ∃ kr, tx = replyTx codec node0.params.id (rt.ctx.epoch ()) kr ∧ kr.1.1 < n ∧
      FrontendImplementation.skipsReplies node0 rt = false ∧
      (kr ∈ rt.ctx.results () ∨ FrontendImplementation.rereply codec
        node0.params.size rt.sys.verify node0.kept rt.evt = some kr) := by
  obtain ⟨t', ht', hr, hm, hsg⟩ := (mem_routed _ _ _).1 h
  have hd : t'.dest = tx.dest ∧ t'.dest < n := by
    unfold below at hr; split at hr
    · next hlt => exact ⟨Option.some.inj hr, hlt⟩
    · cases hr
  obtain ⟨hs, hk⟩ := replyBuf_mem codec _ _ t' ht'
  have hk' : ∃ kr, t' = replyTx codec node0.params.id (rt.ctx.epoch ()) kr ∧
      (kr ∈ rt.ctx.results () ∨ FrontendImplementation.rereply codec
        node0.params.size rt.sys.verify node0.kept rt.evt = some kr) := by
    rcases hk with ⟨kr, hkr, e⟩ | ⟨kr, hkr, e⟩
    · exact ⟨kr, e, Or.inl hkr⟩
    · exact ⟨kr, e, Or.inr hkr⟩
  obtain ⟨kr, e, hkr⟩ := hk'
  refine ⟨kr, ?_, ?_, hs, hkr⟩
  · obtain ⟨d, m, sg⟩ := tx
    simp only at hm hsg hd
    rw [hm, hsg, ← hd.1, e]
  · have := hd.2; rw [e] at this; exact this

theorem removed_delivers {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State)
    (tr : FrontendNetwork.Transition Nonce) (k : Key) (d : NodeID)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (h3 : (match tr with | .local_ _ _ (.message ..) => True | _ => False) ∧
      EnumeratedNetwork.TransitionOk st tr)
    (h4 : removed tr ∈ st.sched.pendingm ∧ (removed tr).dest = d ∧
      (removed tr).src = k.1 ∧ reqKeyOf codec (removed tr).msg = some k) :
    AbstractFrontend.DeliversAt (privateCall crypto codec) crypto
      (aState codec cparams st) (aTrans crypto addr codec cparams st tr) k d := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact h3.1.elim
  cases l with
  | message created src msg presigs =>
    obtain ⟨-, hok⟩ := h3
    obtain ⟨hin, hdd, hsrc, hkey⟩ := h4
    simp only [removed] at hin hdd hsrc hkey
    have hpend := h2.2.2.2.2.1 h1
    have hhon := hpend.2.1 _ hin
    have hform := hpend.2.2 _ ⟨hin, by simp [hkey]⟩
    simp only [hkey, Option.get!_some] at hform hhon
    obtain ⟨hk1, hform⟩ := hform
    simp only [reqKeyOf] at hkey
    split at hkey
    next s raw hdec =>
      split at hkey
      next cnt pay hraw =>
        simp only [Option.some.injEq] at hkey
        subst hkey
        simp only [hdec] at hform
        cases presigs with
        | nil =>
          have := congrArg List.length hform
          simp [EnumeratedNetwork.presigsMessages] at this
        | cons p rest =>
          cases rest with
          | cons q rest' =>
            have := congrArg List.length hform
            simp [EnumeratedNetwork.presigsMessages] at this
          | nil =>
            have hp : p.1 = raw := by
              simpa [EnumeratedNetwork.presigsMessages, Dafny.Seq.gen] using hform
            have hsig : EnumeratedNetwork.Envelope.mk src raw ∈ st.sched.signed := by
              have := h2.2.1.2.2 _ 0 ⟨hin, by simp [EnumeratedNetwork.presigsMessages]⟩
              simpa [EnumeratedNetwork.presigsMessages, Dafny.Seq.gen, hp] using this
            simp only [hsrc] at hhon
            simp only [AbstractFrontend.DeliversAt, aTrans_base,
                EnumeratedNetwork.transitionEvent]
            refine ⟨hdd, ?_⟩
            have hval : validateRequest crypto codec
                (Private.mk st.nodes st.sched.signed) d msg
                (EnumeratedNetwork.signMessages crypto [p] src) =
                some ((s, cnt), ClientValueCodec.encode
                  { src := s, cnt := cnt, pay := pay },
                  RuntimeLibrary.packPair msg
                    (crypto.sig (src, raw, p.2))) := by
              have hs1 : s = src := hsrc ▸ rfl
              subst hs1
              have hlt : ¬ s ≥ st.nodes.length := Nat.not_le.mpr hhon.1
              have hver :
                  verifier crypto (Private.mk st.nodes st.sched.signed) s raw
                  (crypto.sig (s, raw, p.2)) () = true := by
                simp only [verifier, EnumeratedNetwork.nodeVerify_eq_true_iff,
                  EnumeratedNetwork.verify, decide_eq_true_eq]
                exact ⟨by rw [honestNodes_length]; exact hhon.1, ⟨p.2, rfl⟩,
                  fun _ => hsig⟩
              have hsm : EnumeratedNetwork.signMessages crypto [p] s =
                  [crypto.sig (s, raw, p.2)] := by
                simp [EnumeratedNetwork.signMessages, Dafny.Seq.gen, hp]
              rw [hsm]
              simp [validateRequest, hdec, hraw, hlt, hver]
            have hpriv : (aState codec cparams st).extra.priv =
                Private.mk st.nodes st.sched.signed := rfl
            simp only [privateCall]
            rw [hpriv, hval]
            exact ⟨rfl, hsrc ▸ rfl⟩
      · simp at hkey
    · simp at hkey
  | _ => exact h3.1.elim

theorem reach_next_at {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State)
    (tr : FrontendNetwork.Transition Nonce) (kd : Key × NodeID)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (h3 : match tr with | .local_ dest _ _ => HonestAt st.nodes dest
                         | .global _ => False) :
    let st' := nextSt crypto addr codec st tr
    let r := AbstractFrontend.reachAt (privateCall crypto codec) crypto
      (aState codec cparams st) (aTrans crypto addr codec cparams st tr) kd
    (Dafny.IMap.Mem (reachOf codec st') kd ↔ r.isSome = true) ∧
    (∀ h : Dafny.IMap.Mem (reachOf codec st') kd,
      Dafny.IMap.get (reachOf codec st') kd h = r.get!) := by
  intro st' r
  apply dl_opt_mem_get
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact h3.elim
  obtain ⟨k, d⟩ := kd
  simp only at h3
  have hb := aTrans_base (addr := addr) crypto codec cparams st dest ctx l
  have habs := (dl_aTrans_abs (addr := addr) crypto codec cparams st (.local_ dest ctx l)).1
  have hH := dl_honest_next (.local_ dest ctx l) h2
  have hI := invar_next crypto (addr := addr) codec cparams st (.local_ dest ctx l) h2
  simp only at hI
  have hN := net_step crypto (addr := addr) codec st (.local_ dest ctx l) h2.2.2.2.1
  simp only at hN
  have hPS := pending_step crypto (addr := addr) codec st (.local_ dest ctx l) h2.2.2.2.1
  simp only at hPS
  have hreach : (aState codec cparams st).extra.reach = reachOf codec st := rfl
  simp only [r, AbstractFrontend.reachAt]
  rw [habs, Dafny.IMap.dite_mem_get, hreach]
  have hSS : ∀ hok : EnumeratedNetwork.TransitionOk st
      (.local_ dest ctx l : FrontendNetwork.Transition Nonce), _ :=
    fun hok => step_sends crypto (addr := addr) codec cparams st dest ctx l h2 h1 hok
  simp only [st'] at *
  generalize hS' : nextSt crypto addr codec st (.local_ dest ctx l) = S' at *
  have htime : S'.sched.time = st.sched.time := by
    rw [hN.2.1, ite_eq_right (fun h => by cases h.1)]
  have hdel : S'.sched.delay = st.sched.delay := hPS.1
  by_cases hd : HonestAt st.nodes d
  swap
  · rw [dl_reachOf_at, ite_eq_right (fun h => hd ((hH d).1 h.1))]
    have : ¬ (d < (aState codec cparams st).nodes.length ∧
        (aState codec cparams st).nodes[d]!.isSome = true) := by
      rw [a_nodes_length, a_nodes_getElem!]
      rintro ⟨h1, h2⟩
      exact hd ⟨h1, by rwa [Option.isSome_map] at h2⟩
    rw [honestNode_iff_guard, ite_eq_left this]
  have hdA : d < (aState codec cparams st).nodes.length ∧
      (aState codec cparams st).nodes[d]!.isSome = true := by
    rw [a_nodes_length, a_nodes_getElem!]
    exact ⟨hd.1, by rw [Option.isSome_map]; exact hd.2⟩
  rw [honestNode_iff_guard, ite_eq_right (not_not.mpr hdA)]
  have hd' : HonestAt S'.nodes d := (hH d).2 hd
  have hT : (aState codec cparams st).time = st.sched.time := rfl
  have hDl : (aState codec cparams st).delay = st.sched.delay := rfl
  have hSt : (aState codec cparams st).stable = st.sched.stable := rfl
  have hInv' := hI.1
  by_cases hdv :
    AbstractFrontend.DeliversAt (privateCall crypto codec) crypto
    (aState codec cparams st)
      (aTrans crypto addr codec cparams st (.local_ dest ctx l)) k d
  · rw [ite_eq_left hdv]
    by_cases hc : (reachCreated codec S'.sched.pendingm k d).card > 0
    · have hv : reachOf codec S' (k, d) =
          some (Set_.min_ (reachCreated codec S'.sched.pendingm k d) +
              S'.sched.delay) := by
        rw [dl_reachOf_at, ite_eq_left ⟨hd', hc⟩]
      simp only [Dafny.IMap.Mem, Dafny.IMap.get, hv, Option.isSome_some,
        Option.get_some, ↓reduceDIte]
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hc
      have hm := (Set_.min_le_and_mem _ x hx).2
      obtain ⟨e, he, hed, -, -, hec⟩ := (reachCreated_in codec _ k d _).1 hm
      have h1' := hInv'.2.1.2.1 e he
      have h2' := (hInv'.2.2.2.2.1 h1).1 e ⟨he, by rw [hed]; exact hd'.1⟩
      rw [htime, hdel, hec] at h2'
      rw [htime, hec] at h1'
      rw [ite_eq_left (by rw [hT, hDl, hdel]; exact dl_win _ _ _ h1' h2')]
    · have hv : reachOf codec S' (k, d) = none := by
        rw [dl_reachOf_at, ite_eq_right (fun h => hc h.2)]
      simp only [Dafny.IMap.Mem, hv, Option.isSome_none,
          Bool.false_eq_true, ↓reduceDIte]
  · rw [ite_eq_right hdv]
    have hokS :
        AbstractFrontend.SendsOwn (privateCall crypto codec) crypto (aState codec cparams st)
          (aTrans crypto addr codec cparams st (.local_ dest ctx l)) k d →
        EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.local_ dest ctx l :
          FrontendNetwork.Transition Nonce) := by
      intro hso
      cases l with
      | timeout t =>
        refine ⟨h3.1, h3.2, ?_⟩
        simp only [AbstractFrontend.SendsOwn, hb, AbstractFrontend.TicksDue,
          not_true_eq_false, false_and, false_or] at hso
        exact hso.2.1.2.1
      | interrupt => exact ⟨h3.1, h3.2, trivial⟩
      | message c s m p => exact ⟨h3.1, h3.2, trivial⟩
    have hsub : ∀ x, x ∈ reachCreated codec st.sched.pendingm k d →
        x ∈ reachCreated codec S'.sched.pendingm k d := by
      intro x hx
      obtain ⟨e, he, hed, hes, hek, hec⟩ := (reachCreated_in codec _ k d x).1 hx
      refine (reachCreated_in codec _ k d x).2
          ⟨e, hPS.2.1 e ⟨he, ?_⟩, hed, hes, hek, hec⟩
      rintro ⟨hm, rfl⟩
      cases l with
      | message c s m p =>
        exact hdv (removed_delivers crypto (addr := addr) codec cparams st _ k d h1 h2
          ⟨trivial, ⟨h3.1, h3.2, trivial⟩⟩ ⟨he, hed, hes, hek⟩)
      | _ => exact hm.elim
    have hsup : ∀ x, x ∈ reachCreated codec S'.sched.pendingm k d →
        x ∈ reachCreated codec st.sched.pendingm k d ∨
          ((aState codec cparams st).stable = true ∧
            AbstractFrontend.SendsOwn (privateCall crypto codec) crypto (aState codec cparams st)
                (aTrans crypto addr codec cparams st (.local_ dest ctx l)) k d ∧
            x = st.sched.time) := by
      intro x hx
      obtain ⟨e, he, hed, hes, hek, hec⟩ := (reachCreated_in codec _ k d x).1 hx
      by_cases hin : e ∈ st.sched.pendingm
      · exact Or.inl
            ((reachCreated_in codec _ k d x).2 ⟨e, hin, hed, hes, hek, hec⟩)
      · right
        have hok :
            EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.local_ dest ctx l :
            FrontendNetwork.Transition Nonce) := by
          by_contra hnok
          exact hin (hPS.2.2.2.1 (fun h => hnok h.2) he)
        obtain ⟨hst, tx, htx, rfl⟩ := hPS.2.2.2.2.1 hok e ⟨he, hin⟩
        simp only at hed hes hek hec
        rcases (stepHandle_txs crypto codec st dest ctx l tx).1 htx with htx | htx
        · obtain ⟨c, hkc, hso⟩ := (hSS hok).1 tx htx
          rw [hek] at hkc
          cases hkc
          exact ⟨hSt ▸ hst, hed ▸ hso, hec.symm⟩
        · exfalso
          obtain ⟨kr, rfl, -⟩ := replyBuf_routed codec _ _ _ tx htx
          rw [(replyTx_keys codec h1 _ _ kr).1] at hek
          cases hek
    have hnew : (aState codec cparams st).stable = true ∧
        AbstractFrontend.SendsOwn (privateCall crypto codec) crypto (aState codec cparams st)
            (aTrans crypto addr codec cparams st (.local_ dest ctx l)) k d →
        st.sched.time ∈ reachCreated codec S'.sched.pendingm k d := by
      rintro ⟨hst, hso⟩
      have hok := hokS hso
      obtain ⟨hk1, hall⟩ := (hSS hok).2 k d hso
      obtain ⟨tx, htx, htd, htk⟩ := hall hd.1
      have hev := hPS.2.2.2.2.2.1 ⟨hok, hSt ▸ hst⟩ _
        ((stepHandle_txs crypto codec st dest ctx l tx).2 (Or.inl htx))
      exact (reachCreated_in codec _ k d _).2 ⟨_, hev, htd, hk1.symm, htk, rfl⟩
    by_cases hs : (aState codec cparams st).stable = true ∧
        AbstractFrontend.SendsOwn (privateCall crypto codec) crypto (aState codec cparams st)
            (aTrans crypto addr codec cparams st (.local_ dest ctx l)) k d
    · rw [ite_eq_left hs]
      have hC : reachCreated codec S'.sched.pendingm k d =
          reachCreated codec st.sched.pendingm k d ∪ {st.sched.time} := by
        ext x
        simp only [Finset.mem_union, Finset.mem_singleton]
        constructor
        · intro hx
          rcases hsup x hx with h | h
          · exact Or.inl h
          · exact Or.inr h.2.2
        · rintro (h | rfl)
          · exact hsub x h
          · exact hnew hs
      have hcard : (reachCreated codec S'.sched.pendingm k d).card > 0 :=
        Finset.card_pos.mpr ⟨_, hnew hs⟩
      rw [dl_reachOf_at, ite_eq_left ⟨hd', hcard⟩, dl_reachOf_at,
          min_add_ _ _ _ hC, hdel, hT, hDl]
      by_cases hc0 : (reachCreated codec st.sched.pendingm k d).card > 0
      · simp only [hd, hc0, true_and, ↓reduceIte, Option.isSome_some,
            Option.get!_some]
        exact congrArg some (dl_min_add_case _ _ _)
      · simp only [hd, hc0, true_and, false_and, ↓reduceIte, Option.isSome_none,
          Bool.false_eq_true]
    · rw [ite_eq_right hs]
      have hC : reachCreated codec S'.sched.pendingm k d =
          reachCreated codec st.sched.pendingm k d := by
        ext x
        constructor
        · intro hx
          rcases hsup x hx with h | h
          · exact h
          · exact (hs ⟨h.1, h.2.1⟩).elim
        · exact hsub x
      rw [dl_reachOf_at, dl_reachOf_at, hC, hdel]
      simp only [hd, hd', true_and]

theorem dl_i_map_of_pred {K V : Type} (m : K → Option V) (P : K → Prop)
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

theorem deadlines_stay {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (tr : FrontendNetwork.Transition Nonce)
    (h1 : Invar crypto addr codec cparams st)
    (h2 :
        ¬ (match tr with | .local_ dest _ _ => HonestAt st.nodes dest
                          | .global _ => False)) :
    reachOf codec (nextSt crypto addr codec st tr) = reachOf codec st := by
  have hH := dl_honest_next tr h1
  have hsh := nextState_shape crypto (addr := addr) codec st tr h1.2.2.2.1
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
          FrontendNetwork.Transition Nonce) := fun h => h2 ⟨h.1, h.2.1⟩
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
  have hRC : ∀ k d, HonestAt st.nodes d →
      reachCreated codec (nextSt crypto addr codec st tr).sched.pendingm k d =
        reachCreated codec st.sched.pendingm k d := by
    intro k d hd
    ext x
    rw [reachCreated_in, reachCreated_in]
    constructor
    · rintro ⟨e, he, h1, h2⟩; exact ⟨e, (hP.2 e (h1 ▸ hd)).1 he, h1, h2⟩
    · rintro ⟨e, he, h1, h2⟩; exact ⟨e, (hP.2 e (h1 ▸ hd)).2 he, h1, h2⟩
  funext kd
  unfold reachOf Dafny.IMap.ofPred
  by_cases hk : HonestAt st.nodes kd.2
  · simp only [hH, hk, hRC kd.1 kd.2 hk, hP.1, true_and]
  · simp only [hH, hk, false_and, ↓reduceIte]

theorem replyCreated_in (codec : Codec.Bytes FrontendAPI.Message)
    (pm : Finset EnumeratedNetwork.MessageEvent)
    (k : NodeID × NodeID × FrontendAPI.Counter) (x : Nat) :
    x ∈ replyCreated codec pm k ↔
      ∃ e, e ∈ pm ∧ e.dest = k.2.1 ∧ e.src = k.1 ∧
        repKeyOf codec e.msg = some k ∧ e.created = x := by
  simp [replyCreated, and_assoc]

theorem dl_replyReachOf_at
    (codec : Codec.Bytes FrontendAPI.Message)
    (st : FrontendNetwork.State) (k : NodeID × NodeID × FrontendAPI.Counter) :
    replyReachOf codec st k =
      if HonestAt st.nodes k.2.1 ∧
        (replyCreated codec st.sched.pendingm k).card > 0 then
        some (Set_.min_ (replyCreated codec st.sched.pendingm k) +
            st.sched.delay)
      else none := rfl

theorem reqKey_repKey (codec : Codec.Bytes FrontendAPI.Message)
    (m : Runtime.Message) (k : Key) (h : reqKeyOf codec m = some k) :
    repKeyOf codec m = none := by
  unfold reqKeyOf at h
  unfold repKeyOf
  cases hm : codec.dec m with
  | none => rfl
  | some x =>
    rw [hm] at h
    cases x <;> first | rfl | simp at h

theorem rereply_kept (codec : Codec.Bytes FrontendAPI.Message)
    (size : Nat) (verify : NodeRuntime.Verifier)
    (kept : FrontendAPI.Kept)
    (evt : Runtime.Event) (kr : FrontendAPI.Key × Runtime.Message)
    (h : FrontendImplementation.rereply codec size verify kept evt = some kr) :
    (kept.getD kr.1.1 Dafny.Map.empty).get? kr.1.2 = some kr.2 ∧
      kr.1.1 < size := by
  unfold FrontendImplementation.rereply at h
  split at h
  · split at h
    · split at h
      · split at h
        · split at h
          · next hs =>
            split at h
            · next r hk =>
              split at h
              · cases h; exact ⟨hk, hs⟩
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

theorem replied_new {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (dest : Nat) (ctx : FrontendAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (hok : EnumeratedNetwork.TransitionOk st
        (.local_ dest ctx l : FrontendNetwork.Transition Nonce))
    (h : NodeID) (i c ep : Nat) (r : Runtime.Message)
    (hin : EnumeratedNetwork.Envelope.mk h (codec.enc (.rawReply i c ep r)) ∈
      (nextSt crypto addr codec st (.local_ dest ctx l)).sched.signed)
    (hold : ¬ ∃ ep', EnumeratedNetwork.Envelope.mk h
      (codec.enc (.rawReply i c ep' r)) ∈ st.sched.signed) :
    h = dest ∧ i < st.nodes.length ∧
      FrontendImplementation.skipsReplies st.nodes[dest]!.get!
        (stepInput crypto st (.local_ dest ctx l)) = false ∧
      ((i, c), r) ∈ ctx.results () := by
  have hW := signed_new crypto (addr := addr) codec st (.local_ dest ctx l) _
    ⟨hin, fun hc => hold ⟨ep, hc⟩⟩ h2.2.2.2.1
  simp only at hW
  obtain ⟨-, hsrc, tx, j, htx, hj, hm⟩ := hW
  have hNI0 := h2.1 dest ⟨hok.1, hok.2.1⟩
  rcases (stepHandle_txs crypto codec st dest ctx l tx).1 htx with htx | htx
  · exfalso
    obtain ⟨c', hc', -, -, hsg⟩ :=
      (stepNodeOwn crypto codec st dest ctx l hNI0).2.2.2.2.2.2.2.2.2.2 tx htx
    rw [hsg] at hj hm
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    simp only [List.getElem!_cons_zero, reqRaw, reqRawP] at hm
    have := congrArg codec.dec hm
    rw [decodes codec _ h1, decodes codec _ h1] at this
    cases this
  · obtain ⟨kr, rfl, hlt, hs, hkr⟩ := replyBuf_routed codec _ _ _ tx htx
    have hj0 : j = 0 := by simp [replyTx] at hj; omega
    subst hj0
    simp only [replyTx, repRaw, List.getElem!_cons_zero] at hm
    have hd := congrArg codec.dec hm
    rw [decodes codec _ h1, decodes codec _ h1] at hd
    simp only [Option.some.injEq,
      FrontendAPI.Message.rawReply.injEq] at hd
    obtain ⟨hi, hc, -, hr⟩ := hd
    obtain ⟨⟨i', c'⟩, r'⟩ := kr
    simp only at hi hc hr hlt hkr
    subst hi hc hr
    refine ⟨hsrc, hlt, hs, ?_⟩
    rcases hkr with hkr | hkr
    · exact hkr
    · exfalso
      apply hold
      have hk := rereply_kept codec _ _ _ _ _ hkr
      simp only at hk
      have hd' : HonestAt st.nodes dest := ⟨hok.1, hok.2.1⟩
      rw [hsrc]
      exact (h2.2.2.2.2.2 h1).2.1 dest hd' i c r hk.1
        (by rw [← hNI0.1]; exact hk.2)

theorem replied_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (tr : FrontendNetwork.Transition Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st) :
    let st' := nextSt crypto addr codec st tr
    if (match tr with | .local_ dest _ _ => HonestAt st.nodes dest
                      | .global _ => False) then
      repliedOf codec st' = AbstractFrontend.nextReplied
        (aState codec cparams st) (aTrans crypto addr codec cparams st tr)
    else
      repliedOf codec st' = repliedOf codec st := by
  intro st'
  have hH := dl_honest_next tr h2
  have hV := step_view crypto (addr := addr) codec st tr h2.2.2.2.1
  simp only at hV
  have hsame : st'.sched.signed = st.sched.signed →
      repliedOf codec st' = repliedOf codec st := by
    intro hs
    ext x
    simp only [repliedOf, Set.mem_ofPred_eq, hH, st', hs]
  have hnot : ¬ (match tr with
      | .local_ _ _ _ => EnumeratedNetwork.TransitionOk st tr
      | .global _ => False) → st'.sched.signed = st.sched.signed := by
    intro hn
    rcases step_cases crypto (addr := addr) codec st tr h2.2.2.2.1 with ⟨-, hs⟩ | hl
    · exact hs
    · rcases tr with g | ⟨dest, ctx, l⟩
      · exact hl.elim
      · exact absurd hl.1 hn
  rcases tr with g | ⟨dest, ctx, l⟩
  · rw [ite_eq_right (fun h => h)]
    exact hsame (hnot (fun h => h))
  simp only
  by_cases hd : HonestAt st.nodes dest
  swap
  · rw [ite_eq_right hd]
    exact hsame (hnot (fun h => hd ⟨h.1, h.2.1⟩))
  rw [ite_eq_left hd]
  have hb := aTrans_base (addr := addr) crypto codec cparams st dest ctx l
  have hA : (aState codec cparams st).nodes[dest]!.get! =
      interpretNodeHelper st.nodes[dest]!.get! :=
    (a_nodeAt codec cparams st dest).2.2 hd
  have hrep : (aState codec cparams st).extra.replied = repliedOf codec st := rfl
  by_cases hok : EnumeratedNetwork.TransitionOk st
      (.local_ dest ctx l : FrontendNetwork.Transition Nonce)
  swap
  · have hr : ¬ AbstractFrontend.Runs (aState codec cparams st)
        (aTrans crypto addr codec cparams st (.local_ dest ctx l))
        (aState codec cparams st).nodes[dest]!.get! := by
      unfold AbstractFrontend.Runs
      rw [hb]
      cases l with
      | timeout t => exact fun h => h.elim
      | interrupt => exact fun _ => hok ⟨hd.1, hd.2, trivial⟩
      | message c s m p => exact fun _ => hok ⟨hd.1, hd.2, trivial⟩
    unfold AbstractFrontend.nextReplied
    rw [hb]
    simp only [hr, ↓reduceIte, hrep]
    exact hsame (hnot hok)
  have hR := runs_iff (addr := addr) crypto codec cparams st dest ctx l hok
  have hNI0 := h2.1 dest hd
  ext x
  obtain ⟨xh, xi, xc, xr⟩ := x
  unfold AbstractFrontend.nextReplied
  rw [hb]
  simp only [hA, hrep]
  constructor
  · rintro ⟨hxh, ep, hxs⟩
    have hxh0 := (hH xh).1 hxh
    by_cases hold : ∃ ep', EnumeratedNetwork.Envelope.mk xh
        (codec.enc (.rawReply xi xc ep' xr)) ∈ st.sched.signed
    · have hx : (xh, xi, xc, xr) ∈ repliedOf codec st := ⟨hxh0, hold⟩
      split
      · exact Or.inl hx
      · exact hx
    · obtain ⟨e1, e2, e3, e4⟩ := replied_new crypto (addr := addr) codec cparams st dest ctx l
        h1 h2 hok xh xi xc ep xr hxs hold
      rw [ite_eq_left (hR.2 e3)]
      right
      exact ⟨e1, by rw [a_nodes_length]; exact e2, e4⟩
  · intro hx
    by_cases hrun : AbstractFrontend.Runs (aState codec cparams st)
        (aTrans crypto addr codec cparams st (.local_ dest ctx l))
        (interpretNodeHelper st.nodes[dest]!.get!)
    · rw [ite_eq_left hrun] at hx
      rcases hx with ⟨hxh, hxs⟩ | ⟨e1, e2, e3⟩
      · exact ⟨(hH xh).2 hxh, Exists.imp (fun _ h => hV.2.1 h) hxs⟩
      · simp only at e1 e2 e3
        subst e1
        rw [a_nodes_length] at e2
        refine ⟨(hH _).2 hd, ?_⟩
        have htx : replyTx codec xh (ctx.epoch ()) ((xi, xc), xr) ∈
            (stepHandle crypto codec st (.local_ xh ctx l)).2 := by
          rw [stepHandle_eq]
          apply Finset.mem_union_right
          apply hroute_mem _ _ _ _ e2
          unfold replyBuf
          rw [ite_eq_right (by rw [hR.1 hrun]; simp)]
          apply Finset.mem_union_left
          rw [mem_replyTxs, hNI0.2.1]
          exact ⟨_, e3, rfl⟩
        have := (hV.2.2.2 hok).2 _ 0 ⟨htx, by simp [replyTx]⟩
        exact ⟨_, by simpa [replyTx, repRaw] using this⟩
    · rw [ite_eq_right hrun] at hx
      exact ⟨(hH xh).2 hx.1, Exists.imp (fun _ h => hV.2.1 h) hx.2⟩

theorem step_sends_reply {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (dest : Nat) (ctx : FrontendAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (h : Invar crypto addr codec cparams st) (h1 : Codec.Invertible codec)
    (hok : EnumeratedNetwork.TransitionOk st
        (.local_ dest ctx l : FrontendNetwork.Transition Nonce)) :
    (∀ tx ∈ (stepHandle crypto codec st (.local_ dest ctx l)).2, ∀ k,
      repKeyOf codec tx.msg = some k →
      AbstractFrontend.SendsReply (privateCall crypto codec) crypto
        (aState codec cparams st)
        (aTrans crypto addr codec cparams st (.local_ dest ctx l)) k ∧
      tx.dest = k.2.1) ∧
    (∀ k, AbstractFrontend.SendsReply (privateCall crypto codec) crypto
        (aState codec cparams st)
        (aTrans crypto addr codec cparams st (.local_ dest ctx l)) k →
      ∃ tx ∈ (stepHandle crypto codec st (.local_ dest ctx l)).2,
        tx.dest = k.2.1 ∧ repKeyOf codec tx.msg = some k) := by
  have hNI0 := h.1 dest ⟨hok.1, hok.2.1⟩
  have hsz := hNI0.1
  have hid := hNI0.2.1
  have hb := aTrans_base (addr := addr) crypto codec cparams st dest ctx l
  have hA : (aState codec cparams st).nodes[dest]!.get! =
      interpretNodeHelper st.nodes[dest]!.get! :=
    (a_nodeAt codec cparams st dest).2.2 ⟨hok.1, hok.2.1⟩
  have hR := runs_iff (addr := addr) crypto codec cparams st dest ctx l hok
  have hRe : AbstractFrontend.rereplyOf (privateCall crypto codec)
      (aState codec cparams st).extra.priv dest
      (interpretNodeHelper st.nodes[dest]!.get!).kept
      (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l :
        FrontendNetwork.Transition Nonce)) =
      FrontendImplementation.rereply codec st.nodes[dest]!.get!.params.size
        (stepInput crypto st (.local_ dest ctx l)).sys.verify
        st.nodes[dest]!.get!.kept (stepInput crypto st (.local_ dest ctx l)).evt := by
    rw [hsz]
    exact (rereply_eq crypto codec st dest _ _).symm
  have hSR : ∀ k, AbstractFrontend.SendsReply (privateCall crypto codec) crypto
      (aState codec cparams st)
      (aTrans crypto addr codec cparams st (.local_ dest ctx l)) k ↔
      k.1 = dest ∧ k.2.1 < st.nodes.length ∧
      FrontendImplementation.skipsReplies st.nodes[dest]!.get!
        (stepInput crypto st (.local_ dest ctx l)) = false ∧
      ((∃ r, ((k.2.1, k.2.2), r) ∈ ctx.results ()) ∨
        ∃ r, FrontendImplementation.rereply codec st.nodes[dest]!.get!.params.size
          (stepInput crypto st (.local_ dest ctx l)).sys.verify
          st.nodes[dest]!.get!.kept (stepInput crypto st (.local_ dest ctx l)).evt =
            some ((k.2.1, k.2.2), r)) := by
    intro k
    unfold AbstractFrontend.SendsReply
    rw [hb]
    simp only []
    rw [hA, a_nodes_length, hR, hRe]
  refine ⟨fun tx htx k hk => ?_, fun k hk => ?_⟩
  · rcases (stepHandle_txs crypto codec st dest ctx l tx).1 htx with htx | htx
    · exfalso
      obtain ⟨c, hkc, -⟩ :=
        (step_sends crypto (addr := addr) codec cparams st dest ctx l h h1 hok).1 tx htx
      rw [reqKey_repKey codec _ _ hkc] at hk
      cases hk
    · obtain ⟨kr, rfl, hlt, hs, hkr⟩ := replyBuf_routed codec _ _ _ tx htx
      rw [(replyTx_keys codec h1 _ _ kr).2] at hk
      cases hk
      obtain ⟨⟨i, c⟩, r⟩ := kr
      refine ⟨(hSR _).2 ⟨hid, hlt, hs, ?_⟩, rfl⟩
      rcases hkr with hkr | hkr
      · exact Or.inl ⟨r, hkr⟩
      · exact Or.inr ⟨r, hkr⟩
  · obtain ⟨k1, k2, k3⟩ := k
    obtain ⟨hk1, hlt, hs, hor⟩ := (hSR _).1 hk
    simp only at hk1 hlt hor
    subst hk1
    have hmem : ∀ r, (((k2, k3), r) ∈ ctx.results () ∨
        FrontendImplementation.rereply codec st.nodes[k1]!.get!.params.size
          (stepInput crypto st (.local_ k1 ctx l)).sys.verify
          st.nodes[k1]!.get!.kept (stepInput crypto st (.local_ k1 ctx l)).evt =
            some ((k2, k3), r)) →
        replyTx codec k1 (ctx.epoch ()) ((k2, k3), r) ∈
          (stepHandle crypto codec st (.local_ k1 ctx l)).2 := by
      intro r hr
      have e : replyTx codec k1 (ctx.epoch ()) ((k2, k3), r) =
          replyTx codec st.nodes[k1]!.get!.params.id (ctx.epoch ()) ((k2, k3), r) := by
        rw [hid]
      rw [e]
      apply (stepHandle_txs crypto codec st k1 ctx l _).2 (Or.inr ?_)
      apply hroute_mem _ _ _ _ hlt
      unfold replyBuf
      rw [ite_eq_right (by rw [hs]; simp)]
      rcases hr with hr | hr
      · apply Finset.mem_union_left
        exact (mem_replyTxs _ _ _ _ _).2 ⟨_, hr, rfl⟩
      · apply Finset.mem_union_right
        rw [hr]
        exact Finset.mem_singleton_self _
    obtain ⟨r, hr⟩ : ∃ r, ((k2, k3), r) ∈ ctx.results () ∨
        FrontendImplementation.rereply codec st.nodes[k1]!.get!.params.size
          (stepInput crypto st (.local_ k1 ctx l)).sys.verify
          st.nodes[k1]!.get!.kept (stepInput crypto st (.local_ k1 ctx l)).evt =
            some ((k2, k3), r) := by
      rcases hor with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact ⟨r, Or.inl hr⟩
      · exact ⟨r, Or.inr hr⟩
    exact ⟨_, hmem r hr, rfl, (replyTx_keys codec h1 _ _ _).2⟩

theorem removed_delivers_reply {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State)
    (tr : FrontendNetwork.Transition Nonce)
    (k : NodeID × NodeID × FrontendAPI.Counter)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (h3 : (match tr with | .local_ _ _ (.message ..) => True | _ => False) ∧
      EnumeratedNetwork.TransitionOk st tr)
    (h4 : removed tr ∈ st.sched.pendingm ∧ (removed tr).dest = k.2.1 ∧
      (removed tr).src = k.1 ∧ repKeyOf codec (removed tr).msg = some k) :
    AbstractFrontend.DeliversReplyAt (privateCall crypto codec) crypto
      (aState codec cparams st) (aTrans crypto addr codec cparams st tr) k := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact h3.1.elim
  cases l with
  | message created src msg presigs =>
    obtain ⟨-, hok⟩ := h3
    obtain ⟨hin, hdd, hsrc, hkey⟩ := h4
    simp only [removed] at hin hdd hsrc hkey
    have hhon := (h2.2.2.2.2.1 h1).2.1 _ hin
    obtain ⟨-, ep, r, hm, hsg⟩ := (h2.2.2.2.2.2 h1).2.2 _ hin k hkey
    simp only at hhon hm hsg
    cases presigs with
    | nil =>
      have := congrArg List.length hsg
      simp [EnumeratedNetwork.presigsMessages] at this
    | cons p rest =>
      cases rest with
      | cons q rest' =>
        have := congrArg List.length hsg
        simp [EnumeratedNetwork.presigsMessages] at this
      | nil =>
        have hp : p.1 = codec.enc (.rawReply k.2.1 k.2.2 ep r) := by
          simpa [EnumeratedNetwork.presigsMessages, Dafny.Seq.gen] using hsg
        have hsig : EnumeratedNetwork.Envelope.mk src
            (codec.enc (.rawReply k.2.1 k.2.2 ep r)) ∈ st.sched.signed := by
          have := h2.2.1.2.2 _ 0 ⟨hin, by simp [EnumeratedNetwork.presigsMessages]⟩
          simpa [EnumeratedNetwork.presigsMessages, Dafny.Seq.gen, hp] using this
        have hver : verifier crypto (Private.mk st.nodes st.sched.signed) k.1
            (codec.enc (.rawReply k.2.1 k.2.2 ep r)) (crypto.sig (src,
              codec.enc (.rawReply k.2.1 k.2.2 ep r), p.2)) () = true := by
          rw [← hsrc]
          simp only [verifier, EnumeratedNetwork.nodeVerify_eq_true_iff,
            EnumeratedNetwork.verify, decide_eq_true_eq]
          exact ⟨by rw [honestNodes_length]; exact hhon.1, ⟨p.2, rfl⟩,
            fun _ => hsig⟩
        have hsm : EnumeratedNetwork.signMessages crypto [p] src =
            [crypto.sig (src, codec.enc (.rawReply k.2.1 k.2.2 ep r), p.2)] := by
          simp [EnumeratedNetwork.signMessages, Dafny.Seq.gen, hp]
        simp only [AbstractFrontend.DeliversReplyAt, aTrans_base,
          EnumeratedNetwork.transitionEvent]
        refine ⟨hdd, r, ?_⟩
        rw [hsm, hm]
        have hlt : k.1 < st.nodes.length := hsrc ▸ hhon.1
        have hpriv : (aState codec cparams st).extra.priv =
            Private.mk st.nodes st.sched.signed := rfl
        rw [hpriv]
        simp only [privateCall, validateReply, FrontendImplementation.readReply,
          decodes codec _ h1, hlt, hver, ↓reduceIte]
  | _ => exact h3.1.elim

theorem replyReach_next_at {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State)
    (tr : FrontendNetwork.Transition Nonce)
    (k : NodeID × NodeID × FrontendAPI.Counter)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st)
    (h3 : match tr with | .local_ dest _ _ => HonestAt st.nodes dest
                         | .global _ => False) :
    let st' := nextSt crypto addr codec st tr
    let r := AbstractFrontend.replyReachAt (privateCall crypto codec) crypto
      (aState codec cparams st) (aTrans crypto addr codec cparams st tr) k
    (Dafny.IMap.Mem (replyReachOf codec st') k ↔ r.isSome = true) ∧
    (∀ h : Dafny.IMap.Mem (replyReachOf codec st') k,
      Dafny.IMap.get (replyReachOf codec st') k h = r.get!) := by
  intro st' r
  apply dl_opt_mem_get
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact h3.elim
  simp only at h3
  have hH := dl_honest_next (.local_ dest ctx l) h2
  have hI := invar_next crypto (addr := addr) codec cparams st (.local_ dest ctx l) h2
  simp only at hI
  have hN := net_step crypto (addr := addr) codec st (.local_ dest ctx l) h2.2.2.2.1
  simp only at hN
  have hPS := pending_step crypto (addr := addr) codec st (.local_ dest ctx l) h2.2.2.2.1
  simp only at hPS
  have habs : (aTrans crypto addr codec cparams st (.local_ dest ctx l)).abs.replyreach =
      replyReachOf codec (nextSt crypto addr codec st (.local_ dest ctx l)) := by
    simp [aTrans, interpretTransition]
  have hreach : (aState codec cparams st).extra.replyreach =
      replyReachOf codec st := rfl
  simp only [r, AbstractFrontend.replyReachAt]
  rw [habs, Dafny.IMap.dite_mem_get, hreach]
  have hSS : ∀ hok : EnumeratedNetwork.TransitionOk st
      (.local_ dest ctx l : FrontendNetwork.Transition Nonce), _ :=
    fun hok => step_sends_reply crypto (addr := addr) codec cparams st dest ctx l h2 h1 hok
  simp only [st'] at *
  generalize hS' : nextSt crypto addr codec st (.local_ dest ctx l) = S' at *
  have htime : S'.sched.time = st.sched.time := by
    rw [hN.2.1, ite_eq_right (fun h => by cases h.1)]
  have hdel : S'.sched.delay = st.sched.delay := hPS.1
  by_cases hd : HonestAt st.nodes k.2.1
  swap
  · rw [dl_replyReachOf_at, ite_eq_right (fun h => hd ((hH k.2.1).1 h.1))]
    have : ¬ (k.2.1 < (aState codec cparams st).nodes.length ∧
        (aState codec cparams st).nodes[k.2.1]!.isSome = true) := by
      rw [a_nodes_length, a_nodes_getElem!]
      rintro ⟨h1, h2⟩
      exact hd ⟨h1, by rwa [Option.isSome_map] at h2⟩
    rw [honestNode_iff_guard, ite_eq_left this]
  have hdA : k.2.1 < (aState codec cparams st).nodes.length ∧
      (aState codec cparams st).nodes[k.2.1]!.isSome = true := by
    rw [a_nodes_length, a_nodes_getElem!]
    exact ⟨hd.1, by rw [Option.isSome_map]; exact hd.2⟩
  rw [honestNode_iff_guard, ite_eq_right (not_not.mpr hdA)]
  have hd' : HonestAt S'.nodes k.2.1 := (hH k.2.1).2 hd
  have hT : (aState codec cparams st).time = st.sched.time := rfl
  have hDl : (aState codec cparams st).delay = st.sched.delay := rfl
  have hSt : (aState codec cparams st).stable = st.sched.stable := rfl
  have hInv' := hI.1
  by_cases hdv :
    AbstractFrontend.DeliversReplyAt (privateCall crypto codec) crypto
    (aState codec cparams st)
      (aTrans crypto addr codec cparams st (.local_ dest ctx l)) k
  · rw [ite_eq_left hdv]
    by_cases hc : (replyCreated codec S'.sched.pendingm k).card > 0
    · have hv : replyReachOf codec S' k =
          some (Set_.min_ (replyCreated codec S'.sched.pendingm k) +
              S'.sched.delay) := by
        rw [dl_replyReachOf_at, ite_eq_left ⟨hd', hc⟩]
      simp only [Dafny.IMap.Mem, Dafny.IMap.get, hv, Option.isSome_some,
        Option.get_some, ↓reduceDIte]
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hc
      have hm := (Set_.min_le_and_mem _ x hx).2
      obtain ⟨e, he, hed, -, -, hec⟩ := (replyCreated_in codec _ k _).1 hm
      have h1' := hInv'.2.1.2.1 e he
      have h2' := (hInv'.2.2.2.2.1 h1).1 e ⟨he, by rw [hed]; exact hd'.1⟩
      rw [htime, hdel, hec] at h2'
      rw [htime, hec] at h1'
      rw [ite_eq_left (by rw [hT, hDl, hdel]; exact dl_win _ _ _ h1' h2')]
    · have hv : replyReachOf codec S' k = none := by
        rw [dl_replyReachOf_at, ite_eq_right (fun h => hc h.2)]
      simp only [Dafny.IMap.Mem, hv, Option.isSome_none,
          Bool.false_eq_true, ↓reduceDIte]
  · rw [ite_eq_right hdv]
    have hokS :
        AbstractFrontend.SendsReply (privateCall crypto codec) crypto
          (aState codec cparams st)
          (aTrans crypto addr codec cparams st (.local_ dest ctx l)) k →
        EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.local_ dest ctx l :
          FrontendNetwork.Transition Nonce) := by
      intro hso
      unfold AbstractFrontend.SendsReply AbstractFrontend.Runs at hso
      rw [aTrans_base] at hso
      cases l with
      | timeout t => exact hso.2.2.1.elim
      | interrupt => exact ⟨h3.1, h3.2, trivial⟩
      | message c s m p => exact ⟨h3.1, h3.2, trivial⟩
    have hsub : ∀ x, x ∈ replyCreated codec st.sched.pendingm k →
        x ∈ replyCreated codec S'.sched.pendingm k := by
      intro x hx
      obtain ⟨e, he, hed, hes, hek, hec⟩ := (replyCreated_in codec _ k x).1 hx
      refine (replyCreated_in codec _ k x).2
          ⟨e, hPS.2.1 e ⟨he, ?_⟩, hed, hes, hek, hec⟩
      rintro ⟨hm, rfl⟩
      cases l with
      | message c s m p =>
        exact hdv (removed_delivers_reply crypto (addr := addr) codec cparams st _ k h1 h2
          ⟨trivial, ⟨h3.1, h3.2, trivial⟩⟩ ⟨he, hed, hes, hek⟩)
      | _ => exact hm.elim
    have hsup : ∀ x, x ∈ replyCreated codec S'.sched.pendingm k →
        x ∈ replyCreated codec st.sched.pendingm k ∨
          ((aState codec cparams st).stable = true ∧
            AbstractFrontend.SendsReply (privateCall crypto codec) crypto
              (aState codec cparams st)
              (aTrans crypto addr codec cparams st (.local_ dest ctx l)) k ∧
            x = st.sched.time) := by
      intro x hx
      obtain ⟨e, he, hed, hes, hek, hec⟩ := (replyCreated_in codec _ k x).1 hx
      by_cases hin : e ∈ st.sched.pendingm
      · exact Or.inl
            ((replyCreated_in codec _ k x).2 ⟨e, hin, hed, hes, hek, hec⟩)
      · right
        have hok :
            EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.local_ dest ctx l :
            FrontendNetwork.Transition Nonce) := by
          by_contra hnok
          exact hin (hPS.2.2.2.1 (fun h => hnok h.2) he)
        obtain ⟨hst, tx, htx, rfl⟩ := hPS.2.2.2.2.1 hok e ⟨he, hin⟩
        simp only at hed hes hek hec
        exact ⟨hSt ▸ hst, ((hSS hok).1 tx htx k hek).1, hec.symm⟩
    have hnew : (aState codec cparams st).stable = true ∧
        AbstractFrontend.SendsReply (privateCall crypto codec) crypto
          (aState codec cparams st)
          (aTrans crypto addr codec cparams st (.local_ dest ctx l)) k →
        st.sched.time ∈ replyCreated codec S'.sched.pendingm k := by
      rintro ⟨hst, hso⟩
      have hok := hokS hso
      obtain ⟨tx, htx, htd, htk⟩ := (hSS hok).2 k hso
      have hev := hPS.2.2.2.2.2.1 ⟨hok, hSt ▸ hst⟩ _ htx
      have hk1 : k.1 = dest := by
        unfold AbstractFrontend.SendsReply at hso
        rw [aTrans_base] at hso
        exact hso.1
      exact (replyCreated_in codec _ k _).2 ⟨_, hev, htd, hk1.symm, htk, rfl⟩
    by_cases hs : (aState codec cparams st).stable = true ∧
        AbstractFrontend.SendsReply (privateCall crypto codec) crypto
          (aState codec cparams st)
          (aTrans crypto addr codec cparams st (.local_ dest ctx l)) k
    · rw [ite_eq_left hs]
      have hC : replyCreated codec S'.sched.pendingm k =
          replyCreated codec st.sched.pendingm k ∪ {st.sched.time} := by
        ext x
        simp only [Finset.mem_union, Finset.mem_singleton]
        constructor
        · intro hx
          rcases hsup x hx with h | h
          · exact Or.inl h
          · exact Or.inr h.2.2
        · rintro (h | rfl)
          · exact hsub x h
          · exact hnew hs
      have hcard : (replyCreated codec S'.sched.pendingm k).card > 0 :=
        Finset.card_pos.mpr ⟨_, hnew hs⟩
      rw [dl_replyReachOf_at, ite_eq_left ⟨hd', hcard⟩, dl_replyReachOf_at,
          min_add_ _ _ _ hC, hdel, hT, hDl]
      by_cases hc0 : (replyCreated codec st.sched.pendingm k).card > 0
      · simp only [hd, hc0, true_and, ↓reduceIte, Option.isSome_some,
            Option.get!_some]
        exact congrArg some (dl_min_add_case _ _ _)
      · simp only [hd, hc0, true_and, false_and, ↓reduceIte, Option.isSome_none,
          Bool.false_eq_true]
    · rw [ite_eq_right hs]
      have hC : replyCreated codec S'.sched.pendingm k =
          replyCreated codec st.sched.pendingm k := by
        ext x
        constructor
        · intro hx
          rcases hsup x hx with h | h
          · exact h
          · exact (hs ⟨h.1, h.2.1⟩).elim
        · exact hsub x
      rw [dl_replyReachOf_at, dl_replyReachOf_at, hC, hdel]
      simp only [hd, hd', true_and]

theorem reply_deadlines_stay {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (tr : FrontendNetwork.Transition Nonce)
    (h1 : Invar crypto addr codec cparams st)
    (h2 :
        ¬ (match tr with | .local_ dest _ _ => HonestAt st.nodes dest
                          | .global _ => False)) :
    replyReachOf codec (nextSt crypto addr codec st tr) = replyReachOf codec st := by
  have hH := dl_honest_next tr h1
  have hsh := nextState_shape crypto (addr := addr) codec st tr h1.2.2.2.1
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
          FrontendNetwork.Transition Nonce) := fun h => h2 ⟨h.1, h.2.1⟩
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
  have hRC : ∀ k : NodeID × NodeID × FrontendAPI.Counter,
      HonestAt st.nodes k.2.1 →
      replyCreated codec (nextSt crypto addr codec st tr).sched.pendingm k =
        replyCreated codec st.sched.pendingm k := by
    intro k hd
    ext x
    rw [replyCreated_in, replyCreated_in]
    constructor
    · rintro ⟨e, he, h1, h2⟩; exact ⟨e, (hP.2 e (h1 ▸ hd)).1 he, h1, h2⟩
    · rintro ⟨e, he, h1, h2⟩; exact ⟨e, (hP.2 e (h1 ▸ hd)).2 he, h1, h2⟩
  funext k
  unfold replyReachOf Dafny.IMap.ofPred
  by_cases hk : HonestAt st.nodes k.2.1
  · simp only [hH, hk, hRC k hk, hP.1, true_and]
  · simp only [hH, hk, false_and, ↓reduceIte]

theorem verifier_mono {Nonce : Type} (crypto : Cryptosystem Nonce)
    (priv : Private) (priv' : Private) (src : NodeID) (raw : Runtime.Message)
    (sig : Signature)
    (h1 : PrivLe priv priv') (h2 : verifier crypto priv src raw sig () = true) :
    verifier crypto priv' src raw sig () = true := by
  obtain ⟨_, hh, hs⟩ := h1
  simp only [verifier, EnumeratedNetwork.nodeVerify_eq_true_iff, EnumeratedNetwork.verify,
    decide_eq_true_eq, hh] at h2 ⊢
  exact ⟨h2.1, h2.2.1, fun hc => hs (h2.2.2 hc)⟩

theorem unseal_mono {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes FrontendAPI.Message) (priv : Private)
    (priv' : Private) (vproof : ViewProof) (h1 : PrivLe priv priv')
    (h2 : (unseal_ crypto codec priv vproof).isSome = true) :
    unseal_ crypto codec priv' vproof = unseal_ crypto codec priv vproof := by
  have hl := h1.1
  unfold unseal_ at h2 ⊢
  by_cases hbt : ClientValueCodec.isBatch vproof = true
  · simp [hbt] at h2
  simp only [hbt, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
  cases hp : RuntimeLibrary.unpackPair vproof with
  | none => simp [hp] at h2
  | some p =>
    obtain ⟨m, sig⟩ := p
    simp only [hp] at h2 ⊢
    cases hm : codec.dec m with
    | none => simp [hm] at h2
    | some msg =>
      cases msg with
      | request src raw =>
        simp only [hm] at h2 ⊢
        cases hr : codec.dec raw with
        | none => simp [hr] at h2
        | some r =>
          cases r with
          | rawRequest cnt pay =>
            simp only [hr, hl] at h2 ⊢
            by_cases hs : src ≥ priv.nodes.length
            · simp [hs] at h2
            · by_cases hv : verifier crypto priv src raw sig () = true
              · simp [hs, hv, verifier_mono crypto priv priv' src raw sig h1 hv]
              · simp [hs, hv] at h2
          | _ => simp [hr] at h2
      | _ => simp [hm] at h2

theorem aNext_extra {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes FrontendAPI.Message)
    (ast : AbstractFrontend.State Private)
    (atr : AbstractFrontend.Transition Private Nonce) :
    (aNext crypto codec ast atr).extra =
      AbstractFrontend.nextBase (privateCall crypto codec) crypto ast atr := by
  unfold aNext ProofBuilder.next
  rcases atr with ⟨b, ab⟩
  rcases b with g | ⟨dest, ctx, l⟩
  · cases g
    · simp [AbstractFrontend.nextBase]
    · simp only [AbstractFrontend.nextBase]; simp; split <;> rfl
    · simp [AbstractFrontend.nextBase]
  · simp

theorem extra_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes FrontendAPI.Message)
    (cparams : List (Option FrontendAPI.Parameters))
    (st : FrontendNetwork.State) (tr : FrontendNetwork.Transition Nonce)
    (h1 : Codec.Invertible codec) (h2 : Invar crypto addr codec cparams st) :
    let st' := nextSt crypto addr codec st tr
    (aState codec cparams st').extra =
      (aNext crypto codec (aState codec cparams st)
          (aTrans crypto addr codec cparams st tr)).extra := by
  intro st'
  rw [aNext_extra]
  have hX : ∀ s, (aState codec cparams s).extra =
      interpretExtra codec cparams s := fun _ => rfl
  rw [hX]
  have hI := invar_next crypto (addr := addr) codec cparams st tr h2
  have hCl := clocks_next crypto (addr := addr) codec cparams st tr h2
  have hsh := nextState_shape crypto (addr := addr) codec st tr h2.2.2.2.1
  have hSH := schedHandle_facts st.sched tr
  have hRp := replied_next crypto (addr := addr) codec cparams st tr h1 h2
  simp only at hI hCl hsh hSH hRp
  have hstay : st'.nodes = st.nodes → st'.sched.signed = st.sched.signed →
      clocksOf st' = clocksOf st → reachOf codec st' = reachOf codec st →
      replyReachOf codec st' = replyReachOf codec st →
      interpretExtra codec cparams st' = (aState codec cparams st).extra := by
    intro hn hs hc hd hr
    rw [hX]
    have hrep : repliedOf codec st' = repliedOf codec st := by
      simp only [repliedOf, hn, hs]
    simp only [interpretExtra, hn, hs, hc, hd, hr, hrep]
  rcases tr with g | ⟨dest, ctx, l⟩
  · dsimp only at hsh hCl hSH
    have hNB :
        AbstractFrontend.nextBase (privateCall crypto codec) crypto
        (aState codec cparams st) (aTrans crypto addr codec cparams st (.global g)) =
        (aState codec cparams st).extra := by
      have : ∃ g', (aTrans crypto addr codec cparams st (.global g)).base =
          .global g' := by
        simp only [aTrans, NetworkAbstraction.filterTransition]
        split
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
      obtain ⟨g', hg⟩ := this
      simp only [AbstractFrontend.nextBase, hg]
    rw [hNB]
    have hsc : st'.nodes = st.nodes ∧ st'.sched.signed = st.sched.signed := by
      by_cases hok : EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.global g :
          FrontendNetwork.Transition Nonce)
      · rw [ite_eq_left hok] at hsh
        cases g <;> exact ⟨hsh.1, by rw [hsh.2]⟩
      · rw [ite_eq_right hok] at hsh
        exact ⟨hsh.1, by rw [hsh.2]⟩
    have hCl' : clocksOf st' = clocksOf st := by simpa using hCl
    exact hstay hsc.1 hsc.2 hCl'
        (deadlines_stay crypto (addr := addr) codec cparams st _ h2 (fun h => h))
        (reply_deadlines_stay crypto (addr := addr) codec cparams st _ h2 (fun h => h))
  · dsimp only at hsh hCl hSH
    have hb := aTrans_base (addr := addr) crypto codec cparams st dest ctx l
    have hA := a_nodeAt codec cparams st dest
    by_cases hd : HonestAt st.nodes dest
    · have hdA : dest < (aState codec cparams st).nodes.length ∧
          (aState codec cparams st).nodes[dest]!.isSome = true :=
        ⟨by rw [hA.1]; exact hd.1, by rw [hA.2.1 hd.1]; exact hd.2⟩
      simp only [AbstractFrontend.nextBase, hb]
      rw [honestNode_iff_guard, ite_eq_right (not_not.mpr hdA)]
      have hpriv :=
          (dl_aTrans_abs (addr := addr) crypto codec cparams st (.local_ dest ctx l)).2
      have hUM : AbstractFrontend.UnsealMonotonic (privateCall crypto codec)
          (aState codec cparams st).extra.priv
          (aTrans crypto addr codec cparams st (.local_ dest ctx l)).abs.priv := by
        intro vproof hv
        rw [hpriv]
        exact (unseal_mono crypto codec _ _ vproof hI.2.2.2.2.2.2 hv).symm
      rw [ite_eq_left hUM, hpriv]
      have hCl' : clocksOf st' = AbstractFrontend.nextClocks
          (aState codec cparams st)
          (aTrans crypto addr codec cparams st (.local_ dest ctx l)) := by
            simpa [hd] using hCl
      have hR : reachOf codec st' =
          AbstractFrontend.nextReach (privateCall crypto codec)
          crypto (aState codec cparams st)
            (aTrans crypto addr codec cparams st (.local_ dest ctx l)) :=
        dl_i_map_of_pred _ _ _ (fun kd =>
              (reach_next_at crypto (addr := addr) codec cparams st _ kd h1 h2 hd).1)
          (fun kd =>
              (reach_next_at crypto (addr := addr) codec cparams st _ kd h1 h2 hd).2)
      have hRR : replyReachOf codec st' =
          AbstractFrontend.nextReplyReach (privateCall crypto codec)
          crypto (aState codec cparams st)
            (aTrans crypto addr codec cparams st (.local_ dest ctx l)) :=
        dl_i_map_of_pred _ _ _ (fun k =>
              (replyReach_next_at crypto (addr := addr) codec cparams st _ k h1 h2 hd).1)
          (fun k =>
              (replyReach_next_at crypto (addr := addr) codec cparams st _ k h1 h2 hd).2)
      have hRp' : repliedOf codec st' = AbstractFrontend.nextReplied
          (aState codec cparams st)
          (aTrans crypto addr codec cparams st (.local_ dest ctx l)) := by
        simpa [hd] using hRp
      have hP : interpretParams st'.nodes =
          (aState codec cparams st).extra.params := hI.2.2.2.2.2.1
      simp only [interpretExtra, hCl', hR, hP, hRR, hRp']
      rfl
    · have hNB :
          AbstractFrontend.nextBase (privateCall crypto codec) crypto
          (aState codec cparams st)
            (aTrans crypto addr codec cparams st (.local_ dest ctx l)) =
          (aState codec cparams st).extra := by
        simp only [AbstractFrontend.nextBase, hb]
        rw [honestNode_iff_guard, ite_eq_left]
        rintro ⟨h1, h2⟩
        rw [hA.1] at h1
        exact hd ⟨h1, by rw [← hA.2.1 h1]; exact h2⟩
      rw [hNB]
      have hok :
          ¬ EnumeratedNetwork.TransitionOk st (EnumeratedNetwork.Transition.local_ dest ctx l :
          FrontendNetwork.Transition Nonce) := fun h => hd ⟨h.1, h.2.1⟩
      rw [ite_eq_right hok] at hsh
      have hCl' : clocksOf st' = clocksOf st := by simpa [hd] using hCl
      have hs : st'.sched.signed = st.sched.signed := by
        rw [hsh.2]; cases l <;> simp only <;> first | rfl | exact hSH.2.2.2.1
      exact hstay hsh.1 hs hCl' (deadlines_stay crypto (addr := addr) codec cparams st _ h2 hd)
        (reply_deadlines_stay crypto (addr := addr) codec cparams st _ h2 hd)

end FrontendRemoveNetwork
