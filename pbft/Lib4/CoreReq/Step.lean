import Lib4.CoreReq.HandleValid

open Runtime (NodeID Time Event Future)
open NodeRuntime (Verifier)
open ProtocolDefinitions (SeqNum Counter)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace CoreReqRemoveNetwork

noncomputable def stepInput {Nonce : Type} (crypto : Cryptosystem Nonce)
    (st : State) (tr : Transition Nonce) :
    NodeRuntime.Input TxBuf CoreReqAPI.Context LazySignature :=
  match tr with
  | .local_ dest ctx _ =>
    { sys := idProcedures crypto (EnumeratedNetwork.honestNodes st.nodes)
        st.sched.signed (stepTime st dest),
      env := ∅,
      ctx := ctx,
      evt := EnumeratedNetwork.transitionEvent crypto tr }
  | .global _ =>
    { sys := idProcedures crypto (EnumeratedNetwork.honestNodes st.nodes)
        st.sched.signed 0,
      env := ∅,
      ctx := ProofBuilder.Sig.ctx0 (AbstractCoreReq.sig Unit Unit),
      evt := EnumeratedNetwork.transitionEvent crypto tr }

theorem honestNodes_length
    (nodes : List (Option CoreReqImplementation.Node)) :
    (EnumeratedNetwork.honestNodes nodes).length = nodes.length := by
  simp [EnumeratedNetwork.honestNodes]

theorem size_honest {node : CoreReqImplementation.Node}
    {nodes : List (Option CoreReqImplementation.Node)}
    (h : node.params.size = nodes.length) :
    node.params.size = (EnumeratedNetwork.honestNodes nodes).length := by
  rw [honestNodes_length]; exact h

theorem nodesAtDir_size {Nonce : Type} {crypto : Cryptosystem Nonce} {addr : EnumeratedNetwork.Addresses crypto.members}
    {st : State} (hD : NodesAtDir crypto addr st) {i : Nat}
    (hi : i < st.nodes.length) (hs : st.nodes[i]!.isSome = true) :
    st.nodes[i]!.get!.params.size = (EnumeratedNetwork.honestNodes st.nodes).length := by
  have h := hD i _ (honestNode_iff_get!.2 ⟨hi, hs, rfl⟩)
  show st.nodes[i]!.get!.params.dir.size = _
  rw [h.2, honestNodes_length]

theorem nodesAtDir_dir {Nonce : Type} {crypto : Cryptosystem Nonce} {addr : EnumeratedNetwork.Addresses crypto.members}
    {st : State} (hD : NodesAtDir crypto addr st) {i : Nat}
    (hi : i < st.nodes.length) (hs : st.nodes[i]!.isSome = true) :
    (crypto.directory addr) = st.nodes[i]!.get!.params.dir.dir :=
  (hD i _ (honestNode_iff_get!.2 ⟨hi, hs, rfl⟩)).1.symm

theorem schedTransmit_donet {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (sched : EnumeratedNetwork.Schedule) (b : Buffer) (src : Nat) :
    (EnumeratedNetwork.schedTransmit crypto addr sched b src).donet = sched.donet := by
  unfold EnumeratedNetwork.schedTransmit
  split <;> rfl

theorem nodesAtDir_of_params {Nonce : Type} {crypto : Cryptosystem Nonce} {addr : EnumeratedNetwork.Addresses crypto.members}
    {st st' : State} (hD : NodesAtDir crypto addr st)
    (hlen : st'.nodes.length = st.nodes.length)
    (hsome : ∀ i : Nat, i < st.nodes.length → st'.nodes[i]!.isSome =
        st.nodes[i]!.isSome)
    (hpar : ∀ i : Nat, i < st.nodes.length ∧ st.nodes[i]!.isSome = true →
      st'.nodes[i]!.get!.params = st.nodes[i]!.get!.params) :
    NodesAtDir crypto addr st' := by
  intro i n hn
  obtain ⟨hi, hs, rfl⟩ := honestNode_iff_get!.1 hn
  rw [hlen] at hi
  rw [hsome i hi] at hs
  have h := hD i _ (honestNode_iff_get!.2 ⟨hi, hs, rfl⟩)
  show st'.nodes[i]!.get!.params.dir.dir = _ ∧
    st'.nodes[i]!.get!.params.dir.size = _
  rw [hpar i ⟨hi, hs⟩, hlen]
  exact h

theorem stepInput_netSys {Nonce : Type} (crypto : Cryptosystem Nonce)
    (st : State) (tr : Transition Nonce) :
    NetSys (below st.nodes.length) (stepInput crypto st tr).sys := by
  have hl : (EnumeratedNetwork.honestNodes st.nodes).length = st.nodes.length := by
    simp [EnumeratedNetwork.honestNodes]
  rcases tr with g | ⟨dest, ctx, l⟩
  · have := (procedures_netSys crypto (EnumeratedNetwork.honestNodes st.nodes)
      st.sched.signed 0 (fun _ _ _ => { force := fun _ => true })).1
    rw [hl] at this
    exact this
  · have := (procedures_netSys crypto (EnumeratedNetwork.honestNodes st.nodes)
      st.sched.signed (stepTime st dest) (fun _ _ _ => { force := fun _ => true })).1
    rw [hl] at this
    exact this

noncomputable def stepHandle {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (st : State) (tr : Transition Nonce) :
    CoreReqImplementation.Node × TxBuf :=
  match tr with
  | .local_ dest _ _ => hh codec st.nodes[dest]!.get! (stepInput crypto st tr)
  | .global _ => default

theorem stepHandle_below {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message)
    (st : State) (dest : Nat) (ctx : CoreReqAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) :
    ∀ tx ∈ (stepHandle crypto codec st (.local_ dest ctx l)).2,
      tx.dest < st.nodes.length := by
  intro tx htx
  have := handleHelper_below codec st.nodes[dest]!.get!
    (EnumeratedNetwork.honestNodes st.nodes).length
    (stepInput crypto st (.local_ dest ctx l)) rfl rfl tx htx
  rwa [honestNodes_length] at this

theorem stepHandle_below_dir {Nonce : Type} {crypto : Cryptosystem Nonce} {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    {st : State} (hD : NodesAtDir crypto addr st) {dest : Nat}
    (hi : dest < st.nodes.length) (hs : st.nodes[dest]!.isSome = true)
    (ctx : CoreReqAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce) :
    ∀ tx ∈ (stepHandle crypto codec st (.local_ dest ctx l)).2,
      tx.dest < st.nodes[dest]!.get!.params.dir.size := by
  intro tx htx
  have h := (hD dest _ (honestNode_iff_get!.2 ⟨hi, hs, rfl⟩)).2
  simp only at h
  rw [h]
  exact stepHandle_below crypto codec st dest ctx l tx htx

theorem nextState_shape {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    (st : State) (tr : Transition Nonce)
    (hD : NodesAtDir crypto addr st) :
    let st' := nextSt crypto addr codec st tr
    match tr with
    | .local_ dest _ l =>
      if EnumeratedNetwork.TransitionOk st tr then
        let h := stepHandle crypto codec st tr
        st'.nodes = st.nodes.set dest (some h.1) ∧
        st'.sched =
            EnumeratedNetwork.schedTransmit crypto addr (EnumeratedNetwork.schedHandle st.sched tr)
              (lift st.nodes[dest]!.get!.params.dir h.2) dest
      else
        st'.nodes = st.nodes ∧
        st'.sched = (match l with
          | .message .. | .timeout _ => EnumeratedNetwork.schedHandle st.sched tr
          | .interrupt => st.sched)
    | .global g =>
      if EnumeratedNetwork.TransitionOk st tr then
        st'.nodes = st.nodes ∧
        st'.sched = (match g with
          | .stabilize => { st.sched with stable := true }
          | .tick => { st.sched with time := st.sched.time + 1 }
          | .noop => st.sched)
      else
        st'.nodes = st.nodes ∧
        st'.sched = st.sched := by
  intro st'
  rcases tr with g | ⟨dest, ctx, l⟩
  · by_cases hok : EnumeratedNetwork.TransitionOk st
        (.global g : Transition Nonce)
    · simp only [hok, ite_true, st', nextSt, EnumeratedNetwork.nextState,
          not_true_eq_false, dite_false]
      cases g <;> simp
    · simp only [hok, ite_false, st', nextSt, EnumeratedNetwork.nextState,
          not_false_eq_true, dite_true]
      simp
  · by_cases hok : EnumeratedNetwork.TransitionOk st
        (.local_ dest ctx l : Transition Nonce)
    · simp only [hok, ite_true, st', nextSt, EnumeratedNetwork.nextState,
          not_true_eq_false, dite_false]
      have hg : st.nodes[dest]!.get hok.2.1 = st.nodes[dest]!.get! :=
        Option.get_eq_get! _
      have hp := hD.procedures_get! hok.1 hok.2.1 st.sched.signed
        (stepTime st dest)
      have hsz := nodesAtDir_size hD hok.1 hok.2.1
      have hidp : idOf st.nodes[dest]!.get!.params.dir
          (EnumeratedNetwork.nodeProcedures crypto st.nodes[dest]!.get!.params.dir
            (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed (stepTime st dest)) =
          idProcedures crypto (EnumeratedNetwork.honestNodes st.nodes) st.sched.signed
            (stepTime st dest) := by
        simp only [idOf, idProcedures, EnumeratedNetwork.nodeProcedures]
        rw [show st.nodes[dest]!.get!.params.dir.size =
          (EnumeratedNetwork.honestNodes st.nodes).length from hsz]
      simp only [stepTime] at hp hidp
      simp only [hg, stepHandle, stepInput, stepTime,
        CoreReqImplementation.program, CoreReqImplementation.handle,
        Runtime.Input.atNodes, hp]
      rw [handleHelper_lift codec _ st.nodes[dest]!.get!.params.dir _ ∅ ctx _
        (fun _ _ _ _ => rfl), hidp]
      simp only [Prod.map_fst, Prod.map_snd, id_eq, Finset.empty_union]
      exact ⟨rfl, rfl⟩
    · simp only [hok, ite_false, st', nextSt, EnumeratedNetwork.nextState,
          not_false_eq_true, dite_true]
      cases l <;> simp

theorem honestNodes_same (nodes : List (Option CoreReqImplementation.Node))
    (nodes' : List (Option CoreReqImplementation.Node))
    (h1 : nodes'.length = nodes.length)
    (h2 : ∀ i : Nat, i < nodes.length → nodes'[i]!.isSome = nodes[i]!.isSome) :
    EnumeratedNetwork.honestNodes nodes' = EnumeratedNetwork.honestNodes nodes := by
  apply List.ext_getElem
  · simp [EnumeratedNetwork.honestNodes, h1, List.length_map]
  · intro i hi1 hi2
    simp only [EnumeratedNetwork.honestNodes, List.getElem_map]
    have hi : i < nodes.length := by
      simpa [EnumeratedNetwork.honestNodes, Dafny.Seq.length_gen] using hi2
    have := h2 i hi
    rwa [getElem!_pos nodes' i (by omega), getElem!_pos nodes i hi] at this

theorem interpretParams_same
    (nodes : List (Option CoreReqImplementation.Node))
    (nodes' : List (Option CoreReqImplementation.Node))
    (h1 : nodes'.length = nodes.length)
    (h2 : ∀ i : Nat, i < nodes.length → nodes'[i]!.isSome = nodes[i]!.isSome)
    (h3 : ∀ i : Nat, i < nodes.length ∧ nodes[i]!.isSome = true →
      nodes'[i]!.get!.params = nodes[i]!.get!.params) :
    EnumeratedNetwork.honestNodes nodes' = EnumeratedNetwork.honestNodes nodes ∧
    interpretParams nodes' = interpretParams nodes := by
  have hh := honestNodes_same nodes nodes' h1 h2
  refine ⟨hh, ?_⟩
  unfold interpretParams
  simp only [hh, h1]
  by_cases hc : SeqUtil.find (EnumeratedNetwork.honestNodes nodes) < nodes.length ∧
      nodes[SeqUtil.find (EnumeratedNetwork.honestNodes nodes)]!.isSome = true
  · have hc' : SeqUtil.find (EnumeratedNetwork.honestNodes nodes) < nodes.length ∧
        nodes'[SeqUtil.find (EnumeratedNetwork.honestNodes nodes)]!.isSome = true :=
      ⟨hc.1, by rw [h2 _ hc.1]; exact hc.2⟩
    simp only [hc, hc', and_self, ↓reduceIte, h3 _ hc]
  · have hc' : ¬ (SeqUtil.find (EnumeratedNetwork.honestNodes nodes) < nodes.length ∧
        nodes'[SeqUtil.find (EnumeratedNetwork.honestNodes nodes)]!.isSome = true) := by
      rintro ⟨a, b⟩; exact hc ⟨a, by rw [← h2 _ a]; exact b⟩
    simp only [hc, hc', ↓reduceIte]

theorem remove_has (xs : List Key) (key : Key) (k : Key)
    (h : k ∈ xs ∧ k ≠ key) : k ∈ CoreImplementation.remove xs key := by
  obtain ⟨hk, hne⟩ := h
  induction xs with
  | nil => simp at hk
  | cons a t ih =>
    rw [CoreImplementation.remove]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero,
      List.drop_succ_cons, List.drop_zero, List.mem_append]
    rcases List.mem_cons.1 hk with rfl | hk'
    · left; simp [hne]
    · right; exact ih hk'

theorem mc_replica_releaseKey (node : CoreReqImplementation.Node)
    (key : Key) (h : ReplicaOk node) :
    ReplicaOk (CoreReqImplementation.releaseKey node key) := by
  unfold CoreReqImplementation.releaseKey
  split
  · intro k hk
    simp only [KeyMap.mem_erase] at hk
    obtain ⟨h1, h2, h3⟩ := h k hk.2
    refine ⟨?_, by simp [hk.1, h2], h3⟩
    have := remove_has _ _ _ ⟨h1, hk.1⟩
    simpa [CoreReqImplementation.Node.arrivals_eq] using this
  · exact h

theorem replica_release (node : CoreReqImplementation.Node)
    (keys : List Key) (h : ReplicaOk node) :
    ReplicaOk (CoreReqImplementation.release node keys) := by
  induction hn :
      keys.length using Nat.strong_induction_on generalizing keys node with
  | _ n ih =>
    rw [CoreReqImplementation.release]
    by_cases hk : keys.length = 0
    · simp only [hk, ↓reduceDIte]; exact h
    · simp only [hk, ↓reduceDIte]
      exact ih _ (by simp; omega) _ _ (mc_replica_releaseKey _ _ h) rfl

theorem mc_replicaOk_of (n n' : CoreReqImplementation.Node)
    (h1 : n'.held = n.held)
    (h2 : n'.arrivals = n.arrivals) (h3 : n'.since = n.since)
    (h4 : n'.params = n.params)
    (h : ReplicaOk n) : ReplicaOk n' := by
  intro k hk
  rw [h1] at hk
  obtain ⟨a, b, c⟩ := h k hk
  exact ⟨h2 ▸ a, h3 ▸ b, h4 ▸ c⟩

theorem replica_pre3 (node : CoreReqImplementation.Node)
    (ctx : CoreReqAPI.Context) (now : Time) (h : ReplicaOk node) :
    ReplicaOk (pre3 node ctx now) := by
  have hA : ReplicaOk
      (CoreReqImplementation.adopt node (ctx.newCertificate) now) := by
    unfold CoreReqImplementation.adopt
    split
    · intro k hk
      obtain ⟨a, b, c⟩ := h k hk
      exact ⟨a, by simpa using b, c⟩
    · exact h
  have hR := replica_release _ (ctx.executed) hA
  unfold pre3
  dsimp only
  split
  · exact mc_replicaOk_of _ _ rfl rfl rfl rfl hR
  · exact hR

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

theorem mc_schedTransmit_facts {Nonce : Type}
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

theorem mc_schedHandle_facts {Nonce : Type} (sched : EnumeratedNetwork.Schedule)
    (tr : Transition Nonce) :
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

theorem replica_preM (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node)
    (rt : NodeRuntime.Input TxBuf CoreReqAPI.Context LazySignature)
    (h : ReplicaOk node) : ReplicaOk (preM codec node rt) := by
  have h3 := replica_pre3 (woke node) rt.ctx (now node rt)
    (mc_replicaOk_of _ _ rfl rfl rfl rfl h)
  have hAd : ∀ n, ReplicaOk n →
      ReplicaOk (CoreReqImplementation.admit_ codec n rt) := by
    intro n hn k hk
    have hS := admit_shape codec n rt
    dsimp only at hS
    obtain ⟨s1, -, -, -, -, -, -, -, s10, s11, s12⟩ := hS
    by_cases hk0 : k ∈ n.held
    · obtain ⟨a, b, c⟩ := hn k hk0
      exact ⟨s11 k a, s12 k b, by rw [s1]; exact c⟩
    · obtain ⟨a, -, b, c⟩ := s10 k ⟨hk, hk0⟩
      exact ⟨b, a, by rw [s1]; exact c⟩
  have hA : ReplicaOk (preA codec node rt) := by
    unfold preA
    dsimp only
    split
    · exact hAd _ h3
    · have hL := learn_fields codec (CoreReqImplementation.admit_ codec
        (pre3 (woke node) rt.ctx (now node rt)) rt) rt (now node rt)
      dsimp only at hL
      obtain ⟨l1, l2, l3, -, l5, -⟩ := hL
      have hA0 := hAd _ h3
      intro k hk
      rw [l1] at hk
      obtain ⟨a, b, c⟩ := hA0 k hk
      exact ⟨l2 ▸ a, l5 k b, by rw [l3]; exact c⟩
  have hF := preM_frame codec node rt
  dsimp only at hF
  rw [hF]
  exact mc_replicaOk_of _ _ rfl rfl rfl rfl hA

theorem replica_install (n : CoreReqImplementation.Node)
    (inst : Option (SeqNum × CoreAPI.ExpectedQ)) (h : ReplicaOk n) :
    ReplicaOk (CoreReqImplementation.install n inst) := by
  rcases inst with _ | ⟨num, exp⟩
  · exact h
  · unfold CoreReqImplementation.install
    exact replica_release _ _ (mc_replicaOk_of _ _ rfl rfl rfl rfl h)

theorem mc_stepNode_timeout {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    (st : State) (tr : Transition Nonce)
    (h1 : (match tr with | .local_ _ _ _ => True | .global _ => False) ∧
      EnumeratedNetwork.TransitionOk st tr)
    (h2 : match tr with
      | .local_ dest _ _ => NodeInvar st st.nodes[dest]!.get! dest
      | .global _ => True)
    (h5 : match tr with | .local_ _ _ (.timeout _) => True | _ => False) :
    match tr with
    | .local_ dest _ _ =>
      let node := st.nodes[dest]!.get!
      let node' := (stepHandle crypto codec st tr).1
      let txs := (stepHandle crypto codec st tr).2
      let sched' :=
          EnumeratedNetwork.schedTransmit crypto addr (EnumeratedNetwork.schedHandle st.sched tr)
            (lift st.nodes[dest]!.get!.params.dir txs) dest
      let t' := if dest ∈ sched'.donet then sched'.donet.get! dest else 0
      node'.params = node.params ∧
      node'.time ≤ t' ∧
      ReplicaOk node' ∧
      TxsOk codec txs ∧
      (node'.awake = false → node' = CoreReqImplementation.init node'.params)
    | .global _ => True := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · trivial
  cases l with
  | interrupt => exact h5.elim
  | message _ _ _ _ => exact h5.elim
  | timeout ltime =>
  obtain ⟨-, hd, hs, hle⟩ := h1
  dsimp only at h2 ⊢
  have hSH := mc_schedHandle_facts (Nonce := Nonce) st.sched
      (.local_ dest ctx (.timeout ltime))
  dsimp only at hSH
  rw [schedTransmit_donet]
  have hsz := h2.size
  have hrep := h2.replica
  have hnet := stepInput_netSys crypto st (.local_ dest ctx (.timeout ltime))
  have hdon := hSH.2.2.2.2.2.2.2.2.1 hle
  clear hSH
  have ht' : (if dest ∈ (EnumeratedNetwork.schedHandle st.sched
        (.local_ dest ctx (.timeout ltime) :
            Transition Nonce)).donet
      then (EnumeratedNetwork.schedHandle st.sched
        (.local_ dest ctx (.timeout ltime) : Transition
             Nonce)).donet.get! dest
      else 0) =
        if ltime > stepTime st dest then ltime else stepTime st dest := by
    rw [hdon]
    unfold stepTime
    have hgi : (st.sched.donet.insert dest ltime).get! dest = ltime := by
      simp only [Dafny.Map.get!, Dafny.Map.get?_insert, Option.get!_some]
    by_cases hm : dest ∈ st.sched.donet
    · by_cases hg : ltime > st.sched.donet.get! dest
      · simp only [hg, or_true, ↓reduceIte, Dafny.Map.mem_insert, hm, hgi]
      · simp [hm, hg]
    · simp only [hm, not_false_eq_true, true_or, ↓reduceIte,
          Dafny.Map.mem_insert, hgi]
      unfold Time at *
      split <;> omega
  rw [ht']
  have htime := h2.time
  have hT := handle_timeout_below codec st.nodes[dest]!.get!
    (stepInput crypto st (.local_ dest ctx (.timeout ltime))) trivial hnet hsz
  simp only [stepInput, EnumeratedNetwork.transitionEvent] at hT
  simp only [stepHandle, stepInput, EnumeratedNetwork.transitionEvent]
  have hasl := h2.asleep
  clear h5 h2
  generalize st.nodes[dest]!.get! = node at *
  by_cases hi : Idle node ctx
  · simp only [hi, ↓reduceIte] at hT
    rw [hT]
    refine ⟨rfl, ?_, hrep, ?_, hasl⟩
    · show node.time ≤ _
      unfold Time at *
      split <;> omega
    · intro tx htx; simp at htx
  · simp only [hi, ↓reduceIte] at hT
    rw [hT]
    have hS := suspect_fields node ctx.expected
      (if ltime > node.time then ltime else node.time)
    have hTo := timeoutTxs_ok codec node ctx
        (if ltime > node.time then ltime else node.time)
    obtain ⟨n1, hS⟩ : ∃ n1 : CoreReqImplementation.Node,
        CoreReqImplementation.suspect node ctx.expected
          (if ltime > node.time then ltime else node.time) =
        { node with suspected := n1.suspected } := ⟨_, hS⟩
    simp only [hS]
    have haw : node.awake = true := by
      cases ha : node.awake
      · exact absurd (by simp [Idle, ha]) hi
      · rfl
    refine ⟨by trivial, ?_,
      mc_replicaOk_of _ _ rfl rfl rfl rfl hrep, ?_, fun h => ?_⟩
    · unfold Time at *
      split <;> split <;> omega
    · simp only [Finset.empty_union]; exact hTo
    · exact absurd (h.symm.trans haw) Bool.false_ne_true

theorem mc_step_other (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node)
    (rt : NodeRuntime.Input TxBuf CoreReqAPI.Context
        LazySignature) (n T : Nat)
    (hev : match rt.evt with | .timeout _ => False | _ => True)
    (hnet : NetSys (below n) rt.sys) (henv : rt.env = ∅)
    (hsz : node.params.size = n)
    (ht : node.time ≤ T) (hrep : ReplicaOk node) :
    let node' := (hh codec node rt).1
    let out := (hh codec node rt).2
    node'.params = node.params ∧
    node'.time ≤ T ∧
    ReplicaOk node' ∧
    TxsOk codec out ∧
    node'.awake = true := by
  intro node' out
  have hO := handle_other_below codec node rt hev hnet hsz
  dsimp only at hO
  obtain ⟨o1, o2⟩ := hO
  have hnode : node' = postOf codec node rt := o1
  have hout : out = otherTxs codec node rt := by
    simp only [out]
    rw [o2, henv, Finset.empty_union]
  have hM := preM_same codec node rt
  have hI := install_fields (preM codec node rt) (rt.ctx.installed ())
  dsimp only at hI
  rw [hnode, hout]
  refine ⟨?_, ?_, replica_install _ _ (replica_preM codec node rt hrep),
    otherTxs_ok codec node rt, postOf_awake codec node rt⟩
  · show (CoreReqImplementation.install _ _).params = _
    rw [hI.1.1, hM.1]
  · show (CoreReqImplementation.install _ _).time ≤ _
    rw [hI.1.2.1, hM.2.1]; exact ht

theorem mc_stepNode_other {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    (st : State) (tr : Transition Nonce)
    (h1 : (match tr with | .local_ _ _ _ => True | .global _ => False) ∧
      EnumeratedNetwork.TransitionOk st tr)
    (h2 : match tr with
      | .local_ dest _ _ => NodeInvar st st.nodes[dest]!.get! dest
      | .global _ => True)
    (h5 : match tr with | .local_ _ _ (.timeout _) => False | _ => True) :
    match tr with
    | .local_ dest _ _ =>
      let node := st.nodes[dest]!.get!
      let node' := (stepHandle crypto codec st tr).1
      let txs := (stepHandle crypto codec st tr).2
      let sched' :=
          EnumeratedNetwork.schedTransmit crypto addr (EnumeratedNetwork.schedHandle st.sched tr)
            (lift st.nodes[dest]!.get!.params.dir txs) dest
      let t' := if dest ∈ sched'.donet then sched'.donet.get! dest else 0
      node'.params = node.params ∧
      node'.time ≤ t' ∧
      ReplicaOk node' ∧
      TxsOk codec txs ∧
      (node'.awake = false → node' = CoreReqImplementation.init node'.params)
    | .global _ => True := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · trivial
  obtain ⟨-, hd, hs, hle⟩ := h1
  dsimp only at h2 ⊢
  have hSH := mc_schedHandle_facts st.sched (.local_ dest ctx l)
  dsimp only at hSH
  rw [schedTransmit_donet]
  have hnet := stepInput_netSys crypto st (.local_ dest ctx l)
  have hdon := hSH.2.2.2.2.2.2.2.1 dest (Or.inr (by cases l <;> simp_all))
  clear hSH
  have ht' : (if dest ∈ (EnumeratedNetwork.schedHandle st.sched
        (.local_ dest ctx l : Transition Nonce)).donet
      then (EnumeratedNetwork.schedHandle st.sched
        (.local_ dest ctx l : Transition Nonce)).donet.get! dest
      else 0) = stepTime st dest := by
    unfold stepTime
    by_cases hm : dest ∈ st.sched.donet
    · simp only [hdon.1.2 hm, hm, ↓reduceIte, hdon.2 hm]
    · simp only [show dest ∉ (EnumeratedNetwork.schedHandle st.sched
        (.local_ dest ctx l : Transition Nonce)).donet from
        fun h => hm (hdon.1.1 h), hm, ↓reduceIte]
  rw [ht']
  simp only [stepHandle]
  obtain ⟨o1, o2, o3, o4, o5⟩ := mc_step_other codec st.nodes[dest]!.get! _
    st.nodes.length (stepTime st dest) (by cases l <;> simp_all [stepInput,
      EnumeratedNetwork.transitionEvent]) hnet rfl h2.size h2.time h2.replica
  exact ⟨o1, o2, o3, o4, fun h => absurd (h.symm.trans o5) Bool.false_ne_true⟩

theorem stepNode {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    (st : State) (tr : Transition Nonce)
    (h1 : (match tr with | .local_ _ _ _ => True | .global _ => False) ∧
      EnumeratedNetwork.TransitionOk st tr)
    (h2 : match tr with
      | .local_ dest _ _ => NodeInvar st st.nodes[dest]!.get! dest
      | .global _ => True) :
    match tr with
    | .local_ dest _ _ =>
      let node := st.nodes[dest]!.get!
      let node' := (stepHandle crypto codec st tr).1
      let txs := (stepHandle crypto codec st tr).2
      let sched' :=
          EnumeratedNetwork.schedTransmit crypto addr (EnumeratedNetwork.schedHandle st.sched tr)
            (lift st.nodes[dest]!.get!.params.dir txs) dest
      let t' := if dest ∈ sched'.donet then sched'.donet.get! dest else 0
      node'.params = node.params ∧
      node'.time ≤ t' ∧
      ReplicaOk node' ∧
      TxsOk codec txs ∧
      (node'.awake = false → node' = CoreReqImplementation.init node'.params)
    | .global _ => True := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · trivial
  cases l with
  | timeout ltime =>
    exact mc_stepNode_timeout crypto (addr := addr) codec st
        (.local_ dest ctx (.timeout ltime)) h1 h2 trivial
  | interrupt => exact mc_stepNode_other crypto (addr := addr) codec st
                  (.local_ dest ctx .interrupt) h1 h2 trivial
  | message created src msg presigs =>
    exact mc_stepNode_other crypto (addr := addr) codec st
      (.local_ dest ctx (.message created src msg presigs)) h1 h2 trivial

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
               sigs := tx.sigs } : EnumeratedNetwork.MessageEvent)) :=
  mc_schedTransmit_facts crypto (addr := addr) sched d txs src hd hb

theorem schedHandle_facts {Nonce : Type} (sched : EnumeratedNetwork.Schedule)
    (tr : Transition Nonce) :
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
     | _ => True) :=
  mc_schedHandle_facts sched tr

theorem mc_step_cases {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes Message)
    (st : State) (tr : Transition Nonce)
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
        (.global g : Transition Nonce)
    · simp only [hok, ↓reduceIte] at hN
      obtain ⟨a, b⟩ := hN
      refine ⟨a, ?_⟩
      simp only [st', b]
      cases g <;> rfl
    · simp only [hok, ↓reduceIte] at hN
      exact ⟨hN.1, by simp only [st', hN.2]⟩
  · dsimp only at hN
    by_cases hok : EnumeratedNetwork.TransitionOk st
        (.local_ dest ctx l : Transition Nonce)
    · right
      simp only [hok, ↓reduceIte] at hN
      exact ⟨hok, hN⟩
    · left
      simp only [hok, ↓reduceIte] at hN
      refine ⟨hN.1, ?_⟩
      simp only [st', hN.2]
      cases l <;> first
          | rfl | exact (mc_schedHandle_facts (Nonce := Nonce) st.sched _).2.2.2.1

theorem mc_set_get (nodes : List (Option CoreReqImplementation.Node))
    (d i : Nat) (x : CoreReqImplementation.Node) :
    (nodes.set d (some x))[i]! = if d = i ∧
      i < nodes.length then some x else nodes[i]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set]
  by_cases h : d = i
  · subst h
    by_cases hl : d < nodes.length
    · simp [hl]
    · simp [hl]
  · simp [h]

end CoreReqRemoveNetwork
