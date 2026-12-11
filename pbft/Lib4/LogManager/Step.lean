import Lib4.LogManager.Handler

open Runtime (NodeID Time Event Future)
open NodeRuntime (Verifier)
open ProtocolDefinitions (SeqNum Counter)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace LogManagerRemoveNetwork

variable {NonceC : Type} {crypto : EnumeratedNetwork.Cryptosystem NonceC}

noncomputable def stepInput {Nonce : Type} (crypto : Cryptosystem Nonce)
    (st : LogManagerNetwork.State) (tr : LogManagerNetwork.Transition Nonce) :
    NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature :=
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
      ctx := ProofBuilder.Sig.ctx0 (AbstractLogManager.sig Unit Unit Unit),
      evt := EnumeratedNetwork.transitionEvent crypto tr }

theorem honestNodes_length
    (nodes : List (Option LogManagerImplementation.Node)) :
    (EnumeratedNetwork.honestNodes nodes).length = nodes.length := by
  simp [EnumeratedNetwork.honestNodes]

theorem nodesAtDir_size {Nonce : Type} {crypto : Cryptosystem Nonce} {addr : EnumeratedNetwork.Addresses crypto.members}
    {st : LogManagerNetwork.State} (hD : NodesAtDir crypto addr st) {i : Nat}
    (hi : i < st.nodes.length) (hs : st.nodes[i]!.isSome = true) :
    st.nodes[i]!.get!.params.size = (EnumeratedNetwork.honestNodes st.nodes).length := by
  have h := hD i _ (honestNode_iff_get!.2 ⟨hi, hs, rfl⟩)
  show st.nodes[i]!.get!.params.dir.size = _
  rw [h.2, honestNodes_length]

theorem nodesAtDir_dir {Nonce : Type} {crypto : Cryptosystem Nonce} {addr : EnumeratedNetwork.Addresses crypto.members}
    {st : LogManagerNetwork.State} (hD : NodesAtDir crypto addr st) {i : Nat}
    (hi : i < st.nodes.length) (hs : st.nodes[i]!.isSome = true) :
    (crypto.directory addr) = st.nodes[i]!.get!.params.dir.dir :=
  (hD i _ (honestNode_iff_get!.2 ⟨hi, hs, rfl⟩)).1.symm

theorem nodesAtDir_of_params {Nonce : Type} {crypto : Cryptosystem Nonce} {addr : EnumeratedNetwork.Addresses crypto.members}
    {st st' : LogManagerNetwork.State} (hD : NodesAtDir crypto addr st)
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
    (st : LogManagerNetwork.State) (tr : LogManagerNetwork.Transition Nonce) :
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
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (st : LogManagerNetwork.State) (tr : LogManagerNetwork.Transition Nonce) :
    LogManagerImplementation.Node × TxBuf :=
  match tr with
  | .local_ dest _ _ => hh codec st.nodes[dest]!.get! (stepInput crypto st tr)
  | .global _ => default

theorem stepHandle_below {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (st : LogManagerNetwork.State) (dest : Nat) (ctx : LogManagerAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) :
    ∀ tx ∈ (stepHandle crypto codec st (.local_ dest ctx l)).2,
      tx.dest < st.nodes.length := by
  intro tx htx
  have := handleHelper_below codec st.nodes[dest]!.get!
    (EnumeratedNetwork.honestNodes st.nodes).length
    (stepInput crypto st (.local_ dest ctx l)) rfl rfl tx htx
  rwa [honestNodes_length] at this

theorem stepHandle_below_dir {Nonce : Type} {crypto : Cryptosystem Nonce} {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    {st : LogManagerNetwork.State} (hD : NodesAtDir crypto addr st) {dest : Nat}
    (hi : dest < st.nodes.length) (hs : st.nodes[dest]!.isSome = true)
    (ctx : LogManagerAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce) :
    ∀ tx ∈ (stepHandle crypto codec st (.local_ dest ctx l)).2,
      tx.dest < st.nodes[dest]!.get!.params.dir.size := by
  intro tx htx
  have h := (hD dest _ (honestNode_iff_get!.2 ⟨hi, hs, rfl⟩)).2
  simp only at h
  rw [h]
  exact stepHandle_below crypto codec st dest ctx l tx htx

theorem nextState_shape {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (st : LogManagerNetwork.State) (tr : LogManagerNetwork.Transition Nonce)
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
        (.global g : LogManagerNetwork.Transition Nonce)
    · simp only [hok, ite_true, st', nextSt, EnumeratedNetwork.nextState,
          not_true_eq_false, dite_false]
      cases g <;> simp
    · simp only [hok, ite_false, st', nextSt, EnumeratedNetwork.nextState,
          not_false_eq_true, dite_true]
      simp
  · by_cases hok : EnumeratedNetwork.TransitionOk st
        (.local_ dest ctx l : LogManagerNetwork.Transition Nonce)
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
        LogManagerImplementation.program, LogManagerImplementation.handle,
        Runtime.Input.atNodes, hp]
      rw [handleHelper_lift codec _ st.nodes[dest]!.get!.params.dir _ ∅ ctx _
        (fun _ _ _ _ => rfl), hidp]
      simp only [Prod.map_fst, Prod.map_snd, id_eq, Finset.empty_union]
      exact ⟨rfl, rfl⟩
    · simp only [hok, ite_false, st', nextSt, EnumeratedNetwork.nextState,
          not_false_eq_true, dite_true]
      cases l <;> simp

theorem honestNodes_same (nodes : List (Option LogManagerImplementation.Node))
    (nodes' : List (Option LogManagerImplementation.Node))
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
    (nodes : List (Option LogManagerImplementation.Node))
    (nodes' : List (Option LogManagerImplementation.Node))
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

theorem execute_mono (wf : Runtime.Message → Bool) (size : NodeID)
    (l : ExecutionLedger.Ledger) (budget : Nat) (stop : SeqNum) :
    let r := (ExecutionLedger.execute wf size l budget stop).1
    r.low = l.low ∧ r.exec ≥ l.exec := by
  intro r
  induction budget generalizing l with
  | zero =>
    simp only [r]
    rw [ExecutionLedger.execute]
    simp
  | succ b ih =>
    simp only [r]
    rw [ExecutionLedger.execute]
    by_cases hc : b + 1 = 0 ∨ l.exec ∉ l.log ∨ l.exec ≥ stop
    · simp only [hc, ↓reduceDIte]
      simp
    · simp only [hc, ↓reduceDIte]
      have h1 : (ExecutionLedger.executeOne wf size l).1.low = l.low ∧
          (ExecutionLedger.executeOne wf size l).1.exec = l.exec + 1 :=
        ⟨(ExecutionLedger.executeOne_fields wf size l).2.2.2.2,
          (ExecutionLedger.executeOne_fields wf size l).2.2.1⟩
      obtain ⟨a, b'⟩ := ih (ExecutionLedger.executeOne wf size l).1
      simp only [Nat.add_sub_cancel]
      refine ⟨a.trans h1.1, ?_⟩
      have := b'
      rw [h1.2] at this
      unfold SeqNum at *
      omega

theorem stepLedger_mono (node : LogManagerImplementation.Node)
    (ctx : LogManagerAPI.Context) :
    (stepLedger node ctx).low = node.ledger.low ∧
      (stepLedger node ctx).exec ≥ node.ledger.exec := by
  unfold stepLedger ExecutionLedger.step
  dsimp only
  have hR : (ExecutionLedger.record node.ledger (ctx.record)).low =
      node.ledger.low ∧
      (ExecutionLedger.record node.ledger (ctx.record)).exec =
        node.ledger.exec := by
    unfold ExecutionLedger.record
    split <;> exact ⟨rfl, rfl⟩
  split
  · unfold ExecutionLedger.run
    obtain ⟨a, b⟩ := execute_mono ctx.wellformed node.params.issuers
      (ExecutionLedger.record node.ledger (ctx.record)) _ _
    exact ⟨a.trans hR.1, hR.2 ▸ b⟩
  · exact ⟨hR.1, Nat.le_of_eq hR.2.symm⟩

theorem mc_countedVote_some
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node) (verify : Verifier) (evt : Event)
    (num : SeqNum) (r : CheckpointCodec.Record) (ok : Future)
    (h : LogManagerImplementation.countedVote codec node verify evt =
        some (num, r, ok)) : r.src < node.params.size ∧
    (match codec.dec r.raw with
      | some (.rawCheckpoint cnum _) => cnum = num
      | _ => False) ∧
    ok = verify r.src r.raw r.sig := by
  unfold LogManagerImplementation.countedVote at h
  rcases evt with _ | _ | ⟨m, sg⟩
  · simp at h
  · simp at h
  · dsimp only at h
    split_ifs at h
    rcases hm : codec.dec m with _ | ⟨_ | _ | ⟨voter, craw⟩ | _ | _⟩ <;>
      simp only [hm] at h <;> try (simp at h; done)
    split_ifs at h with h1
    rcases hc : codec.dec craw with _ | ⟨_ | _ | _ | ⟨cnum, st⟩ | _⟩ <;>
      simp only [hc] at h <;> try (simp at h; done)
    split_ifs at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨Nat.lt_of_not_le h1, ?_, rfl⟩
    simp only [hc]

theorem count_records {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LogManagerImplementation.Message) (priv : Private)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature)
    (h1 : ∀ a b c, rt.sys.verify a b c () = verifier crypto priv a b c ())
    (h2 : ∀ n (i : Nat), n ∈ node.ckvotes ∧ i < (node.ckvotes.get! n).length →
      RecordOk codec (verifier crypto priv) node.params.size n
        (node.ckvotes.get! n)[i]!) :
    let n' := LogManagerImplementation.count codec node rt
    ∀ n (i : Nat), n ∈ n'.ckvotes ∧ i < (n'.ckvotes.get! n).length →
      RecordOk codec (verifier crypto priv) node.params.size n
        (n'.ckvotes.get! n)[i]! := by
  intro n' n i ⟨hn, hi⟩
  simp only [n'] at hn hi ⊢
  unfold LogManagerImplementation.count at hn hi ⊢
  dsimp only at hn hi ⊢
  rcases hv :
      LogManagerImplementation.countedVote codec node rt.sys.verify rt.evt with
    _ | ⟨num, r, ok⟩
  · simp only [hv] at hn hi ⊢
    exact h2 n i ⟨hn, hi⟩
  · simp only [hv] at hn hi ⊢
    obtain ⟨hs, hr, hok⟩ :=
        mc_countedVote_some codec node rt.sys.verify rt.evt num r ok hv
    by_cases hk : ok () = true
    · simp only [hk, ↓reduceIte] at hn hi ⊢
      by_cases he : n = num
      · subst he
        simp only [Dafny.Map.get!, Dafny.Map.get?_insert, Option.get!_some]
            at hi ⊢
        unfold LogManagerImplementation.records at hi ⊢
        by_cases hm : n ∈ node.ckvotes
        · simp only [hm, ↓reduceDIte] at hi ⊢
          have hg : node.ckvotes.get n hm = node.ckvotes.get! n := by
            simp [Dafny.Map.get!, Dafny.Map.get_eq_get? _ _ hm]
          rw [hg] at hi ⊢
          by_cases hi' : i < (node.ckvotes.get! n).length
          · rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hi',
              ← List.getElem!_eq_getElem?_getD]
            exact h2 n i ⟨hm, hi'⟩
          · have hi2 : i = (node.ckvotes.get! n).length := by
              simp only [List.length_append, List.length_singleton] at hi; omega
            subst hi2
            rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right
                (Nat.le_refl _)]
            simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            refine ⟨hs, hr, ?_⟩
            rw [← h1, ← hok]; exact hk
        · simp only [hm, ↓reduceDIte, List.nil_append, List.length_singleton]
              at hi ⊢
          have : i = 0 := by omega
          subst this
          simp only [List.getElem!_cons_zero]
          refine ⟨hs, hr, ?_⟩
          rw [← h1, ← hok]; exact hk
      · simp only [Dafny.Map.mem_insert, he, false_or] at hn
        simp only [Dafny.Map.get!, Dafny.Map.get?_insert_of_ne _ _ _ _ he]
            at hi ⊢
        exact h2 n i ⟨hn, hi⟩
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hn hi ⊢
      exact h2 n i ⟨hn, hi⟩

theorem pre4_ck {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LogManagerImplementation.Message) (priv : Private)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature)
    (h1 : match rt.evt with | .timeout _ => False | _ => True)
    (h2 : ∀ a b c, rt.sys.verify a b c () = verifier crypto priv a b c ())
    (h3 : CkNodeOk node ∧ CkAuthAt crypto codec priv node) :
    let n4 := pre4 codec node rt
    n4.params = node.params ∧ n4.ledger = node.ledger ∧ n4.snaps = node.snaps ∧
    n4.scert = node.scert ∧ n4.sstate = node.sstate ∧
    CkNodeOk n4 ∧ CkAuthAt crypto codec priv n4 := by
  intro n4
  obtain ⟨f1, f2, f3, f5, f6, -⟩ := pre4_fields codec node rt
  have hP3 := pre3_shape node rt.ctx
  have hC := mc_count_shape codec (pre3 node rt.ctx) rt
  have h3p : (pre3 node rt.ctx).params = node.params := by rw [hP3]
  have h3c : (pre3 node rt.ctx).ckvotes = node.ckvotes := by rw [hP3]
  have h3a : (pre3 node rt.ctx).answered = node.answered := by rw [hP3]
  have h3l : (pre3 node rt.ctx).ledger = node.ledger := by rw [hP3]
  have hMa : (preM codec node rt).answered = node.answered := by
    unfold preM; rw [hC]; exact h3a
  have hMl : (preM codec node rt).ledger = node.ledger := by
    unfold preM; rw [hC]; exact h3l
  have a3 : ∀ n (i : Nat), n ∈ (preM codec node rt).ckvotes ∧
      i < ((preM codec node rt).ckvotes.get! n).length →
      RecordOk codec (verifier crypto priv) node.params.size n
        ((preM codec node rt).ckvotes.get! n)[i]! := by
    have := count_records crypto codec priv (pre3 node rt.ctx) rt h2
      (by rw [h3p, h3c]; exact h3.2.1)
    rw [h3p] at this
    exact this
  have hAN :
      AnsweredFrom (preM codec node rt) (preK codec node rt) (now node rt) :=
    (answer_node codec (preM codec node rt) rt (now node rt)).2.2
  have hKl : (preK codec node rt).ledger = node.ledger := by
    have e := (pre4_keep codec node rt).2
    rw [e]
    show (keepOf codec (preM codec node rt) rt.ctx rt.evt).ledger = _
    rw [(keep_fields codec (preM codec node rt) rt.ctx rt.evt).1]
    exact hMl
  have hSN :
      AnsweredFrom (preK codec node rt) (pre4 codec node rt) (now node rt) :=
    (stale_node codec (preK codec node rt) rt ∅ (now node rt)).2.2.2
  have hn4ck : n4.ckvotes = (preM codec node rt).ckvotes := by
    show (pre4 codec node rt).ckvotes = _
    rw [(pre4_keep codec node rt).1]
    show (keepOf codec (preM codec node rt) rt.ctx rt.evt).ckvotes = _
    rw [(keep_fields codec (preM codec node rt) rt.ctx rt.evt).1]
  refine ⟨f1, f2, f3, f5, f6, ?_, ?_⟩
  · obtain ⟨c1, c2, c3⟩ := h3.1
    refine ⟨by rw [f2]; exact c1, by rw [f3, f2, f1]; exact c2, ?_⟩
    intro d hd
    show 0 < ((pre4 codec node rt).answered.get! d).1 ∧
      ((pre4 codec node rt).answered.get! d).1 ≤ (pre4 codec node rt).ledger.low
    rw [f2]
    rcases hSN d hd with ⟨hd1, e1⟩ | ⟨e1, hl⟩
    · rcases hAN d hd1 with ⟨hd2, e2⟩ | ⟨e2, hl⟩
      · rw [e1, e2]
        rw [hMa] at hd2 ⊢
        exact c3 d hd2
      · rw [e1, e2]
        rw [hMl] at hl ⊢
        exact ⟨hl, Nat.le_refl _⟩
    · rw [e1]
      rw [hKl] at hl ⊢
      exact ⟨hl, Nat.le_refl _⟩
  · refine ⟨?_, ?_, ?_⟩
    · rw [hn4ck, f1]; exact a3
    · rw [f2, f5, f6]; exact h3.2.2.1
    · exact sdigsOk_of_eq (pre4_sdigs codec node rt) f3 h3.2.2.2

theorem mc_stabilize_ck {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LogManagerImplementation.Message) (priv : Private)
    (verify : Verifier) (hash : Runtime.Hasher) (n : LogManagerImplementation.Node) (stable : Option
        (SeqNum × Runtime.Message × Runtime.Message))
    (hsize : n.params.size = priv.nodes.length)
    (hv : ∀ a b c, verify a b c () = verifier crypto priv a b c ())
    (hh : hash = crypto.hash)
    (hn : CkNodeOk n ∧ CkAuthAt crypto codec priv n) :
    let p := LogManagerImplementation.stabilize codec verify hash n stable
    (CkNodeOk p ∧ CkAuthAt crypto codec priv p) ∧ p.params = n.params ∧
    (∀ m, m ∈ p.snaps → m ∈ n.snaps ∧ p.snaps.get! m = n.snaps.get! m) ∧
    (∀ m, m ∈ n.snaps → m ∈ p.snaps ∨ m ≤ p.ledger.low) := by
  intro p
  simp only [p]
  unfold LogManagerImplementation.stabilize
  rcases stable with _ | ⟨num, cert, state⟩
  · exact ⟨hn, rfl, fun m hm => ⟨hm, rfl⟩, fun m hm => Or.inl hm⟩
  dsimp only
  split_ifs with hc
  swap
  · exact ⟨hn, rfl, fun m hm => ⟨hm, rfl⟩, fun m hm => Or.inl hm⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨hlow, hcs⟩ := hc
  rw [hh, stateDigest_eq hn.2.2.2] at hcs
  generalize hL : ExecutionLedger.install n.ledger num
    (CheckpointCodec.decodeState state).cnts = L
  have hLl : L.low = num ∧
      L.exec = (if num > n.ledger.exec then num else n.ledger.exec) := by
    rw [← hL]
    unfold ExecutionLedger.install ExecutionLedger.compact
    split_ifs <;> exact ⟨rfl, rfl⟩
  generalize hN1 : ({ n with
      ledger := L, scert := cert, sstate := state,
      fetched := n.fetched.filter (fun m => decide (m ≥ num)),
      snaps := n.snaps.filter (fun m => decide (m > num)),
      sdigs := n.sdigs.filter (fun m => decide (m > num)),
      ckvotes := n.ckvotes.filter (fun m => decide (m > num)) } :
      LogManagerImplementation.Node) = n1
  obtain ⟨c1, c2, c3⟩ := hn.1
  obtain ⟨a1, a2, a3⟩ := hn.2
  have hn1 : CkNodeOk n1 ∧ CkAuthAt crypto codec priv n1 := by
    subst hN1
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, sdigsOk_filter _ rfl rfl a3⟩
    · show L.low ≤ L.exec
      rw [hLl.1, hLl.2]; split_ifs <;> (unfold SeqNum at *; omega)
    · intro m hm
      simp only [Dafny.Map.mem_filter, decide_eq_true_eq] at hm
      obtain ⟨d1, d2, d3, d4⟩ := c2 m hm.1
      show L.low < m ∧ m ≤ L.exec ∧ _ ∧ _
      rw [hLl.1, hLl.2]
      refine ⟨hm.2, ?_, d3, d4⟩
      split_ifs <;> (unfold SeqNum at *; omega)
    · intro d hd
      obtain ⟨d1, d2⟩ := c3 d hd
      show 0 < (n.answered.get! d).1 ∧ (n.answered.get! d).1 ≤ L.low
      rw [hLl.1]
      exact ⟨d1, by unfold SeqNum at *; omega⟩
    · intro m i ⟨hm, hi⟩
      simp only [Dafny.Map.mem_filter, decide_eq_true_eq] at hm
      have hg :=
          Dafny.Map.get!_filter_of n.ckvotes (fun m => decide (m > num)) m
          (by simp [hm.2])
      simp only [hg] at hi ⊢
      exact a1 m i ⟨hm.1, hi⟩
    · show ckCheck crypto codec priv L.low cert = some state
      rw [hLl.1, ckCheck_iff crypto codec priv (by unfold SeqNum at *; omega)]
      rw [checkStable_ext codec verify (verifier crypto priv) _ _ _
        (fun a b c _ => hv a b c), hsize] at hcs
      exact hcs
  refine ⟨hn1, ?_, ?_, ?_⟩
  · rw [← hN1]
  · intro m hm
    subst hN1
    simp only [Dafny.Map.mem_filter, decide_eq_true_eq] at hm
    exact ⟨hm.1, Dafny.Map.get!_filter_of n.snaps _ m (by rw [Nat.ble_eq]; exact hm.2)⟩
  · intro m hm
    subst hN1
    by_cases hgt : m > num
    · left
      simp only [Dafny.Map.mem_filter, decide_eq_true_eq]
      exact ⟨hm, hgt⟩
    · right
      show m ≤ L.low
      rw [hLl.1]
      unfold SeqNum at *; omega

theorem msg_ck {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LogManagerImplementation.Message) (priv : Private)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature)
    (h1 : match rt.evt with | .timeout _ => False | _ => True)
    (h2 : node.params.size = priv.nodes.length)
    (h3 : ∀ a b c, rt.sys.verify a b c () = verifier crypto priv a b c ())
    (h4 : CkNodeOk node ∧ CkAuthAt crypto codec priv node)
    (hh : rt.sys.hash = crypto.hash) :
    let post := postOf codec node rt
    let c := castOf node rt.ctx
    CkNodeOk post ∧ CkAuthAt crypto codec priv post ∧
    post.params = node.params ∧
    post.ledger.exec ≥ node.ledger.exec ∧
    post.ledger.low ≥ node.ledger.low ∧
    (∀ n, n ∈ post.snaps →
      (n ∈ node.snaps ∧ post.snaps.get! n = node.snaps.get! n) ∨
        c = some (n, post.snaps.get! n)) ∧
    (c.isSome = true →
      node.ledger.exec < c.get!.1 ∧ c.get!.1 ≤ post.ledger.exec ∧
      (c.get!.1 ∈ post.snaps → post.snaps.get! c.get!.1 = c.get!.2)) ∧
    (∀ m, m ∈ node.snaps ∨ (c.isSome = true ∧ m = c.get!.1) →
      m ∈ post.snaps ∨ m ≤ post.ledger.low) := by
  intro post c
  obtain ⟨f1, f2, f3, f5, f6, ck4, au4⟩ :=
      pre4_ck crypto codec priv node rt h1 h3 h4
  obtain ⟨sm1, sm2⟩ := stepLedger_mono node rt.ctx
  obtain ⟨⟨c1, c2, c3⟩, a1, a2, a3⟩ := h4
  have hsin : CkNodeOk (snapIn codec node rt) ∧
      CkAuthAt crypto codec priv (snapIn codec node rt) := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_,
      sdigsOk_of_eq (pre4_sdigs codec node rt) f3 a3⟩
    · show (stepLedger node rt.ctx).low ≤ (stepLedger node rt.ctx).exec
      unfold SeqNum at *; omega
    · intro m hm
      change m ∈ (pre4 codec node rt).snaps at hm
      rw [f3] at hm
      obtain ⟨d1, d2, d3, d4⟩ := c2 m hm
      show (stepLedger node rt.ctx).low < m ∧
        m ≤ (stepLedger node rt.ctx).exec ∧
        (pre4 codec node rt).params.period > 0 ∧
          m % (pre4 codec node rt).params.period = 0
      rw [f1]
      refine ⟨by rw [sm1]; exact d1, Nat.le_trans d2 sm2, d3, d4⟩
    · intro d hd
      obtain ⟨d1, d2⟩ := ck4.answered d hd
      show 0 < ((pre4 codec node rt).answered.get! d).1 ∧
        ((pre4 codec node rt).answered.get! d).1 ≤ (stepLedger node rt.ctx).low
      rw [sm1, ← f2]
      exact ⟨d1, d2⟩
    · exact au4.1
    · show ckCheck crypto codec priv (stepLedger node rt.ctx).low
        (pre4 codec node rt).scert = some (pre4 codec node rt).sstate
      rw [sm1, f5, f6]; exact a2
  have hpar : (snapOut codec node rt).params = node.params := by
    unfold snapOut; dsimp only; split <;> exact f1
  have hlo : (snapOut codec node rt).ledger = stepLedger node rt.ctx := by
    unfold snapOut; dsimp only; split <;> rfl
  have hsout : CkNodeOk (snapOut codec node rt) ∧
      CkAuthAt crypto codec priv (snapOut codec node rt) ∧
      (∀ m, m ∈ (snapOut codec node rt).snaps →
        (m ∈ node.snaps ∧ (snapOut codec node rt).snaps.get! m =
          node.snaps.get! m) ∨
          c = some (m, (snapOut codec node rt).snaps.get! m)) ∧
      (c.isSome = true → node.ledger.exec < c.get!.1 ∧
        c.get!.1 = (stepLedger node rt.ctx).exec ∧
          c.get!.1 ∈ (snapOut codec node rt).snaps ∧
        (snapOut codec node rt).snaps.get! c.get!.1 = c.get!.2) := by
    simp only [c]
    unfold snapOut castOf
    dsimp only
    by_cases hcond :
        ExecutionLedger.reaches node.ledger (stepLedger node rt.ctx)
        node.params.period = true ∧
        (stepLedger node rt.ctx).exec > (stepLedger node rt.ctx).low
    · simp only [hcond, and_self, ↓reduceIte, Option.isSome_some,
          Option.get!_some]
      obtain ⟨hr, hgt⟩ := hcond
      simp only [ExecutionLedger.reaches, Bool.and_eq_true, decide_eq_true_eq,
          beq_iff_eq] at hr
      obtain ⟨⟨hp, hex⟩, hmod⟩ := hr
      obtain ⟨⟨s1, s2, s3⟩, s4, s5, s6⟩ := hsin
      refine ⟨⟨s1, ?_, s3⟩, ⟨s4, s5,
        sdigsOk_insert (snapIn codec node rt) _ _ hh rfl rfl s6⟩, ?_, fun _ =>
          ⟨hex, trivial, by simp, by simp [Dafny.Map.get!]⟩⟩
      · intro m hm
        simp only [Dafny.Map.mem_insert] at hm
        rcases hm with rfl | hm
        · show (stepLedger node rt.ctx).low < _ ∧
            _ ≤ (stepLedger node rt.ctx).exec ∧
            (pre4 codec node rt).params.period > 0 ∧
              _ % (pre4 codec node rt).params.period = 0
          rw [f1]
          exact ⟨hgt, Nat.le_refl _, hp, hmod⟩
        · exact s2 m hm
      · intro m hm
        simp only [Dafny.Map.mem_insert] at hm
        by_cases he : m = (stepLedger node rt.ctx).exec
        · subst he
          right
          simp [Dafny.Map.get!]
        · left
          have hm' : m ∈ (pre4 codec node rt).snaps := hm.resolve_left he
          rw [f3] at hm'
          refine ⟨hm', ?_⟩
          simp only [Dafny.Map.get!, Dafny.Map.get?_insert_of_ne _ _ _ _ he]
          show ((pre4 codec node rt).snaps.get? m).get! = _
          rw [f3]
    · simp only [hcond, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]
      refine ⟨hsin.1, hsin.2, fun m hm => ?_, fun h => absurd h (by simp)⟩
      left
      change m ∈ (pre4 codec node rt).snaps at hm
      rw [f3] at hm
      refine ⟨hm, ?_⟩
      show (pre4 codec node rt).snaps.get! m = _
      rw [f3]
  obtain ⟨o1, o2, o3, o4⟩ := hsout
  have hsub : ∀ m, m ∈ node.snaps → m ∈ (snapOut codec node rt).snaps := by
    intro m hm
    have hm' : m ∈ (pre4 codec node rt).snaps := by rw [f3]; exact hm
    unfold snapOut snapIn
    dsimp only
    split
    · exact (Dafny.Map.mem_insert _ _ _ _).2 (Or.inr hm')
    · exact hm'
  obtain ⟨p1, p2, p3, p4⟩ :=
    mc_stabilize_ck crypto codec priv rt.sys.verify rt.sys.hash (snapOut codec node rt)
    (rt.ctx.stable) (by rw [hpar]; exact h2) h3 hh ⟨o1, o2⟩
  have hSF := stabilize_fields codec rt.sys.verify rt.sys.hash (snapOut codec node rt)
      (rt.ctx.stable)
  dsimp only at hSF
  obtain ⟨-, -, -, -, -, q1, q2, -⟩ := hSF
  have hpost : post = LogManagerImplementation.stabilize codec rt.sys.verify rt.sys.hash
      (snapOut codec node rt) (rt.ctx.stable) := rfl
  rw [hpost]
  rw [hlo] at q1 q2
  refine ⟨p1.1, p1.2, p2.trans hpar, Nat.le_trans sm2 q2, by
      rw [← sm1]; exact q1, ?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨e1, e2⟩ := p3 m hm
    rw [e2]
    exact o3 m e1
  · intro hc
    obtain ⟨g1, g2, g3, g4⟩ := o4 hc
    refine ⟨g1, by rw [g2]; exact q2, fun hm => ?_⟩
    rw [(p3 _ hm).2, g4]
  · rintro m (hm | ⟨hc, rfl⟩)
    · exact p4 m (hsub m hm)
    · exact p4 _ (o4 hc).2.2.1

def TxsSigned (codec : Codec.Bytes LogManagerImplementation.Message)
    (hash : Runtime.Hasher)
    (snaps : Dafny.Map SeqNum Runtime.Message)
    (cast : Option (SeqNum × Runtime.Message))
    (txs : Finset Tx) : Prop :=
  ∀ tx, tx ∈ txs ∧ tx.sigs ≠ [] →
    (∃ n, n ∈ snaps ∧ tx.sigs = [voteRaw codec n (hash (snaps.get! n))]) ∨
    (cast.isSome = true ∧
      tx.sigs = [voteRaw codec cast.get!.1 (hash cast.get!.2)])

def stepCast {Nonce : Type} (node : LogManagerImplementation.Node)
    (tr : LogManagerNetwork.Transition Nonce) :
    Option (SeqNum × Runtime.Message) :=
  match tr with
  | .local_ _ ctx l =>
    match l with
    | .timeout _ => none
    | _ => castOf node ctx
  | .global _ => none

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
    (tr : LogManagerNetwork.Transition Nonce) :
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

theorem mc_ck_auth_mono {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LogManagerImplementation.Message) (priv : Private)
    (priv' : Private)
    (node : LogManagerImplementation.Node) (h1 : PrivLe priv priv')
    (h2 : CkAuthAt crypto codec priv node) :
    CkAuthAt crypto codec priv' node := by
  obtain ⟨a1, a2, a3⟩ := h2
  refine ⟨fun n i hi => ?_, ?_, a3⟩
  · obtain ⟨r1, r2, r3⟩ := a1 n i hi
    exact ⟨r1, r2, verifier_mono crypto priv priv' _ _ _ h1 r3⟩
  · rw [checkStable_mono crypto codec priv priv' _ _ h1 (by rw [a2]; rfl), a2]

theorem encodeState_ne_empty (x : CheckpointCodec.State) :
    CheckpointCodec.encodeState x ≠ ByteArray.empty := by
  intro h
  have hs := congrArg ByteArray.size h
  have hp := StreamCodec.size_encodeNat_pos x.cnts.length
  simp only [CheckpointCodec.encodeState, ByteArray.size_append] at hs
  rw [ByteArray.size_empty] at hs
  omega

theorem stepCast_ne_empty {Nonce : Type} (node : LogManagerImplementation.Node)
    (tr : LogManagerNetwork.Transition Nonce)
    (h : (stepCast node tr).isSome = true) :
    (stepCast node tr).get!.2 ≠ ByteArray.empty := by
  unfold stepCast at h ⊢
  rcases tr with g | ⟨dest, ctx, l⟩
  · simp at h
  cases l with
  | timeout _ => simp at h
  | _ =>
    simp only at h ⊢
    unfold castOf at h ⊢
    dsimp only at h ⊢
    split_ifs at h ⊢
    · exact encodeState_ne_empty _
    · simp at h

theorem mc_txsSigned_union
    (codec : Codec.Bytes LogManagerImplementation.Message) (hash : Runtime.Hasher)
    (snaps : Dafny.Map SeqNum Runtime.Message)
    (cast : Option (SeqNum × Runtime.Message))
    (a b : Finset Tx)
    (ha : TxsSigned codec hash snaps cast a)
    (hb : TxsSigned codec hash snaps cast b) :
    TxsSigned codec hash snaps cast (a ∪ b) := by
  rintro tx ⟨htx, hs⟩
  rcases Finset.mem_union.1 htx with h | h
  · exact ha tx ⟨h, hs⟩
  · exact hb tx ⟨h, hs⟩

theorem mc_txsSigned_unsigned
    (codec : Codec.Bytes LogManagerImplementation.Message) (hash : Runtime.Hasher)
    (snaps : Dafny.Map SeqNum Runtime.Message)
    (cast : Option (SeqNum × Runtime.Message))
    (a : Finset Tx) (ha : ∀ tx, tx ∈ a → tx.sigs = []) :
    TxsSigned codec hash snaps cast a := by
  rintro tx ⟨htx, hs⟩
  exact absurd (ha tx htx) hs

theorem mc_txsSigned_empty
    (codec : Codec.Bytes LogManagerImplementation.Message) (hash : Runtime.Hasher)
    (snaps : Dafny.Map SeqNum Runtime.Message)
    (cast : Option (SeqNum × Runtime.Message)) :
    TxsSigned codec hash snaps cast ∅ :=
  mc_txsSigned_unsigned codec hash snaps cast ∅ (fun tx h => by simp at h)

theorem mc_txsSigned_retx
    (codec : Codec.Bytes LogManagerImplementation.Message) (hash : Runtime.Hasher)
    (node : LogManagerImplementation.Node) (num : SeqNum)
    (cast : Option (SeqNum × Runtime.Message)) :
    TxsSigned codec hash node.snaps cast (retxTxs codec hash node num) := by
  rintro tx ⟨htx, -⟩
  obtain ⟨n, hn, -, -, hs⟩ := (retxTxs_ok codec hash node num).2 tx htx
  exact Or.inl ⟨n, hn, hs⟩

theorem mc_allTxs_unsigned (size : Nat) (m : Runtime.Message) :
    ∀ tx, tx ∈ allTxs size m → tx.sigs = [] := by
  intro tx htx
  simp only [allTxs, Dafny.Set.mem_ofFn] at htx
  obtain ⟨d, _, rfl⟩ := htx
  rfl

theorem mc_txsOk_union (codec : Codec.Bytes LogManagerImplementation.Message)
    (a b : Finset Tx) (ha : TxsOk codec a)
    (hb : TxsOk codec b) : TxsOk codec (a ∪ b) := by
  intro tx htx
  rcases Finset.mem_union.1 htx with h | h
  · exact ha tx h
  · exact hb tx h

theorem mc_timeoutTxs_signed
    (codec : Codec.Bytes LogManagerImplementation.Message) (hash : Runtime.Hasher)
    (verify : NodeRuntime.Verifier)
    (node : LogManagerImplementation.Node) (ctx : LogManagerAPI.Context)
    (t : Time) :
    TxsSigned codec hash node.snaps none
      (timeoutTxs codec hash verify node ctx t) := by
  unfold timeoutTxs fetchTxs
  have hE := mc_txsSigned_empty codec hash node.snaps none
  refine mc_txsSigned_union codec hash _ _ _ _
    (mc_txsSigned_union codec hash _ _ _ _ ?_ ?_) ?_
  · split
    · exact mc_txsSigned_unsigned codec hash _ _ _ (mc_allTxs_unsigned _ _)
    · exact hE
  · split
    · exact mc_txsSigned_unsigned codec hash _ _ _
        (fun tx h => (nudgeTxs_shape codec verify node _ _ tx h).1)
    · exact hE
  · split
    · exact mc_txsSigned_retx codec hash node _ _
    · exact hE

def StepOut {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (st : LogManagerNetwork.State) (tr : LogManagerNetwork.Transition Nonce) :
    Prop :=
    match tr with
    | .local_ dest _ l =>
      let node := st.nodes[dest]!.get!
      let node' := (stepHandle crypto codec st tr).1
      let txs := (stepHandle crypto codec st tr).2
      let cast := stepCast node tr
      node'.params = node.params ∧
      TxsOk codec txs ∧
      CkNodeOk node' ∧
      (∀ priv', PrivLe (Private.mk st.nodes st.sched.signed) priv' →
        CkAuthAt crypto codec priv' node') ∧
      node'.ledger.exec ≥ node.ledger.exec ∧
      node'.ledger.low ≥ node.ledger.low ∧
      TxsSigned codec crypto.hash node.snaps cast txs ∧
      (∀ n, n ∈ node'.snaps →
        (n ∈ node.snaps ∧ node'.snaps.get! n = node.snaps.get! n) ∨
          cast = some (n, node'.snaps.get! n)) ∧
      (cast.isSome = true →
        node.ledger.exec < cast.get!.1 ∧ cast.get!.1 ≤ node'.ledger.exec ∧
        (cast.get!.1 ∈ node'.snaps →
            node'.snaps.get! cast.get!.1 = cast.get!.2) ∧
        ({ dest := 0,
           msg := voteMsg codec dest cast.get!.1 (crypto.hash cast.get!.2),
           sigs := [voteRaw codec cast.get!.1 (crypto.hash cast.get!.2)] } :
             Tx) ∈ txs) ∧
      (∀ n, n ∈ node.snaps ∨ (cast.isSome = true ∧ n = cast.get!.1) →
        n ∈ node'.snaps ∨ n ≤ node'.ledger.low) ∧
      node'.time ≤ (match l with
        | .timeout t => if t > node.time then t else node.time
        | _ => node.time)
    | .global _ => True

theorem mc_stepNode_timeout {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (st : LogManagerNetwork.State) (tr : LogManagerNetwork.Transition Nonce)
    (h1 : (match tr with | .local_ _ _ _ => True | .global _ => False) ∧
      EnumeratedNetwork.TransitionOk st tr)
    (h2 : match tr with
      | .local_ dest _ _ => NodeInvar st st.nodes[dest]!.get! dest
      | .global _ => True)
    (h4 : match tr with
      | .local_ dest _ _ =>
        CkAuthAt crypto codec (Private.mk st.nodes st.sched.signed)
            st.nodes[dest]!.get!
      | .global _ => True)
    (h5 : match tr with | .local_ _ _ (.timeout _) => True | _ => False) :
    StepOut crypto codec st tr := by
  unfold StepOut
  rcases tr with g | ⟨dest, ctx, l⟩
  · trivial
  cases l with
  | interrupt => exact h5.elim
  | message _ _ _ _ => exact h5.elim
  | timeout ltime =>
  dsimp only at h2 h4 ⊢
  obtain ⟨-, hd, hs, hle⟩ := h1
  have hnet := stepInput_netSys crypto st (.local_ dest ctx (.timeout ltime))
  have hT := handle_timeout_below codec st.nodes[dest]!.get!
    (stepInput crypto st (.local_ dest ctx (.timeout ltime))) rfl hnet
    h2.size
  simp only [stepInput, EnumeratedNetwork.transitionEvent] at hT
  simp only [stepHandle, stepInput, EnumeratedNetwork.transitionEvent, stepCast]
  have hck := h2.ck
  generalize st.nodes[dest]!.get! = node at *
  have hCkM : ∀ n' : LogManagerImplementation.Node, CkAuthAt crypto codec
      (Private.mk st.nodes st.sched.signed) n' →
      ∀ priv', PrivLe (Private.mk st.nodes st.sched.signed) priv' →
        CkAuthAt crypto codec priv' n' :=
    fun n' h priv' hp => mc_ck_auth_mono crypto codec _ priv' n' hp h
  have hnone : ¬ ((none : Option (SeqNum × Runtime.Message)).isSome =
      true) := by simp
  have hckT : CkNodeOk (tickNode node ltime) :=
    ⟨hck.low_le, hck.snaps, hck.answered⟩
  by_cases hi : Idle node ctx
  · simp only [hi, ↓reduceIte] at hT
    rw [hT]
    refine ⟨rfl, ?_, hck, hCkM node h4, Nat.le_refl _, Nat.le_refl _,
      mc_txsSigned_empty codec _ _ _, fun n hn => Or.inl ⟨hn, rfl⟩, fun h =>
        absurd h hnone,
      fun n hn => Or.inl (hn.resolve_right (fun h => hnone h.1)), ?_⟩
    · intro tx htx; simp at htx
    · show node.time ≤ (if ltime > node.time then ltime else node.time)
      split
      · exact Nat.le_of_lt ‹_›
      · exact Nat.le_refl _
  · simp only [hi, ↓reduceIte] at hT
    rw [hT]
    refine ⟨rfl, ?_, hckT, hCkM (tickNode node ltime) h4, Nat.le_refl _,
      Nat.le_refl _, ?_, fun n hn => Or.inl ⟨hn, rfl⟩, fun h => absurd h hnone,
      fun n hn => Or.inl (hn.resolve_right (fun h => hnone h.1)), Nat.le_refl _⟩
    · simp only [Finset.empty_union]; exact timeoutTxs_ok codec _ _ node ctx ltime
    · simp only [Finset.empty_union]
      exact mc_timeoutTxs_signed codec _ _ node ctx ltime

theorem mc_step_other {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LogManagerImplementation.Message) (priv : Private)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context
        LazySignature) (id : NodeID)
    (hev : match rt.evt with | .timeout _ => False | _ => True)
    (hnet : NetSys (below priv.nodes.length) rt.sys) (henv : rt.env = ∅)
    (hv : ∀ a b c, rt.sys.verify a b c () = verifier crypto priv a b c ())
    (hsz : node.params.size = priv.nodes.length) (hid : node.params.id = id)
    (hpos : 0 < node.params.size)
    (hck : CkNodeOk node) (hcka : CkAuthAt crypto codec priv node)
    (hhash : rt.sys.hash = crypto.hash) :
    let node' := (hh codec node rt).1
    let out := (hh codec node rt).2
    let c := castOf node rt.ctx
    node'.params = node.params ∧
    TxsOk codec out ∧
    CkNodeOk node' ∧
    (∀ priv', PrivLe priv priv' → CkAuthAt crypto codec priv' node') ∧
    node'.ledger.exec ≥ node.ledger.exec ∧
    node'.ledger.low ≥ node.ledger.low ∧
    TxsSigned codec crypto.hash node.snaps c out ∧
    (∀ n, n ∈ node'.snaps →
      (n ∈ node.snaps ∧ node'.snaps.get! n = node.snaps.get! n) ∨
        c = some (n, node'.snaps.get! n)) ∧
    (c.isSome = true →
      node.ledger.exec < c.get!.1 ∧ c.get!.1 ≤ node'.ledger.exec ∧
      (c.get!.1 ∈ node'.snaps → node'.snaps.get! c.get!.1 = c.get!.2) ∧
      ({ dest := 0, msg := voteMsg codec id c.get!.1 (crypto.hash c.get!.2),
         sigs := [voteRaw codec c.get!.1 (crypto.hash c.get!.2)] } :
           Tx) ∈ out) ∧
    (∀ n, n ∈ node.snaps ∨ (c.isSome = true ∧ n = c.get!.1) →
      n ∈ node'.snaps ∨ n ≤ node'.ledger.low) ∧
    node'.time ≤ node.time := by
  intro node' out c
  have hO := handle_other_below codec node rt hev hnet hsz
  dsimp only at hO
  obtain ⟨o1, o2⟩ := hO
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ :=
      msg_ck crypto codec priv node rt hev hsz hv ⟨hck, hcka⟩ hhash
  have hout : out = otherTxs codec node rt ∪
      castTxs codec crypto.hash node rt.ctx := by
    simp only [out, hh] at o2 ⊢
    rw [o2, henv, Finset.empty_union, hhash]
  have hCast : ∀ tx, tx ∈ castTxs codec crypto.hash node rt.ctx →
      c.isSome = true ∧
        tx.sigs = [voteRaw codec c.get!.1 (crypto.hash c.get!.2)] ∧
        ∃ m, tx.msg = codec.enc m := by
    intro tx htx
    unfold castTxs at htx
    dsimp only at htx
    split at htx
    next hc =>
      simp only [voteTxs, Dafny.Set.mem_ofFn] at htx
      obtain ⟨d, -, rfl⟩ := htx
      exact ⟨hc, rfl, _, rfl⟩
    · simp at htx
  have hOther := otherTxs_shape codec node rt
  have hnode : node' = postOf codec node rt := by
    simp only [node', hh] at o1 ⊢
    exact o1
  rw [hnode, hout]
  refine
    ⟨m3, ?_, m1,
    fun priv' hp => mc_ck_auth_mono crypto codec priv priv' _ hp m2, m4,
      m5, ?_, m6, ?_, m8, Nat.le_of_eq (postOf_time codec node rt).1⟩
  · refine mc_txsOk_union codec _ _ (unsigned_txsOk codec _ hOther) ?_
    intro tx htx
    obtain ⟨-, hs, hm⟩ := hCast tx htx
    exact ⟨hm, Or.inr ⟨_, _, hs⟩⟩
  · refine mc_txsSigned_union codec _ _ _ _ _
        (mc_txsSigned_unsigned codec _ _ _ _ (fun tx h => (hOther tx h).1)) ?_
    rintro tx ⟨htx, -⟩
    obtain ⟨hc, hs, -⟩ := hCast tx htx
    exact Or.inr ⟨hc, hs⟩
  · intro hc
    obtain ⟨g1, g2, g3⟩ := m7 hc
    refine ⟨g1, g2, g3, ?_⟩
    simp only [Finset.mem_union]
    right
    unfold castTxs
    dsimp only
    simp only [c] at hc
    simp only [hc, ↓reduceIte, voteTxs, Dafny.Set.mem_ofFn]
    exact ⟨0, hpos, by rw [hid]⟩

theorem mc_stepNode_other {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (st : LogManagerNetwork.State) (tr : LogManagerNetwork.Transition Nonce)
    (h1 : (match tr with | .local_ _ _ _ => True | .global _ => False) ∧
      EnumeratedNetwork.TransitionOk st tr)
    (h2 : match tr with
      | .local_ dest _ _ => NodeInvar st st.nodes[dest]!.get! dest
      | .global _ => True)
    (h4 : match tr with
      | .local_ dest _ _ =>
        CkAuthAt crypto codec (Private.mk st.nodes st.sched.signed)
            st.nodes[dest]!.get!
      | .global _ => True)
    (h5 : match tr with | .local_ _ _ (.timeout _) => False | _ => True) :
    StepOut crypto codec st tr := by
  unfold StepOut
  rcases tr with g | ⟨dest, ctx, l⟩
  · trivial
  have hnt : ∀ t, l ≠ .timeout t := by rintro t rfl; exact h5
  dsimp only at h2 h4 ⊢
  obtain ⟨-, hd, hs, hle⟩ := h1
  have hnet := stepInput_netSys crypto st (.local_ dest ctx l)
  have hrv :
      ∀ a b c, (stepInput crypto st (.local_ dest ctx l)).sys.verify a b c () =
      verifier crypto (Private.mk st.nodes st.sched.signed) a b c () :=
        fun _ _ _ => rfl
  have hsz := h2.size
  have hpos : 0 < st.nodes[dest]!.get!.params.size := by
    rw [hsz]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) hd
  simp only [stepHandle, stepCast]
  cases l with
  | timeout ltime => exact absurd rfl (hnt ltime)
  | interrupt =>
    exact mc_step_other crypto codec _ st.nodes[dest]!.get! _ dest
      trivial hnet rfl hrv (by rw [hsz]) h2.id hpos h2.ck h4 rfl
  | message created src msg presigs =>
    exact mc_step_other crypto codec _ st.nodes[dest]!.get! _ dest
      trivial hnet rfl hrv (by rw [hsz]) h2.id hpos h2.ck h4 rfl

theorem stepNode {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (st : LogManagerNetwork.State) (tr : LogManagerNetwork.Transition Nonce)
    (h1 : (match tr with | .local_ _ _ _ => True | .global _ => False) ∧
      EnumeratedNetwork.TransitionOk st tr)
    (h2 : match tr with
      | .local_ dest _ _ => NodeInvar st st.nodes[dest]!.get! dest
      | .global _ => True)
    (h4 : match tr with
      | .local_ dest _ _ =>
        CkAuthAt crypto codec (Private.mk st.nodes st.sched.signed)
            st.nodes[dest]!.get!
      | .global _ => True) :
    StepOut crypto codec st tr := by
  rcases tr with g | ⟨dest, ctx, l⟩
  · trivial
  cases l with
  | timeout ltime =>
    exact mc_stepNode_timeout crypto codec st
        (.local_ dest ctx (.timeout ltime)) h1 h2 h4 trivial
  | interrupt => exact mc_stepNode_other crypto codec st
                  (.local_ dest ctx .interrupt) h1 h2 h4 trivial
  | message created src msg presigs =>
    exact mc_stepNode_other crypto codec st
      (.local_ dest ctx (.message created src msg presigs)) h1 h2 h4 trivial

theorem ck_auth_mono {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LogManagerImplementation.Message) (priv : Private)
    (priv' : Private)
    (node : LogManagerImplementation.Node) (h1 : PrivLe priv priv')
    (h2 : CkAuthAt crypto codec priv node) : CkAuthAt crypto codec priv' node :=
  mc_ck_auth_mono crypto codec priv priv' node h1 h2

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
    (tr : LogManagerNetwork.Transition Nonce) :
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
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (st : LogManagerNetwork.State) (tr : LogManagerNetwork.Transition Nonce)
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
        (.global g : LogManagerNetwork.Transition Nonce)
    · simp only [hok, ↓reduceIte] at hN
      obtain ⟨a, b⟩ := hN
      refine ⟨a, ?_⟩
      simp only [st', b]
      cases g <;> rfl
    · simp only [hok, ↓reduceIte] at hN
      exact ⟨hN.1, by simp only [st', hN.2]⟩
  · dsimp only at hN
    by_cases hok : EnumeratedNetwork.TransitionOk st
        (.local_ dest ctx l : LogManagerNetwork.Transition Nonce)
    · right
      simp only [hok, ↓reduceIte] at hN
      exact ⟨hok, hN⟩
    · left
      simp only [hok, ↓reduceIte] at hN
      refine ⟨hN.1, ?_⟩
      simp only [st', hN.2]
      cases l <;> first
          | rfl | exact (mc_schedHandle_facts (Nonce := Nonce) st.sched _).2.2.2.1

theorem mc_set_get (nodes : List (Option LogManagerImplementation.Node))
    (d i : Nat) (x : LogManagerImplementation.Node) :
    (nodes.set d (some x))[i]! = if d = i ∧
      i < nodes.length then some x else nodes[i]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set]
  by_cases h : d = i
  · subst h
    by_cases hl : d < nodes.length
    · simp [hl]
    · simp [hl]
  · simp [h]

theorem mc_ck_view {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (st : LogManagerNetwork.State) (tr : LogManagerNetwork.Transition Nonce)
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
      (.local_ dest ctx l : LogManagerNetwork.Transition Nonce)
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
    have hST := mc_schedTransmit_facts (addr := addr) crypto (EnumeratedNetwork.schedHandle st.sched
      (.local_ dest ctx l : LogManagerNetwork.Transition Nonce)) _
      (stepHandle crypto codec st (.local_ dest ctx l)).2 dest
      (nodesAtDir_dir hD hok.1 hok.2.1)
      (stepHandle_below_dir codec hD hok.1 hok.2.1 ctx l)
    have hSHs := (mc_schedHandle_facts st.sched
      (.local_ dest ctx l : LogManagerNetwork.Transition Nonce)).2.2.2.1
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

theorem voteRaw_inj (codec : Codec.Bytes LogManagerImplementation.Message)
    (n : SeqNum) (s : Runtime.Message) (n' : SeqNum)
    (s' : Runtime.Message) (h1 : Codec.Invertible codec)
    (h2 : voteRaw codec n s = voteRaw codec n' s') : n = n' ∧ s = s' := by
  have e := congrArg codec.dec h2
  simp only [voteRaw, decodes codec _ h1, Option.some.injEq,
    LogManagerAPI.Message.rawCheckpoint.injEq] at e
  exact e

theorem signedCheckpoint_step {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State)
    (tr : LogManagerNetwork.Transition Nonce) (hinv : Codec.Invertible codec)
    (hI : InvarHelper crypto addr codec cparams st)
    (h : NodeID) (n : SeqNum) (s : Runtime.Message) (hh : HonestAt st.nodes h)
    (hs : SignedCheckpoint crypto codec (nextSt crypto addr codec st tr) h n s) :
    SignedCheckpoint crypto codec st h n s ∨
      (match tr with
       | .local_ dest _ _ =>
         EnumeratedNetwork.TransitionOk st tr ∧ h = dest ∧
             stepCast st.nodes[h]!.get! tr = some (n, s)
       | .global _ => False) := by
  by_cases hs0 : SignedCheckpoint crypto codec st h n s
  · exact Or.inl hs0
  right
  rcases mc_step_cases crypto (addr := addr) codec st tr hI.dir with ⟨-, hsg⟩ | hloc
  · exact absurd
        (by unfold SignedCheckpoint SignedCk at hs ⊢; rw [hsg] at hs; exact hs)
        hs0
  rcases tr with g | ⟨dest, ctx, l⟩
  · exact hloc.elim
  obtain ⟨hok, -, hsch⟩ := hloc
  have hSN := stepNode crypto codec st (.local_ dest ctx l) ⟨trivial, hok⟩
    (hI.nodes dest ⟨hok.1, hok.2.1⟩)
    (hI.ck dest ⟨hok.1, hok.2.1⟩)
  unfold StepOut at hSN
  dsimp only at hSN
  obtain ⟨-, -, -, -, -, -, hsig, -, -, -⟩ := hSN
  have hST := (mc_schedTransmit_facts (addr := addr) crypto (EnumeratedNetwork.schedHandle st.sched
    (.local_ dest ctx l : LogManagerNetwork.Transition Nonce)) _
    (stepHandle crypto codec st (.local_ dest ctx l)).2
      dest (nodesAtDir_dir hI.dir hok.1 hok.2.1)
      (stepHandle_below_dir codec hI.dir hok.1 hok.2.1 ctx l)
      ).2.2.2.2.2.2.2.2.2.1
  have hSHs := (mc_schedHandle_facts st.sched
    (.local_ dest ctx l : LogManagerNetwork.Transition Nonce)).2.2.2.1
  have hin : EnumeratedNetwork.Envelope.mk h (voteRaw codec n (crypto.hash s)) ∈
      (nextSt crypto addr codec st (.local_ dest ctx l)).sched.signed := hs
  rw [hsch] at hin
  have hnin : EnumeratedNetwork.Envelope.mk h (voteRaw codec n (crypto.hash s)) ∉
      (EnumeratedNetwork.schedHandle st.sched
          (.local_ dest ctx l : LogManagerNetwork.Transition Nonce)).signed :=
        by
    rw [hSHs]; exact hs0
  obtain ⟨hsrc, tx, i, htx, hi, hmsg⟩ := hST _ ⟨hin, hnin⟩
  simp only at hsrc hmsg
  subst hsrc
  refine ⟨hok, rfl, ?_⟩
  have hne : tx.sigs ≠ [] := by intro he; rw [he] at hi; simp at hi
  rcases hsig tx ⟨htx, hne⟩ with ⟨m, hm, hm2⟩ | ⟨hcs, hc2⟩
  · rw [hm2] at hi hmsg
    have : i = 0 := by simp at hi; omega
    subst this
    simp only [List.getElem!_cons_zero] at hmsg
    obtain ⟨rfl, rfl⟩ := voteRaw_hash_inj crypto codec hinv hmsg
    exact absurd ((hI.pend hinv).2.1.2.2 h _ ⟨⟨hok.1, hok.2.1⟩, hm⟩) hs0
  · rw [hc2] at hi hmsg
    have : i = 0 := by simp at hi; omega
    subst this
    simp only [List.getElem!_cons_zero] at hmsg
    obtain ⟨e1, e2⟩ := voteRaw_hash_inj crypto codec hinv hmsg
    rw [e1, e2]
    exact (Option.some_get! _ hcs).symm ▸ rfl

theorem mc_ckSigned_next1 {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State)
    (tr : LogManagerNetwork.Transition Nonce) (hinv : Codec.Invertible codec)
    (hI : InvarHelper crypto addr codec cparams st) :
    let st' := nextSt crypto addr codec st tr
    ∀ (h : NodeID) (n : SeqNum) (s : Runtime.Message),
      HonestAt st'.nodes h ∧ SignedCheckpoint crypto codec st' h n s →
        0 < n ∧ n ≤ st'.nodes[h]!.get!.ledger.exec ∧
        (n ≤ st'.nodes[h]!.get!.ledger.low ∨ n ∈ st'.nodes[h]!.get!.snaps) ∧
        (n ∈ st'.nodes[h]!.get!.snaps →
            st'.nodes[h]!.get!.snaps.get! n = s) := by
  intro st' h n s ⟨hh', hs⟩
  obtain ⟨vA, -, vC, vD⟩ := mc_ck_view crypto (addr := addr) codec st tr hI.dir
  have hh : HonestAt st.nodes h := (vA h).1 hh'
  have hCk := (hI.pend hinv).2.1
  rcases signedCheckpoint_step crypto (addr := addr) codec cparams st tr hinv hI h n s hh
      hs with hb | hloc
  · obtain ⟨c1, c2, c4, c3⟩ := hCk.1 h n s ⟨hh, hb⟩
    rcases vC h hh with he | hl
    · simp only [st', he]; exact ⟨c1, c2, c4, c3⟩
    · rcases tr with g | ⟨dest, ctx, l⟩
      · exact hl.elim
      obtain ⟨hok, rfl⟩ := hl
      have e1 := (vD hok).1
      have hSN := stepNode crypto codec st (.local_ h ctx l) ⟨trivial, hok⟩
        (hI.nodes h ⟨hok.1, hok.2.1⟩)
        (hI.ck h ⟨hok.1, hok.2.1⟩)
      unfold StepOut at hSN
      dsimp only at hSN
      obtain ⟨-, -, -, -, hex, hlo, -, hsn, hcast, hkeep, -⟩ :=
          hSN
      simp only [st', e1]
      refine ⟨c1, le_trans c2 hex, ?_, fun hm => ?_⟩
      · rcases c4 with hl | hm
        · exact Or.inl (le_trans hl hlo)
        · exact (hkeep n (Or.inl hm)).symm
      rcases hsn n hm with ⟨hm0, he⟩ | hc
      · rw [he]; exact c3 hm0
      · have := (hcast (by rw [hc]; rfl)).1
        rw [hc] at this
        simp only [Option.get!_some] at this
        unfold SeqNum at *
        omega
  · rcases tr with g | ⟨dest, ctx, l⟩
    · exact hloc.elim
    obtain ⟨hok, rfl, hc⟩ := hloc
    have e1 := (vD hok).1
    have hSN := stepNode crypto codec st (.local_ h ctx l) ⟨trivial, hok⟩
      (hI.nodes h ⟨hok.1, hok.2.1⟩)
      (hI.ck h ⟨hok.1, hok.2.1⟩)
    unfold StepOut at hSN
    dsimp only at hSN
    obtain ⟨-, -, -, -, -, -, -, -, hcast, hkeep, -⟩ := hSN
    have hk := hkeep n (Or.inr ⟨by rw [hc]; rfl, by rw [hc]; rfl⟩)
    have := hcast (by rw [hc]; rfl)
    rw [hc] at this
    simp only [Option.get!_some] at this
    obtain ⟨g1, g2, g3, -⟩ := this
    simp only [st', e1]
    exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) g1, g2, hk.symm, g3⟩

theorem mc_ckSigned_next2 {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State)
    (tr : LogManagerNetwork.Transition Nonce) (hinv : Codec.Invertible codec)
    (hI : InvarHelper crypto addr codec cparams st) :
    let st' := nextSt crypto addr codec st tr
    ∀ (h : NodeID) (n : SeqNum) (s s' : Runtime.Message),
      HonestAt st'.nodes h ∧ SignedCheckpoint crypto codec st' h n s ∧
        SignedCheckpoint crypto codec st' h n s' → s = s' := by
  intro st' h n s s' ⟨hh', hs, hs'⟩
  obtain ⟨vA, -, -, -⟩ := mc_ck_view crypto (addr := addr) codec st tr hI.dir
  have hh : HonestAt st.nodes h := (vA h).1 hh'
  have hCk := (hI.pend hinv).2.1
  have h1 :=
      signedCheckpoint_step crypto (addr := addr) codec cparams st tr hinv hI h n s hh hs
  have h2 :=
      signedCheckpoint_step crypto (addr := addr) codec cparams st tr hinv hI h n s' hh hs'
  rcases tr with g | ⟨dest, ctx, l⟩
  · simp only [or_false] at h1 h2
    exact hCk.2.1 h n s s' ⟨hh, h1, h2⟩
  have hhi : ∀ x, EnumeratedNetwork.TransitionOk st
      (.local_ dest ctx l : LogManagerNetwork.Transition Nonce) ∧
      h = dest ∧ stepCast st.nodes[h]!.get!
        (.local_ dest ctx l : LogManagerNetwork.Transition Nonce)
        = some (n, x) → st.nodes[h]!.get!.ledger.exec < n := by
    rintro x ⟨hok, rfl, hc⟩
    have hSN := stepNode crypto codec st (.local_ h ctx l) ⟨trivial, hok⟩
      (hI.nodes h ⟨hok.1, hok.2.1⟩)
      (hI.ck h ⟨hok.1, hok.2.1⟩)
    unfold StepOut at hSN
    dsimp only at hSN
    obtain ⟨-, -, -, -, -, -, -, -, hcast, -⟩ := hSN
    have := (hcast (by rw [hc]; rfl)).1
    rw [hc] at this
    exact this
  rcases h1 with hb | hl <;> rcases h2 with hb' | hl'
  · exact hCk.2.1 h n s s' ⟨hh, hb, hb'⟩
  · have := (hCk.1 h n s ⟨hh, hb⟩).2.1
    have := hhi s' hl'
    unfold SeqNum at *; omega
  · have := (hCk.1 h n s' ⟨hh, hb'⟩).2.1
    have := hhi s hl
    unfold SeqNum at *; omega
  · obtain ⟨-, -, hc⟩ := hl
    obtain ⟨-, -, hc'⟩ := hl'
    rw [hc] at hc'
    simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hc'
    exact hc'

theorem mc_ckSigned_next3 {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State)
    (tr : LogManagerNetwork.Transition Nonce) (hinv : Codec.Invertible codec)
    (hI : InvarHelper crypto addr codec cparams st) :
    let st' := nextSt crypto addr codec st tr
    ∀ (h : NodeID) (n : SeqNum),
      HonestAt st'.nodes h ∧ n ∈ st'.nodes[h]!.get!.snaps →
        SignedCheckpoint crypto codec st' h n (st'.nodes[h]!.get!.snaps.get! n) := by
  intro st' h n ⟨hh', hm⟩
  obtain ⟨vA, vB, vC, vD⟩ := mc_ck_view crypto (addr := addr) codec st tr hI.dir
  have hh : HonestAt st.nodes h := (vA h).1 hh'
  have hCk := (hI.pend hinv).2.1
  have hup : ∀ x, SignedCheckpoint crypto codec st h n x →
      SignedCheckpoint crypto codec st' h n x := fun x hx => vB hx
  rcases vC h hh with he | hl
  · simp only [st', he] at hm ⊢
    exact hup _ (hCk.2.2 h n ⟨hh, hm⟩)
  · rcases tr with g | ⟨dest, ctx, l⟩
    · exact hl.elim
    obtain ⟨hok, rfl⟩ := hl
    obtain ⟨e1, esig⟩ := vD hok
    have hSN := stepNode crypto codec st (.local_ h ctx l) ⟨trivial, hok⟩
      (hI.nodes h ⟨hok.1, hok.2.1⟩)
      (hI.ck h ⟨hok.1, hok.2.1⟩)
    unfold StepOut at hSN
    dsimp only at hSN
    obtain ⟨-, -, -, -, -, -, -, hsn, hcast, -⟩ := hSN
    simp only [st', e1] at hm ⊢
    rcases hsn n hm with ⟨hm0, he⟩ | hc
    · rw [he]
      exact hup _ (hCk.2.2 h n ⟨hh, hm0⟩)
    · obtain ⟨-, -, -, htx⟩ := hcast (by rw [hc]; rfl)
      rw [hc] at htx
      simp only [Option.get!_some] at htx
      have := esig _ 0 ⟨htx, by simp⟩
      exact this

theorem ckSigned_next {Nonce : Type} (crypto : Cryptosystem Nonce) {addr : EnumeratedNetwork.Addresses crypto.members}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (cparams : List (Option CoreAPI.Parameters))
    (st : LogManagerNetwork.State)
    (tr : LogManagerNetwork.Transition Nonce) (hinv : Codec.Invertible codec)
    (hI : InvarHelper crypto addr codec cparams st) :
    CkSigned crypto codec (nextSt crypto addr codec st tr) :=
  ⟨mc_ckSigned_next1 crypto (addr := addr) codec cparams st tr hinv hI,
    mc_ckSigned_next2 crypto (addr := addr) codec cparams st tr hinv hI,
    mc_ckSigned_next3 crypto (addr := addr) codec cparams st tr hinv hI⟩

end LogManagerRemoveNetwork
