import Framework.Pbftaux.Spec.SpecLibrary
import Lib4.LogManager.Transmissions

open Runtime (NodeID Time Event Signature Future)
open NodeRuntime (Verifier)
open ProtocolDefinitions (SeqNum ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace LogManagerRemoveNetwork

variable {NonceC : Type} {crypto : EnumeratedNetwork.Cryptosystem NonceC}

theorem interp_store (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node) (fetched : Option (SeqNum × Nat ×
          ValueCertificate)) :
    interpretNodeHelper crypto codec (LogManagerImplementation.store node fetched) =
      AbstractLogManager.store (interpretNodeHelper crypto codec node) fetched ∧
    LogManagerImplementation.store node fetched =
      { node with fetched := (LogManagerImplementation.store node fetched).fetched } := by
  refine ⟨?_, ?_⟩
  · unfold LogManagerImplementation.store AbstractLogManager.store
    rcases fetched with _ | ⟨n, e, c⟩
    · simp
    · by_cases hn : n ∈ node.fetched
      · have : node.fetched.contains n = true :=
            (Dafny.Map.mem_iff_contains _ _).1 hn
        simp [interpretNodeHelper, hn, this]
      · have : node.fetched.contains n = false := by
          rw [Dafny.Map.mem_iff_contains] at hn; simpa using hn
        by_cases hl : node.ledger.low ≤ n <;>
          simp [interpretNodeHelper, hn, this, hl]
  · unfold LogManagerImplementation.store
    split <;> rfl

theorem mc_keep_shape (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node) (ctx : LogManagerAPI.Context)
    (evt : Event) : keepOf codec node ctx evt =
      { node with fetched := (keepOf codec node ctx evt).fetched } := by
  unfold keepOf
  rcases evt with _ | _ | ⟨m, s⟩
  · rfl
  · rfl
  · dsimp only
    rcases codec.dec m with _ | ⟨⟨asker, num⟩ | _ | _ | _ | _⟩ <;> try rfl
    dsimp only
    split_ifs <;> rfl

theorem interp_keep {Nonce : Type}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (pcall : AbstractLogManager.PrivateCall Private)
    (node : LogManagerImplementation.Node) (size : NodeID)
    (atr : AbstractLogManager.Transition Private Nonce) (evt : Event)
    (h1 : ∀ msg, pcall.fetch msg = AbstractLogManager.fetchOf codec msg)
    (h2 : (match atr.base with | .local_ _ _ _ => True | .global _ => False) ∧
      node.params.size = size) :
    match atr.base with
    | .local_ _ ctx _ =>
      interpretNodeHelper crypto codec (keepOf codec node ctx evt) =
        AbstractLogManager.keepAnswer pcall
          (interpretNodeHelper crypto codec node) size atr evt
    | .global _ => True := by
  obtain ⟨hl, hs⟩ := h2
  rcases atr with ⟨⟨g⟩ | ⟨d, ctx, l⟩, ab⟩
  · simp at hl
  · simp only
    · unfold keepOf AbstractLogManager.keepAnswer
      rcases evt with _ | _ | ⟨m, s⟩
      · rfl
      · rfl
      · simp only [h1, AbstractLogManager.fetchOf]
        rcases codec.dec
            m with _ | ⟨⟨asker, num⟩ | _ | _ | _ | _⟩ <;> try rfl
        simp only [hs]
        by_cases ha : asker < size
        · by_cases hl : node.ledger.low ≤ num
          swap
          · simp [ha, hl, interpretNodeHelper]
          by_cases hf : num ∈ node.fetched
          · simp [ha, hf, hl, interpretNodeHelper]
          · cases hdec : ctx.decisionOf num with
            | none => simp [ha, hf, hl, answerOf, hdec]
            | some v =>
               simp [ha, hf, hl, answerOf, hdec, interpretNodeHelper]
        · simp [ha]

theorem keep_fields (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node) (ctx : LogManagerAPI.Context)
    (evt : Event) :
    let n := keepOf codec node ctx evt
    n = { node with fetched := n.fetched } ∧
    (∀ m, m ∈ node.fetched → m ∈ n.fetched ∧ n.fetched.get! m =
        node.fetched.get! m) := by
  intro n
  refine ⟨mc_keep_shape codec node ctx evt, ?_⟩
  intro m hm
  simp only [n]
  unfold keepOf
  rcases evt with _ | _ | ⟨msg, s⟩
  · exact ⟨hm, rfl⟩
  · exact ⟨hm, rfl⟩
  · dsimp only
    rcases codec.dec
        msg with _ | ⟨⟨asker, num⟩ | _ | _ | _ | _⟩ <;> try exact ⟨hm, rfl⟩
    dsimp only
    split_ifs with h1 h2
    · have hne : m ≠ num := fun he => h2.2 (he ▸ hm)
      refine ⟨by simp [hm], ?_⟩
      simp only [Dafny.Map.get!, Dafny.Map.get?_insert_of_ne _ _ _ _ hne]
    · exact ⟨hm, rfl⟩
    · exact ⟨hm, rfl⟩

def PrivLe (priv : Private) (priv' : Private) : Prop :=
  priv'.nodes.length = priv.nodes.length ∧
  EnumeratedNetwork.honestNodes priv'.nodes = EnumeratedNetwork.honestNodes priv.nodes ∧
  priv.signed ⊆ priv'.signed

theorem verifier_mono {Nonce : Type} (crypto : Cryptosystem Nonce)
    (priv : Private) (priv' : Private) (src : NodeID) (raw : Runtime.Message)
    (sig : Signature)
    (h1 : PrivLe priv priv') (h2 : verifier crypto priv src raw sig () = true) :
    verifier crypto priv' src raw sig () = true := by
  obtain ⟨_, hh, hs⟩ := h1
  simp only [verifier, EnumeratedNetwork.nodeVerify_eq_true_iff, EnumeratedNetwork.verify,
    decide_eq_true_eq, hh] at h2 ⊢
  exact ⟨h2.1, h2.2.1, fun hc => hs (h2.2.2 hc)⟩

def now (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context
        LazySignature) : Time :=
  if rt.sys.clock () > node.time then rt.sys.clock ()
  else node.time

theorem mc_get_bang_append_left {α : Type} [Inhabited α] (l m : List α)
    (i : Nat) (h : i < l.length) : (l ++ m)[i]! = l[i]! := by
  rw [getElem!_pos (l ++ m) i (by simp; omega), getElem!_pos l i h,
      List.getElem_append_left]

theorem mc_get_bang_append_last {α : Type} [Inhabited α] (l : List α) (x : α) :
    (l ++ [x])[l.length]! = x := by
  rw [getElem!_pos (l ++ [x]) l.length (by simp)]
  simp

theorem votesOf_snoc (codec : Codec.Bytes LogManagerImplementation.Message)
    (recs : List CheckpointCodec.Record) (r : CheckpointCodec.Record) :
    votesOf crypto codec (recs ++ [r]) = (votesOf crypto codec recs).insert r.src
        (crypto.unhash (LogManagerImplementation.stateOf codec r.raw)) := by
  rw [votesOf]
  simp only [List.length_append, List.length_singleton,
    Nat.add_eq_zero_iff, one_ne_zero,
    and_false, ↓reduceIte, Nat.add_sub_cancel, List.take_left',
      mc_get_bang_append_last]

theorem votesOf_keys (codec : Codec.Bytes LogManagerImplementation.Message)
    (recs : List CheckpointCodec.Record) :
    (votesOf crypto codec recs).keys = CheckpointCodec.voters recs ∧
    (∀ h, h ∈ votesOf crypto codec recs →
      ∃ i : Nat, i < recs.length ∧ recs[i]!.src = h ∧
        (votesOf crypto codec recs).get! h =
          crypto.unhash (LogManagerImplementation.stateOf codec recs[i]!.raw)) := by
  induction recs using List.reverseRecOn with
  | nil =>
    have he : votesOf crypto codec [] = Dafny.Map.empty := by rw [votesOf]; simp
    rw [he]
    refine ⟨?_, fun h hh => by simp [Dafny.Map.empty] at hh⟩
    ext x
    simp [CheckpointCodec.voters, Dafny.Map.empty]
  | append_singleton init last ih =>
    rw [votesOf_snoc]
    refine ⟨?_, ?_⟩
    · rw [Dafny.Map.keys_insert, ih.1]
      ext h
      simp only [Finset.mem_insert, CheckpointCodec.voters, Dafny.Set.mem_ofFn,
        List.length_append, List.length_singleton]
      constructor
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨init.length, by omega, by rw [mc_get_bang_append_last]⟩
        · exact ⟨i, by omega, by rw [mc_get_bang_append_left init [last] i hi]⟩
      · rintro ⟨i, hi, rfl⟩
        by_cases hil : i < init.length
        · exact Or.inr
              ⟨i, hil, by rw [mc_get_bang_append_left init [last] i hil]⟩
        · have : i = init.length := by omega
          subst this
          exact Or.inl (by rw [mc_get_bang_append_last])
    · intro h hh
      by_cases hl : h = last.src
      · subst hl
        refine ⟨init.length, by simp, by rw [mc_get_bang_append_last], ?_⟩
        simp [Dafny.Map.get!]
      · simp only [Dafny.Map.mem_insert, hl, false_or] at hh
        obtain ⟨i, hi, hs, hv⟩ := ih.2 h hh
        refine
            ⟨i, by simp; omega, by
                    rw [mc_get_bang_append_left init [last] i hi, hs], ?_⟩
        rw [mc_get_bang_append_left init [last] i hi, ← hv]
        simp [Dafny.Map.get!, Dafny.Map.get?_insert_of_ne _ _ _ _ hl]

theorem votesOf_empty (codec : Codec.Bytes LogManagerImplementation.Message) :
    votesOf crypto codec [] = Dafny.Map.empty := by
  rw [votesOf]; simp

theorem votes_at (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node) (num : SeqNum) :
    AbstractLogManager.votes (interpretNodeHelper crypto codec node) num =
      votesOf crypto codec (LogManagerImplementation.records node num) ∧
    (AbstractLogManager.votes (interpretNodeHelper crypto codec node) num).keys =
      CheckpointCodec.voters (LogManagerImplementation.records node num) := by
  have h1 : AbstractLogManager.votes (interpretNodeHelper crypto codec node) num =
      votesOf crypto codec (LogManagerImplementation.records node num) := by
    unfold AbstractLogManager.votes LogManagerImplementation.records
    by_cases hn : num ∈ node.ckvotes
    · have hn' : num ∈ (interpretNodeHelper crypto codec node).ckvotes := by
        simp [interpretNodeHelper, hn]
      rw [dite_eq_left_of_eq_true (eq_true hn'),
          dite_eq_left_of_eq_true (eq_true hn)]
      have e1 := Dafny.Map.get_eq_get? _ _ hn'
      have e2 := Dafny.Map.get_eq_get? _ _ hn
      simp only [interpretNodeHelper, Dafny.Map.get?_mapValues, e2,
          Option.map_some] at e1
      exact (Option.some.inj e1).symm
    · have hn' : num ∉ (interpretNodeHelper crypto codec node).ckvotes := by
        simp [interpretNodeHelper, hn]
      rw [dite_eq_right_of_eq_false (eq_false hn'),
        dite_eq_right_of_eq_false (eq_false hn), votesOf_empty]
  exact ⟨h1, by rw [h1]; exact (votesOf_keys codec _).1⟩

theorem mc_map_values_insert {K V W : Type} [DecidableEq K] (m : Dafny.Map K V)
    (f : K → V → W) (k : K) (v : V) :
    (m.insert k v).mapValues f = (m.mapValues f).insert k (f k v) := by
  ext k'
  by_cases hk : k' = k
  · subst hk
    simp [Dafny.Map.get?_mapValues]
  · simp [Dafny.Map.get?_mapValues, Dafny.Map.get?_insert_of_ne _ _ _ _ hk]

theorem interp_count {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LogManagerImplementation.Message) (priv : Private)
    (params : AbstractLogManager.Parameters)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature)
    (h1 : node.params.size = priv.nodes.length ∧ node.params.window =
      params.window ∧ node.params.period = params.period)
    (h2 : ∀ a b c, rt.sys.verify a b c () = verifier crypto priv a b c ()) :
    interpretNodeHelper crypto codec (LogManagerImplementation.count codec node rt) =
      AbstractLogManager.count (privateCall crypto codec) priv params
        priv.nodes.length (interpretNodeHelper crypto codec node) rt.evt ∧
    LogManagerImplementation.count codec node rt =
      { node with ckvotes :=
                   (LogManagerImplementation.count codec node rt).ckvotes } :=
        by
  obtain ⟨hs, hw, hp⟩ := h1
  have hshape : LogManagerImplementation.count codec node rt =
      { node with ckvotes :=
                   (LogManagerImplementation.count codec node rt).ckvotes } :=
        by
    unfold LogManagerImplementation.count
    dsimp only
    split
    · split <;> rfl
    · rfl
  refine ⟨?_, hshape⟩
  rcases rt with ⟨sys, env, ctx, evt⟩
  simp only at h2 ⊢
  unfold LogManagerImplementation.count AbstractLogManager.count
    AbstractLogManager.countedVote LogManagerImplementation.countedVote
  rcases evt with _ | _ | ⟨m, s⟩
  · rfl
  · rfl
  · dsimp only
    simp only [privateCall, ckVote]
    by_cases hs1 : s.length = 1
    swap
    · cases codec.dec m with
      | none => simp [hs1]
      | some mm => cases mm <;> simp [hs1]
    rcases hdec : codec.dec m with _ | ⟨_ | _ | ⟨voter, craw⟩ | _ | _⟩ <;>
      try simp [hs1]
    have hv0 : (verifier crypto priv) =
        EnumeratedNetwork.nodeVerify crypto (EnumeratedNetwork.honestNodes priv.nodes)
        priv.signed := rfl
    by_cases hv : node.params.size ≤ voter
    · have hv' : ¬ voter < priv.nodes.length :=
          fun h => absurd (hs ▸ h) (Nat.not_lt.2 hv)
      rcases hraw : codec.dec craw with _ | ⟨_ | _ | _ | ⟨cnum, st⟩ | _⟩ <;>
        try simp [hv]
      by_cases hver :
        EnumeratedNetwork.nodeVerify crypto (EnumeratedNetwork.honestNodes priv.nodes) priv.signed
          voter
        craw s[0] () = true <;> simp [hv', hver]
    simp only [hv, ↓reduceIte]
    rcases hraw : codec.dec craw with _ | ⟨_ | _ | _ | ⟨cnum, st⟩ | _⟩ <;>
      try simp
    have hver' : sys.verify voter craw s[0] () =
        EnumeratedNetwork.nodeVerify crypto (EnumeratedNetwork.honestNodes priv.nodes) priv.signed
          voter
          craw s[0] () := by
      rw [h2, hv0]
    have hvl : voter < priv.nodes.length := hs ▸ Nat.lt_of_not_le hv
    have hVA := (votes_at (crypto := crypto) codec node cnum).2
    by_cases hver :
      EnumeratedNetwork.nodeVerify crypto (EnumeratedNetwork.honestNodes priv.nodes) priv.signed
        voter
      craw s[0] () = true
    swap
    · by_cases hc : (((cnum ≤ node.ledger.low ∨ node.ledger.low +
          node.params.window < cnum) ∨
          node.params.period = 0) ∨ ¬cnum % node.params.period = 0) ∨
          voter ∈ CheckpointCodec.voters
            (LogManagerImplementation.records node cnum)
      · simp [hc, hver]
      · simp [hc, hver, hver']
    have hil : (interpretNodeHelper crypto codec node).ledger = node.ledger := rfl
    have hmem : voter ∈ AbstractLogManager.votes
        (interpretNodeHelper crypto codec node) cnum ↔ voter ∈ CheckpointCodec.voters
          (LogManagerImplementation.records node cnum) := by
      rw [← Dafny.Map.mem_keys, hVA]
    simp only [hver, ↓reduceIte, Option.get!_some, true_and, hil,
        hmem, ← hw, ← hp]
    by_cases hc : (((cnum ≤ node.ledger.low ∨ node.ledger.low +
        node.params.window < cnum) ∨
        node.params.period = 0) ∨ ¬cnum % node.params.period = 0) ∨
        voter ∈ CheckpointCodec.voters
          (LogManagerImplementation.records node cnum)
    · have hc' : ¬ (voter < priv.nodes.length ∧ node.ledger.low < cnum ∧
          cnum ≤ node.ledger.low + node.params.window ∧ 0 < node.params.period ∧
          cnum % node.params.period = 0 ∧
          voter ∉ CheckpointCodec.voters
            (LogManagerImplementation.records node cnum)) := by
        rintro ⟨_, a, b, c, d, e⟩
        rcases hc with (((x | x) | x) | x) | x
        · exact absurd a (Nat.not_lt.2 x)
        · exact absurd b (Nat.not_le.2 x)
        · exact absurd c (by simp [x])
        · exact x d
        · exact e x
      rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_right_of_eq_false _ _
          (eq_false hc')]
    · have hc' : voter < priv.nodes.length ∧ node.ledger.low < cnum ∧
          cnum ≤ node.ledger.low + node.params.window ∧ 0 < node.params.period ∧
          cnum % node.params.period = 0 ∧
          voter ∉ CheckpointCodec.voters
            (LogManagerImplementation.records node cnum) := by
        simp only [not_or, Nat.not_le, Decidable.not_not] at hc
        obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := hc
        exact ⟨hvl, a, Nat.not_lt.1 b, Nat.pos_of_ne_zero c, d, e⟩
      have hso : LogManagerImplementation.stateOf codec craw = st := by
        simp [LogManagerImplementation.stateOf, hraw]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_left_of_eq_true _
          _ (eq_true hc')]
      simp only [hver, hver', ↓reduceIte]
      rw [(votes_at (crypto := crypto) codec node cnum).1]
      simp only [interpretNodeHelper, mc_map_values_insert,
          votesOf_snoc, hso]

theorem mc_keepOf_ckvotes
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (n : LogManagerImplementation.Node) (ctx : LogManagerAPI.Context)
    (evt : Event) (C : Dafny.Map SeqNum (List CheckpointCodec.Record)) :
    keepOf codec { n with ckvotes := C } ctx evt =
      { keepOf codec n ctx evt with ckvotes := C } := by
  rcases evt with _ | _ | ⟨m, s⟩
  · rfl
  · rfl
  ·
    rcases hd : codec.dec
        m with _ | ⟨⟨asker, num⟩ | _ | _ | _ | _⟩ <;>
      simp only [keepOf, answerOf, hd]
    split_ifs <;> rfl

theorem mc_count_fetched (codec : Codec.Bytes LogManagerImplementation.Message)
    (n : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context
        LazySignature) (F : Dafny.Map SeqNum (Nat × ValueCertificate)) :
    LogManagerImplementation.count codec { n with fetched := F } rt =
      { LogManagerImplementation.count codec n rt with fetched := F } := by
  have hv : LogManagerImplementation.countedVote codec
      { n with fetched := F } rt.sys.verify
      rt.evt = LogManagerImplementation.countedVote codec n
        rt.sys.verify rt.evt := rfl
  unfold LogManagerImplementation.count
  dsimp only
  rw [hv]
  cases LogManagerImplementation.countedVote codec n rt.sys.verify rt.evt with
  | none => rfl
  | some v =>
    obtain ⟨num, r, ok⟩ := v
    dsimp only
    split <;> rfl

theorem keep_count (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature) :
    keepOf codec (LogManagerImplementation.count codec node rt) rt.ctx rt.evt =
      LogManagerImplementation.count codec
        (keepOf codec node rt.ctx rt.evt) rt := by
  have hk := mc_keep_shape codec node rt.ctx rt.evt
  have hc : LogManagerImplementation.count codec node rt =
      { node with ckvotes :=
                   (LogManagerImplementation.count codec node rt).ckvotes } :=
        by
    unfold LogManagerImplementation.count
    dsimp only
    split
    · split <;> rfl
    · rfl
  rw [hc, mc_keepOf_ckvotes, hk,
    mc_count_fetched codec node rt (keepOf codec node rt.ctx rt.evt).fetched]
  conv_rhs => rw [hc]

theorem interp_snapshot {Nonce : Type}
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature)
    (env : TxBuf) (before : ExecutionLedger.Ledger)
    (params : AbstractLogManager.Parameters) (size : NodeID)
    (atr : AbstractLogManager.Transition Private Nonce)
    (h1 : node.params.period = params.period ∧ node.params.issuers = size)
    (h2 : match atr.base with | .local_ _ ctx _ => ctx =
                               rt.ctx | .global _ => False) :
    interpretNodeHelper crypto codec
      (LogManagerImplementation.snapshot codec node rt env before).1 =
      AbstractLogManager.snapshot params size before
        (interpretNodeHelper crypto codec node) atr := by
  obtain ⟨hp, hs⟩ := h1
  rcases atr with ⟨⟨g⟩ | ⟨d, ctx, l⟩, ab⟩
  · exact h2.elim
  · simp only at h2
    subst h2
    unfold LogManagerImplementation.snapshot AbstractLogManager.snapshot
    simp only [hp, hs]
    by_cases hc : ExecutionLedger.reaches before node.ledger params.period =
        true ∧ node.ledger.exec > node.ledger.low
    · have hc' : (ExecutionLedger.reaches before node.ledger params.period &&
          decide (node.ledger.exec > node.ledger.low)) =
            true := by simp [hc.1, hc.2]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hc')]
      have hc'' :
          ExecutionLedger.reaches before (interpretNodeHelper crypto codec node).ledger
          params.period = true ∧ (interpretNodeHelper crypto codec node).ledger.exec >
          (interpretNodeHelper crypto codec node).ledger.low := hc
      rw [ite_eq_left_of_eq_true _ _ (eq_true hc'')]
      simp [interpretNodeHelper]
    · have hc' : ¬ (ExecutionLedger.reaches before node.ledger params.period &&
          decide (node.ledger.exec > node.ledger.low)) = true := by
        simpa using hc
      rw [ite_eq_right_of_eq_false _ _ (eq_false hc')]
      have hc'' : ¬ (ExecutionLedger.reaches before
          (interpretNodeHelper crypto codec node).ledger
          params.period = true ∧ (interpretNodeHelper crypto codec node).ledger.exec >
          (interpretNodeHelper crypto codec node).ledger.low) := hc
      rw [ite_eq_right_of_eq_false _ _ (eq_false hc'')]

theorem snapshot_spec (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature)
    (env : TxBuf) (before : ExecutionLedger.Ledger)
    {ρ : NodeID → Option NodeID} (h : NetSys ρ rt.sys) :
    let r := LogManagerImplementation.snapshot codec node rt env before
    let cond := ExecutionLedger.reaches before node.ledger node.params.period =
      true ∧ node.ledger.exec > node.ledger.low
    let state := CheckpointCodec.encodeState
      { cnts := ExecutionLedger.counters node.ledger node.params.issuers,
        snapshot := rt.ctx.snapshot () }
    r.1 = (if cond then
        { node with
          snaps := node.snaps.insert node.ledger.exec state,
          sdigs := node.sdigs.insert node.ledger.exec (rt.sys.hash state) }
      else node) ∧
    r.2 = env ∪ routed ρ (if cond then
      voteTxs codec node.params.id node.params.size node.ledger.exec
          (rt.sys.hash state) else ∅) := by
  dsimp only
  unfold LogManagerImplementation.snapshot
  by_cases hc : ExecutionLedger.reaches before node.ledger node.params.period =
      true ∧ node.ledger.exec > node.ledger.low
  · have hc' : (ExecutionLedger.reaches before node.ledger node.params.period &&
        decide (node.ledger.exec > node.ledger.low)) =
          true := by simp [hc.1, hc.2]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc'), ite_eq_left_of_eq_true _
      _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc)]
    exact ⟨rfl, transmitVoteD_spec codec node rt.sys env _ _ h⟩
  · have hc' :
        ¬ (ExecutionLedger.reaches before node.ledger node.params.period &&
        decide (node.ledger.exec > node.ledger.low)) = true := by
      simpa using hc
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc'), ite_eq_right_of_eq_false _
      _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc)]
    simp

theorem mc_install_low (l : ExecutionLedger.Ledger) (num : SeqNum)
    (cnts : List ExecutionLedger.Counter) (h : num > l.low) :
    (ExecutionLedger.install l num cnts).low = num ∧
      (ExecutionLedger.install l num cnts).exec ≥ l.exec := by
  unfold ExecutionLedger.install ExecutionLedger.compact
  by_cases he : num > l.exec
  · simp only [he, ↓reduceIte, h]
    exact ⟨trivial, Nat.le_of_lt he⟩
  · simp only [he, ↓reduceIte, h]
    exact ⟨trivial, le_refl _⟩

noncomputable def checkStableOf
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (verify : Verifier) (size : Nat) (num : SeqNum)
    (cert : Runtime.Message) : Option Runtime.Message :=
  if num = 0 then
    (if cert = ByteArray.empty then some ByteArray.empty else none)
  else
    let orecs := CheckpointCodec.decodeRecords cert
    match orecs with
    | none => none
    | some recs =>
      if ¬ Quorum.supermajority size (CheckpointCodec.voters recs).card =
          true then
        none
      else
        let agreed := CheckpointCodec.agreed size recs 0
        if agreed.isSome = true ∧
            (∀ i : Nat, i < recs.length → RecordOk codec verify size
                num recs[i]!) then
          some (LogManagerImplementation.stateOf codec agreed.get!)
        else
          none

theorem checkStable_is (codec : Codec.Bytes LogManagerImplementation.Message)
    (verify : Verifier) (size : Nat) (num : SeqNum) (cert : Runtime.Message) :
    LogManagerImplementation.checkStable codec verify size num cert () =
      checkStableOf codec verify size num cert := by
  unfold LogManagerImplementation.checkStable checkStableOf
  by_cases h0 : num = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    cases hr : CheckpointCodec.decodeRecords cert with
    | none => rfl
    | some recs =>
      dsimp only
      by_cases hq :
          Quorum.supermajority size (CheckpointCodec.voters recs).card = true
      · simp only [hq, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            not_true_eq_false]
        refine if_congr ?_ rfl rfl
        simp only [CoreImplementation.allHold, Bool.and_eq_true,
          decide_eq_true_eq, Dafny.Seq.length_gen, Dafny.Seq.getElem_gen]
        refine and_congr_right (fun _ => ?_)
        refine forall_congr' (fun i => ?_)
        constructor
        · intro hh hi
          have := hh hi
          rw [getElem!_pos recs i hi]
          simp only [Fin.getElem_fin] at this
          generalize recs[i] = r at this ⊢
          unfold RecordOk
          by_cases hs : r.src ≥ size
          · simp [hs, RuntimeLibrary.futureFalse] at this
          · simp only [hs, ↓reduceIte] at this
            refine ⟨Nat.lt_of_not_le hs, ?_⟩
            cases hd : codec.dec r.raw with
            | none => simp [hd, RuntimeLibrary.futureFalse] at this
            | some mm =>
              cases mm with
              | rawCheckpoint cnum st =>
                simp only [hd] at this ⊢
                by_cases hc : cnum = num
                · simp only [hc, ne_eq, not_true_eq_false, ↓reduceIte] at this
                  exact ⟨hc, this⟩
                · simp [hc, RuntimeLibrary.futureFalse] at this
              | _ => simp [hd, RuntimeLibrary.futureFalse] at this
        · intro hh hi
          have := hh hi
          rw [getElem!_pos recs i hi] at this
          simp only [Fin.getElem_fin]
          generalize recs[i] = r at this ⊢
          obtain ⟨hs, hd, hv⟩ := this
          simp only [Nat.not_le.2 hs, ↓reduceIte]
          cases hdr : codec.dec r.raw with
          | none => simp [hdr] at hd
          | some mm =>
            cases mm with
            | rawCheckpoint cnum st =>
              simp only [hdr] at hd ⊢
              simp [hd, hv]
            | _ => simp [hdr] at hd
      · simp [hq, RuntimeLibrary.futureNone]

theorem checkStable_records (codec : Codec.Bytes LogManagerImplementation.Message)
    (verify : Verifier) (size : Nat) (num : SeqNum) (cert : Runtime.Message)
    (recs : List CheckpointCodec.Record) (hn : 0 < num)
    (hd : CheckpointCodec.decodeRecords cert = some recs)
    (h : (LogManagerImplementation.checkStable codec verify size num cert ()).isSome =
      true) :
    Quorum.supermajority size (CheckpointCodec.voters recs).card = true ∧
    (CheckpointCodec.agreed size recs 0).isSome = true ∧
    ∀ i : Nat, i < recs.length → RecordOk codec verify size num recs[i]! := by
  rw [checkStable_is] at h
  unfold checkStableOf at h
  simp only [Nat.pos_iff_ne_zero.mp hn, ↓reduceIte, hd] at h
  split_ifs at h with hsm hok
  all_goals first
    | exact ⟨hsm, hok.1, hok.2⟩
    | simp at h

theorem checkStable_record_mem (codec : Codec.Bytes LogManagerImplementation.Message)
    (verify : Verifier) (size : Nat) (num : SeqNum) (cert : Runtime.Message)
    (recs : List CheckpointCodec.Record) (hn : 0 < num)
    (hd : CheckpointCodec.decodeRecords cert = some recs)
    (h : (LogManagerImplementation.checkStable codec verify size num cert ()).isSome =
      true) (r : CheckpointCodec.Record) (hr : r ∈ recs) :
    RecordOk codec verify size num r := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  have := (checkStable_records codec verify size num cert recs hn hd h).2.2 i hi
  rwa [getElem!_pos recs i hi] at this

theorem mc_recordOk_ext (codec : Codec.Bytes LogManagerImplementation.Message)
    (v : Verifier) (v' : Verifier) (size : Nat) (num : SeqNum)
    (h : ∀ a b c, (codec.dec b).isSome = true → v a b c () = v' a b c ())
    (r : CheckpointCodec.Record) :
    RecordOk codec v size num r ↔ RecordOk codec v' size num r := by
  unfold RecordOk
  cases hd : codec.dec r.raw with
  | none => simp
  | some mm => rw [h r.src r.raw r.sig (by simp [hd])]

theorem checkStable_ext (codec : Codec.Bytes LogManagerImplementation.Message)
    (v : Verifier) (v' : Verifier) (size : Nat)
    (num : SeqNum) (cert : Runtime.Message)
    (h : ∀ a b c, (codec.dec b).isSome = true → v a b c () = v' a b c ()) :
    LogManagerImplementation.checkStable codec v size num cert () =
      LogManagerImplementation.checkStable codec v' size num cert () := by
  rw [checkStable_is, checkStable_is]
  unfold checkStableOf
  simp only [mc_recordOk_ext codec v v' size num h]

theorem checkStableC_mono {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LogManagerImplementation.Message) (priv : Private)
    (priv' : Private) (num : SeqNum) (cert : Runtime.Message)
    (h1 : PrivLe priv priv')
    (h2 : (LogManagerImplementation.checkStable codec
      (EnumeratedNetwork.nodeVerify crypto
        (EnumeratedNetwork.honestNodes priv.nodes) priv.signed)
      priv.nodes.length num cert ()).isSome = true) :
    LogManagerImplementation.checkStable codec
      (EnumeratedNetwork.nodeVerify crypto
        (EnumeratedNetwork.honestNodes priv'.nodes) priv'.signed)
      priv'.nodes.length num cert () =
    LogManagerImplementation.checkStable codec
      (EnumeratedNetwork.nodeVerify crypto
        (EnumeratedNetwork.honestNodes priv.nodes) priv.signed)
      priv.nodes.length num cert () := by
  have hl := h1.1
  rw [hl, checkStable_is] at *
  rw [checkStable_is]
  have hv : ∀ r, RecordOk codec (verifier crypto priv) priv.nodes.length num r →
      RecordOk codec (verifier crypto priv') priv.nodes.length num r :=
    fun r ⟨a, b, c⟩ => ⟨a, b, verifier_mono crypto priv priv' _ _ _ h1 c⟩
  change (checkStableOf codec (verifier crypto priv) priv.nodes.length num
    cert).isSome = true at h2
  change checkStableOf codec (verifier crypto priv')
    priv.nodes.length num cert =
    checkStableOf codec (verifier crypto priv) priv.nodes.length num cert
  unfold checkStableOf at h2 ⊢
  by_cases h0 : num = 0
  · simp only [h0, ↓reduceIte]
  · simp only [h0, ↓reduceIte] at h2 ⊢
    cases hr : CheckpointCodec.decodeRecords cert with
    | none => rfl
    | some recs =>
      simp only [hr] at h2 ⊢
      by_cases hq : Quorum.supermajority priv.nodes.length
          (CheckpointCodec.voters recs).card = true
      · simp only [hq, not_true_eq_false, ↓reduceIte] at h2 ⊢
        by_cases hc :
            (CheckpointCodec.agreed priv.nodes.length recs 0).isSome = true ∧
            ∀ i, i < recs.length → RecordOk codec (verifier crypto priv)
                priv.nodes.length num recs[i]!
        · have hc' :
              (CheckpointCodec.agreed priv.nodes.length recs 0).isSome = true ∧
              ∀ i, i < recs.length →
                RecordOk codec (verifier crypto priv') priv.nodes.length
                  num recs[i]! :=
            ⟨hc.1, fun i hi => hv _ (hc.2 i hi)⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _
              _ (eq_true hc')]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at h2
          simp at h2
      · simp [hq] at h2

theorem checkStable_mono {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LogManagerImplementation.Message) (priv : Private)
    (priv' : Private) (num : SeqNum) (cert : Runtime.Message)
    (h1 : PrivLe priv priv')
    (h2 : (ckCheck crypto codec priv num cert).isSome = true) :
    ckCheck crypto codec priv' num cert =
      ckCheck crypto codec priv num cert := by
  have hb : (LogManagerImplementation.checkStable codec
      (EnumeratedNetwork.nodeVerify crypto
        (EnumeratedNetwork.honestNodes priv.nodes) priv.signed)
      priv.nodes.length num cert ()).isSome = true := by
    unfold ckCheck at h2
    split at h2
    · exact h2
    · cases hc : LogManagerImplementation.checkStable codec
          (EnumeratedNetwork.nodeVerify crypto
            (EnumeratedNetwork.honestNodes priv.nodes) priv.signed)
          priv.nodes.length num cert () with
      | none => rw [hc] at h2; simp at h2
      | some _ => rfl
  unfold ckCheck
  rw [checkStableC_mono crypto codec priv priv' num cert h1 hb]

theorem mc_map_values_filter {K V W : Type} [DecidableEq K] (m : Dafny.Map K V)
    (f : K → V → W)
    (P : K → Bool) : (m.filter P).mapValues f = (m.mapValues f).filter P := by
  ext k
  simp only [Dafny.Map.get?_mapValues, Dafny.Map.get?_filter]
  split <;> simp

theorem interp_stabilize {Nonce : Type} (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LogManagerImplementation.Message) (priv : Private)
    (node : LogManagerImplementation.Node) (verify : Verifier)
    (hash : Runtime.Hasher) (stable : Option
        (SeqNum × Runtime.Message × Runtime.Message))
    (h1 : node.params.size = priv.nodes.length)
    (h2 : ∀ a b c, verify a b c () = verifier crypto priv a b c ())
    (h3 : hash = crypto.hash) (hsd : SdigsOk crypto.hash node) :
    interpretNodeHelper crypto codec
      (LogManagerImplementation.stabilize codec verify hash node stable) =
      AbstractLogManager.stabilize (privateCall crypto codec) priv
        (interpretNodeHelper crypto codec node) stable := by
  have hv : verify = verifier crypto priv := by
    funext a b c; ext u
    cases u
    exact h2 a b c
  subst hv h3
  rcases stable with _ | ⟨num, cert, state⟩
  · rfl
  · unfold LogManagerImplementation.stabilize AbstractLogManager.stabilize
    dsimp only
    rw [stateDigest_eq hsd]
    have hiff : num > node.ledger.low →
        ((privateCall crypto codec).ckcheck priv num cert = some state ↔
          LogManagerImplementation.checkStable codec (verifier crypto priv)
            node.params.size num cert () = some (crypto.hash state)) := by
      intro hl
      rw [h1]
      exact ckCheck_iff crypto codec priv (Nat.lt_of_le_of_lt (Nat.zero_le _) hl)
    by_cases hc : num > node.ledger.low ∧
        LogManagerImplementation.checkStable codec (verifier crypto priv)
          node.params.size num cert () = some (crypto.hash state)
    · have hc' : (decide (num > node.ledger.low) &&
          LogManagerImplementation.checkStable codec (verifier crypto priv)
            node.params.size num
            cert () == some (crypto.hash state)) = true := by simp [hc.1, hc.2]
      have hcA : num > (interpretNodeHelper crypto codec node).ledger.low ∧
          (privateCall crypto codec).ckcheck priv num cert = some state :=
        ⟨hc.1, (hiff hc.1).2 hc.2⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hc'), ite_eq_left_of_eq_true _
          _ (eq_true hcA)]
      simp [interpretNodeHelper, mc_map_values_filter]
    · have hc' : ¬ (decide (num > node.ledger.low) &&
          LogManagerImplementation.checkStable codec (verifier crypto priv)
            node.params.size num cert () == some (crypto.hash state)) = true := by
        simpa using hc
      have hcA : ¬ (num > (interpretNodeHelper crypto codec node).ledger.low ∧
          (privateCall crypto codec).ckcheck priv num cert = some state) :=
        fun h => hc ⟨h.1, (hiff h.1).1 h.2⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false hc'),
        ite_eq_right_of_eq_false _ _ (eq_false hcA)]

theorem stabilize_fields (codec : Codec.Bytes LogManagerImplementation.Message)
    (verify : Verifier) (hash : Runtime.Hasher) (node : LogManagerImplementation.Node) (stable : Option
        (SeqNum × Runtime.Message × Runtime.Message)) :
    let n := LogManagerImplementation.stabilize codec verify hash node stable
    n.params = node.params ∧ n.answered = node.answered ∧
    n.awake = node.awake ∧
    (∀ m, m ∈ n.fetched → m ∈ node.fetched ∧ n.fetched.get! m =
        node.fetched.get! m) ∧
    (∀ m, m ∈ n.snaps → m ∈ node.snaps ∧ n.snaps.get! m = node.snaps.get! m) ∧
    n.ledger.low ≥ node.ledger.low ∧ n.ledger.exec ≥ node.ledger.exec ∧
    (n.ledger.low = node.ledger.low → n = node) := by
  intro n
  have hn : n = LogManagerImplementation.stabilize codec verify hash node stable :=
      rfl
  clear_value n
  have hid : n = node →
      n.params = node.params ∧ n.answered = node.answered ∧
      n.awake = node.awake ∧
      (∀ m, m ∈ n.fetched → m ∈ node.fetched ∧ n.fetched.get! m =
          node.fetched.get! m) ∧
      (∀ m, m ∈ n.snaps → m ∈ node.snaps ∧
          n.snaps.get! m = node.snaps.get! m) ∧
      n.ledger.low ≥ node.ledger.low ∧ n.ledger.exec ≥ node.ledger.exec ∧
      (n.ledger.low = node.ledger.low → n = node) := by
    rintro rfl
    exact ⟨rfl, rfl, rfl, fun m hm => ⟨hm, rfl⟩, fun m hm => ⟨hm, rfl⟩,
      le_refl _, le_refl _, fun _ => rfl⟩
  rcases stable with _ | ⟨num, cert, state⟩
  · exact hid hn
  · unfold LogManagerImplementation.stabilize at hn
    dsimp only at hn
    by_cases hc : (decide (num > node.ledger.low) &&
        LogManagerImplementation.checkStable codec verify
          node.params.size num cert () ==
            some (LogManagerImplementation.stateDigest hash node num state)) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at hn
      have hc' := hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc'
      obtain ⟨hinst1, hinst2⟩ :=
        mc_install_low node.ledger num (CheckpointCodec.decodeState state).cnts
          hc'.1
      subst hn
      refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, hinst2, ?_⟩
      · intro m hm
        simp only [Dafny.Map.mem_filter] at hm
        refine ⟨hm.1, ?_⟩
        simp [Dafny.Map.get!, Dafny.Map.get?_filter, hm.2]
      · intro m hm
        simp only [Dafny.Map.mem_filter] at hm
        refine ⟨hm.1, ?_⟩
        simp [Dafny.Map.get!, Dafny.Map.get?_filter, hm.2]
      · simp only [hinst1]; exact Nat.le_of_lt hc'.1
      · intro hl
        simp only [hinst1] at hl
        exact absurd hl (Nat.ne_of_gt hc'.1)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at hn
      exact hid hn

end LogManagerRemoveNetwork
