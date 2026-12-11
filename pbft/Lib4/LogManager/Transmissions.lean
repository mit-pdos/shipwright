import Lib4.LogManager.Defs
import Framework.Std.Lemmas

open Runtime (NodeID Time Event)
open NodeRuntime (Verifier)
open ProtocolDefinitions (SeqNum ValueCertificate Counter)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace LogManagerRemoveNetwork

theorem decodes (codec : Codec.Bytes LogManagerImplementation.Message)
    (msg : LogManagerImplementation.Message) (h : Codec.Invertible codec) :
    codec.dec (codec.enc msg) = some msg := by
  simpa [Codec.invertibleFor] using h msg

def routed (r : NodeID → Option NodeID) (txs : Finset Tx) :
    Finset Tx :=
  txs.biUnion (fun tx => match r tx.dest with
    | some j => {({ dest := j, msg := tx.msg, sigs := tx.sigs } :
        Tx)}
    | none => ∅)

def below (n : Nat) (d : NodeID) : Option NodeID :=
  if d < n then some d else none

theorem mem_routed (r : NodeID → Option NodeID)
    (txs : Finset Tx) (tx : Tx) :
    tx ∈ routed r txs ↔ ∃ t, t ∈ txs ∧ r t.dest = some tx.dest ∧
      tx.msg = t.msg ∧ tx.sigs = t.sigs := by
  simp only [routed, Finset.mem_biUnion]
  constructor
  · rintro ⟨t, ht, hx⟩
    split at hx
    · rename_i j hj
      simp only [Finset.mem_singleton] at hx
      subst hx
      exact ⟨t, ht, hj, rfl, rfl⟩
    · simp at hx
  · rintro ⟨t, ht, hr, hm, hs⟩
    refine ⟨t, ht, ?_⟩
    rw [hr]
    obtain ⟨d, m, sg⟩ := tx
    simp only at hm hs
    subst hm hs
    simp

theorem routed_union (r : NodeID → Option NodeID)
    (a b : Finset Tx) :
    routed r (a ∪ b) = routed r a ∪ routed r b :=
  Finset.union_biUnion

@[simp] theorem routed_empty (r : NodeID → Option NodeID) : routed r ∅ = ∅ :=
  Finset.biUnion_empty

theorem routed_of (r : NodeID → Option NodeID)
    (txs : Finset Tx)
    (h : ∀ tx, tx ∈ txs → r tx.dest = some tx.dest) : routed r txs = txs := by
  ext tx
  rw [mem_routed]
  constructor
  · rintro ⟨t, ht, hr, hm, hs⟩
    rw [h t ht] at hr
    obtain ⟨d, m, sg⟩ := tx
    obtain ⟨d', m', sg'⟩ := t
    simp only [Option.some.injEq] at hr hm hs
    subst hr hm hs
    exact ht
  · intro ht
    exact ⟨tx, ht, h tx ht, rfl, rfl⟩

theorem routed_below (n : Nat) (txs : Finset Tx)
    (h : ∀ tx, tx ∈ txs → tx.dest < n) : routed (below n) txs = txs :=
  routed_of _ txs (fun tx htx => by simp [below, h tx htx])

def NetSys (r : NodeID → Option NodeID)
    (sys : NodeRuntime.Procedures TxBuf LazySignature) : Prop :=
  (∀ m, sys.sign m = m) ∧
  (∀ (env : TxBuf) (d : NodeID) (m : Runtime.Message)
      (sigs : List LazySignature),
    sys.transmit env d m sigs = env ∪ routed r
        {({ dest := d, msg := m, sigs := sigs } : Tx)})

def idTransmit (n : Nat) : NodeRuntime.Transmitter TxBuf LazySignature :=
  fun env d m sigs =>
    if d < n then env ∪ {({ dest := d, msg := m, sigs := sigs } : Tx)} else env

noncomputable def idProcedures {Nonce : Type} (crypto : Cryptosystem Nonce)
    (honest : List Bool) (signed : Finset EnumeratedNetwork.Envelope) (time : Time) :
    NodeRuntime.Procedures TxBuf LazySignature :=
  { sign := EnumeratedNetwork.sign, verify := EnumeratedNetwork.nodeVerify crypto honest signed,
    transmit := idTransmit honest.length, clock := EnumeratedNetwork.clock time, hash := crypto.hash }

theorem idTransmit_routed (n : Nat) (env : TxBuf) (d : NodeID)
    (m : Runtime.Message) (sigs : List LazySignature) :
    idTransmit n env d m sigs =
      env ∪ routed (below n) {({ dest := d, msg := m, sigs := sigs } : Tx)} := by
  simp only [idTransmit, routed, Finset.singleton_biUnion, below]
  split <;> simp

theorem procedures_netSys {Nonce : Type} (crypto : Cryptosystem Nonce)
    (honest : List Bool) (signed : Finset EnumeratedNetwork.Envelope)
    (time : Time) (verify : Verifier) : NetSys (below honest.length)
        (idProcedures crypto honest signed time) ∧
      NetSys (below honest.length)
        { idProcedures crypto honest signed time with
            verify := verify } :=
  ⟨⟨fun _ => rfl, idTransmit_routed _⟩, ⟨fun _ => rfl, idTransmit_routed _⟩⟩

theorem transmitAll_spec (r : NodeID → Option NodeID)
    (transmit : NodeRuntime.Transmitter TxBuf LazySignature)
    (buf : TxBuf) (msg : Runtime.Message)
    (sigs : List LazySignature) (num : NodeID)
    (h : ∀ (env : TxBuf) (d : NodeID) (m : Runtime.Message)
      (s : List LazySignature), transmit env d m s = env ∪ routed r
          {({ dest := d, msg := m, sigs := s } : Tx)}) :
    RuntimeLibrary.transmitAll transmit buf msg sigs num =
      buf ∪ routed r (Dafny.Set.ofFn num (fun id =>
        ({ dest := id, msg := msg, sigs := sigs } :
            Tx))) := by
  induction num generalizing buf with
  | zero => rw [RuntimeLibrary.transmitAll]; simp [Dafny.Set.ofFn]
  | succ n ih =>
    rw [RuntimeLibrary.transmitAll]
    simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.succ_sub_one]
    rw [ih, h, Finset.union_assoc, ← routed_union]
    congr 2
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton, Dafny.Set.mem_ofFn]
    constructor
    · rintro (hx | ⟨i, hi, rfl⟩)
      · exact ⟨n, by omega, hx.symm⟩
      · exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      by_cases hin : i = n
      · subst hin; exact Or.inl rfl
      · exact Or.inr ⟨i, by omega, rfl⟩

def allTxs (size : Nat) (msg : Runtime.Message) : Finset Tx :=
  Dafny.Set.ofFn size
    (fun d => ({ dest := d, msg := msg, sigs := [] } : Tx))

def fetchTxs (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node) (num : SeqNum) :
    Finset Tx :=
  allTxs node.params.size
    (codec.enc (.fetch (asker := node.params.id) (num := num)))

def answerOf (node : LogManagerImplementation.Node)
    (ctx : LogManagerAPI.Context) (num : SeqNum) :
      Option (Nat × ValueCertificate) :=
  if num ∈
    node.fetched then some (node.fetched.get! num) else ctx.decisionOf num

noncomputable def keepOf (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node) (ctx : LogManagerAPI.Context)
    (evt : Event) : LogManagerImplementation.Node :=
  match evt with
  | .message msg _ =>
    let omsg := codec.dec msg
    match omsg with
    | some (.fetch asker num) =>
      if asker < node.params.size ∧ num ≥ node.ledger.low then
        let d := answerOf node ctx num
        if d.isSome = true ∧ num ∉ node.fetched then
          { node with fetched := node.fetched.insert num d.get! }
        else
          node
      else
        node
    | _ => node
  | _ => node

def stableMsg (codec : Codec.Bytes LogManagerImplementation.Message)
    (snum : SeqNum) (scert : Runtime.Message) : Runtime.Message :=
  codec.enc (.stable (snum := snum) (scert := scert))

def voteTxs (codec : Codec.Bytes LogManagerImplementation.Message)
    (id : NodeID) (size : Nat) (num : SeqNum) (state : Runtime.Message) :
    Finset Tx :=
  Dafny.Set.ofFn size (fun d =>
    ({ dest := d, msg := voteMsg codec id num state, sigs :=
        [voteRaw codec num state] } :
      Tx))

def retxTxs (codec : Codec.Bytes LogManagerImplementation.Message)
    (hash : Runtime.Hasher)
    (node : LogManagerImplementation.Node) (num : SeqNum) :
    Finset Tx :=
  if h : num ≤ node.ledger.low then
    ∅
  else
    (if num ∈ node.snaps then
      voteTxs codec node.params.id node.params.size num
          (hash (node.snaps.get! num)) else ∅) ∪
      retxTxs codec hash node (num - 1)
termination_by num
decreasing_by unfold SeqNum at *; omega

def stableTxs (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node) (dest : NodeID) (full : Bool)
    (now : Time) : Finset Tx :=
  if LogManagerImplementation.mayAnswer node dest now = true then
    {({ dest := dest, msg := stableMsg codec node.ledger.low
          (RuntimeLibrary.packPair node.scert
            (if full then node.sstate else ByteArray.empty)), sigs :=
         [] } :
      Tx)}
  else
    ∅

noncomputable def answerTxs
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node) (ctx : LogManagerAPI.Context)
    (evt : Event) (now : Time) : Finset Tx :=
  match evt with
  | .message msg _ =>
    let omsg := codec.dec msg
    match omsg with
    | some (.fetch asker num) =>
      if asker < node.params.size ∧ num < node.ledger.low then
        stableTxs codec node asker true now
      else if asker < node.params.size then
        let d := answerOf node ctx num
        if d.isSome = true then
          {({ dest := asker,
              msg := codec.enc (.decision (num := num) (depoch := d.get!.1)
                (dcert := ProtocolDefinitions.encodeValueCertificate d.get!.2)),
              sigs := [] } : Tx)}
        else
          ∅
      else
        ∅
    | _ => ∅
  | _ => ∅

def StaleVoteAt (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context
        LazySignature) (now : Time) : Prop :=
  match rt.evt with
  | .message msg sigs =>
    sigs.length = 1 ∧ node.ledger.low ≠ 0 ∧
    match codec.dec msg with
    | some (.checkpoint voter craw) =>
      voter < node.params.size ∧ voter ≠ node.params.id ∧
      LogManagerImplementation.mayAnswer node voter now = true ∧
      match codec.dec craw with
      | some (.rawCheckpoint cnum _) =>
        0 < cnum ∧ cnum ≤ node.ledger.low ∧
            rt.sys.verify voter craw sigs[0]! () = true
      | _ => False
    | _ => False
  | _ => False

def staleFull (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node) (craw : Runtime.Message) : Bool :=
  match codec.dec craw with
  | some (.rawCheckpoint cnum _) => decide (cnum < node.ledger.low)
  | _ => true

noncomputable def staleTxs
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature)
    (now : Time) : Finset Tx :=
  if StaleVoteAt codec node rt now then
    match rt.evt with
    | .message msg _ =>
      match codec.dec msg with
      | some (.checkpoint voter craw) =>
        stableTxs codec node voter (staleFull codec node craw) now
      | _ => ∅
    | _ => ∅
  else
    ∅

def VoterFetchAt (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context
        LazySignature) : Prop :=
  match rt.evt with
  | .message msg sigs =>
    sigs.length = 1 ∧
    match codec.dec msg with
    | some (.checkpoint voter craw) =>
      voter < node.params.size ∧ voter ≠ node.params.id ∧
      match codec.dec craw with
      | some (.rawCheckpoint cnum _) =>
        cnum > node.ledger.exec ∧
        (voter ∈ CheckpointCodec.voters
          (LogManagerImplementation.records node cnum) ∨
          cnum > node.ledger.low + node.params.window) ∧
        rt.sys.verify voter craw sigs[0]! () = true
      | _ => False
    | _ => False
  | _ => False

noncomputable def voterFetchTxs
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context
        LazySignature) : Finset Tx :=
  if VoterFetchAt codec node rt then
    match rt.evt with
    | .message msg _ =>
      match codec.dec msg with
      | some (.checkpoint voter _) =>
        {({ dest := voter,
            msg := codec.enc
              (.fetch (asker := node.params.id) (num := rt.ctx.base)),
            sigs := [] } : Tx)}
      | _ => ∅
    | _ => ∅
  else
    ∅

def nudgeMsg (codec : Codec.Bytes LogManagerImplementation.Message)
    (num : SeqNum) (cert : Runtime.Message) : Runtime.Message :=
  stableMsg codec num (RuntimeLibrary.packPair cert ByteArray.empty)

noncomputable def nudgeTxs
    (codec : Codec.Bytes LogManagerImplementation.Message) (verify : Verifier)
    (node : LogManagerImplementation.Node) (num : SeqNum)
    (cert : Runtime.Message) : Finset Tx :=
  match CheckpointCodec.decodeRecords cert with
  | none => ∅
  | some recs =>
    if (LogManagerImplementation.checkStable codec verify node.params.size num
        cert ()).isSome then
      (LogManagerImplementation.nudgeDests node num recs).toFinset.image
        (fun d => ({ dest := d, msg := nudgeMsg codec num cert, sigs := [] } : Tx))
    else ∅

theorem nudgeTxs_mem (codec : Codec.Bytes LogManagerImplementation.Message)
    (verify : Verifier) (node : LogManagerImplementation.Node) (num : SeqNum)
    (cert : Runtime.Message) (tx : Tx) :
    tx ∈ nudgeTxs codec verify node num cert ↔
      ∃ recs, CheckpointCodec.decodeRecords cert = some recs ∧
        (LogManagerImplementation.checkStable codec verify node.params.size num
          cert ()).isSome = true ∧
        ∃ d ∈ LogManagerImplementation.nudgeDests node num recs,
          tx = { dest := d, msg := nudgeMsg codec num cert, sigs := [] } := by
  unfold nudgeTxs
  rcases CheckpointCodec.decodeRecords cert with _ | recs
  · simp
  · dsimp only
    split
    · rename_i hc
      simp only [Finset.mem_image, List.mem_toFinset, Option.some.injEq,
        exists_eq_left', hc, true_and]
      constructor
      · rintro ⟨d, hd, rfl⟩; exact ⟨d, hd, rfl⟩
      · rintro ⟨d, hd, rfl⟩; exact ⟨d, hd, rfl⟩
    · rename_i hc
      simp [hc]

theorem transmitTo_spec (r : NodeID → Option NodeID)
    (transmit : NodeRuntime.Transmitter TxBuf LazySignature)
    (buf : TxBuf) (msg : Runtime.Message)
    (sigs : List LazySignature) (ds : List NodeID)
    (h : ∀ (env : TxBuf) (d : NodeID) (m : Runtime.Message)
      (s : List LazySignature), transmit env d m s = env ∪ routed r
          {({ dest := d, msg := m, sigs := s } : Tx)}) :
    RuntimeLibrary.transmitTo transmit buf msg sigs ds =
      buf ∪ routed r (ds.toFinset.image (fun id =>
        ({ dest := id, msg := msg, sigs := sigs } : Tx))) := by
  induction ds generalizing buf with
  | nil => simp [RuntimeLibrary.transmitTo]
  | cons d ds ih =>
    rw [RuntimeLibrary.transmitTo, ih, h, Finset.union_assoc, ← routed_union,
      List.toFinset_cons, Finset.image_insert, Finset.insert_eq]

theorem sendNudge_spec (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (sys : NodeRuntime.Procedures TxBuf LazySignature)
    (env : TxBuf) (num : SeqNum) (cert : Runtime.Message)
    {ρ : NodeID → Option NodeID} (h : NetSys ρ sys) :
    LogManagerImplementation.sendNudge codec node sys env num cert =
      env ∪ routed ρ (nudgeTxs codec sys.verify node num cert) := by
  unfold LogManagerImplementation.sendNudge nudgeTxs
  rcases CheckpointCodec.decodeRecords cert with _ | recs
  · simp
  · dsimp only
    split
    · exact transmitTo_spec ρ _ _ _ _ _ h.2
    · simp

noncomputable def timeoutTxs
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (hash : Runtime.Hasher) (verify : Verifier)
    (node : LogManagerImplementation.Node) (ctx : LogManagerAPI.Context)
    (t : Time) : Finset Tx :=
  (if LogManagerImplementation.dueAt node t = true ∧
      (ctx.behind = true ∨ ctx.holding () = true) then
    fetchTxs codec node (ctx.base) else ∅)
  ∪ (if LogManagerImplementation.dueAt node t = true ∧
      node.ledger.low < ctx.wm () then
    nudgeTxs codec verify node (ctx.wm ()) (ctx.wmCert ()) else ∅)
  ∪ (if LogManagerImplementation.dueAt node t = true then
      retxTxs codec hash node node.ledger.exec else ∅)

theorem transmitAll_unsigned (sys : NodeRuntime.Procedures TxBuf LazySignature)
    (env : TxBuf) (msg : Runtime.Message) (size : Nat)
    {ρ : NodeID → Option NodeID} (h : NetSys ρ sys) :
    RuntimeLibrary.transmitAll sys.transmit env msg [] size =
      env ∪ routed ρ (allTxs size msg) := by
  rw [transmitAll_spec ρ _ _ _ _ _ h.2]
  rfl

theorem fetch_spec (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (sys : NodeRuntime.Procedures TxBuf LazySignature)
    (env : TxBuf) (num : SeqNum) {ρ : NodeID → Option NodeID}
    (h : NetSys ρ sys) :
    LogManagerImplementation.sendFetch codec node sys env num =
      env ∪ routed ρ (fetchTxs codec node num) :=
  transmitAll_unsigned sys env _ _ h

theorem transmitVoteD_spec
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (sys : NodeRuntime.Procedures TxBuf LazySignature) (env : TxBuf)
    (num : SeqNum) (d : Runtime.Message) {ρ : NodeID → Option NodeID}
    (h : NetSys ρ sys) :
    LogManagerImplementation.transmitVoteD codec node sys env num d =
      env ∪ routed ρ
        (voteTxs codec node.params.id node.params.size num d) := by
  unfold LogManagerImplementation.transmitVoteD
  simp only [h.1]
  rw [transmitAll_spec ρ _ _ _ _ _ h.2]
  rfl

theorem transmitVote_spec
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (sys : NodeRuntime.Procedures TxBuf LazySignature) (env : TxBuf)
    (num : SeqNum) (state : Runtime.Message) {ρ : NodeID → Option NodeID}
    (h : NetSys ρ sys) :
    LogManagerImplementation.transmitVote codec node sys env num state =
      env ∪ routed ρ
        (voteTxs codec node.params.id node.params.size num
          (sys.hash state)) :=
  transmitVoteD_spec codec node sys env num (sys.hash state) h

theorem retransmitVotes_spec
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (sys : NodeRuntime.Procedures TxBuf LazySignature)
    (env : TxBuf) (num : SeqNum) {ρ : NodeID → Option NodeID}
    (h : NetSys ρ sys) :
    LogManagerImplementation.retransmitVotes codec node sys env num =
      env ∪ routed ρ (retxTxs codec sys.hash node num) := by
  induction num generalizing env with
  | zero =>
    rw [LogManagerImplementation.retransmitVotes, retxTxs]
    simp
  | succ n ih =>
    rw [LogManagerImplementation.retransmitVotes, retxTxs]
    by_cases hl : n + 1 ≤ node.ledger.low
    · simp [hl]
    · simp only [hl, ↓reduceDIte, Nat.succ_sub_one]
      rw [ih]
      by_cases hs : n + 1 ∈ node.snaps
      · simp only [hs, ↓reduceDIte, ↓reduceIte, transmitVote_spec codec
          node sys env _ _ h, Dafny.Map.get_eq_get!, Finset.union_assoc,
          routed_union]
      · simp [hs]

def AnsweredFrom (node : LogManagerImplementation.Node)
    (node' : LogManagerImplementation.Node) (now : Time) : Prop :=
  ∀ d, d ∈ node'.answered →
    (d ∈ node.answered ∧ node'.answered.get! d = node.answered.get! d) ∨
    (node'.answered.get! d = (node.ledger.low, now) ∧ node.ledger.low > 0)

theorem mc_answer_d (node : LogManagerImplementation.Node)
    (ctx : LogManagerAPI.Context) (num : SeqNum) : (if h :
      num ∈ node.fetched then
      some (node.fetched.get num h) else ctx.decisionOf num) =
      answerOf node ctx num := by
  unfold answerOf
  split_ifs with h
  · rw [Dafny.Map.get_eq_get!]
  · rfl

theorem answerStable_spec
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (sys : NodeRuntime.Procedures TxBuf LazySignature) (env : TxBuf)
    (dest : NodeID) (full : Bool) (now : Time) {ρ : NodeID → Option NodeID}
    (h : NetSys ρ sys) :
    let r := LogManagerImplementation.answerStable codec node sys env dest full
      now
    r.2 = env ∪ routed ρ (stableTxs codec node dest full now) ∧
    r.1 = { node with answered := r.1.answered } ∧
    (∀ d, d ∈ r.1.answered ∧ d ≠ dest →
      d ∈ node.answered ∧ r.1.answered.get! d = node.answered.get! d) ∧
    (dest ∈ r.1.answered → (dest ∈ node.answered ∧ r.1.answered.get! dest =
        node.answered.get! dest) ∨
        r.1.answered.get! dest = (node.ledger.low, now)) ∧
    (r.1.answered ≠ node.answered → LogManagerImplementation.mayAnswer node
        dest now = true) := by
  dsimp only
  unfold LogManagerImplementation.answerStable
  by_cases hm : LogManagerImplementation.mayAnswer node dest now = true
  · simp only [hm, ↓reduceIte]
    refine ⟨?_, trivial, ?_, ?_, fun _ => trivial⟩
    · simp [h.2, stableTxs, hm, stableMsg]
    · rintro d ⟨hd, hne⟩
      simp only [Dafny.Map.mem_insert] at hd
      refine ⟨hd.resolve_left hne, ?_⟩
      simp [Dafny.Map.get!, Dafny.Map.get?_insert_of_ne _ _ _ _ hne]
    · intro _
      right
      simp [Dafny.Map.get!]
  · simp only [hm, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, trivial, ?_, ?_, ?_⟩
    · simp [stableTxs, hm]
    · intro d hd; exact ⟨hd.1, trivial⟩
    · intro hd; exact Or.inl ⟨hd, trivial⟩
    · intro h'; exact absurd rfl h'

theorem answer_spec (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context
        LazySignature) (now : Time) {ρ : NodeID → Option NodeID}
          (h : NetSys ρ rt.sys) :
    let r := LogManagerImplementation.answer codec node rt now
    r.2 = rt.env ∪ routed ρ (answerTxs codec node rt.ctx rt.evt now) ∧
    r.1 = { keepOf codec node rt.ctx rt.evt with answered := r.1.answered } ∧
    (r.1.answered ≠ node.answered → node.ledger.low > 0) ∧
    AnsweredFrom node r.1 now := by
  dsimp only
  rcases rt with ⟨sys, env, ctx, evt⟩
  simp only at h ⊢
  have hrefl : ∀ n : LogManagerImplementation.Node, n.answered =
      node.answered →
      AnsweredFrom node n now := fun n hn d hd => Or.inl ⟨hn ▸ hd, by rw [hn]⟩
  unfold LogManagerImplementation.answer answerTxs
  rcases evt with _ | _ | ⟨m, s⟩
  · simp [keepOf, hrefl]
  · simp [keepOf, hrefl]
  · dsimp only
    rcases hdec : codec.dec m with _ | ⟨⟨asker, num⟩ | _ | _ | _ | _⟩ <;>
      try simp [keepOf, hdec, hrefl]
    by_cases hlow : asker < node.params.size ∧ num < node.ledger.low
    · obtain ⟨ha, hl⟩ := hlow
      have hs := answerStable_spec codec node sys env asker true now h
      dsimp only at hs
      have hn : ¬ node.ledger.low ≤ num := Nat.not_le.2 hl
      have h0 : node.ledger.low > 0 := Nat.lt_of_le_of_lt (Nat.zero_le _) hl
      simp only [ha, hl, hn, ↓reduceIte, and_false, and_self]
      refine ⟨hs.1, hs.2.1, fun _ => h0, ?_⟩
      intro d hd
      by_cases hdd : d = asker
      · subst hdd
        rcases hs.2.2.2.1 hd with h1 | h1
        · exact Or.inl h1
        · exact Or.inr ⟨h1, h0⟩
      · exact Or.inl (hs.2.2.1 d ⟨hd, hdd⟩)
    · by_cases ha : asker < node.params.size
      · have hl : node.ledger.low ≤ num :=
            Nat.not_lt.1 (fun hl => hlow ⟨ha, hl⟩)
        have hl' : ¬ num < node.ledger.low := Nat.not_lt.2 hl
        simp only [ha, hl, hl', ↓reduceIte, and_false, and_self, mc_answer_d]
        by_cases hd : (answerOf node ctx num).isSome = true
        · by_cases hf : num ∈ node.fetched
          · simp [hd, hf, h.2, hrefl]
          · simp [hd, hf, h.2, hrefl]
        · simp [hd, hrefl]
      · simp [ha, hrefl]

theorem answerStaleVote_spec
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature)
    (env : TxBuf) (now : Time) {ρ : NodeID → Option NodeID}
    (h : NetSys ρ rt.sys) :
    let r := LogManagerImplementation.answerStaleVote codec node rt env now
    r.2 = env ∪ routed ρ (staleTxs codec node rt now) ∧
    r.1 = { node with answered := r.1.answered } ∧
    r.1 = (LogManagerImplementation.answerStaleVote codec node rt ∅ now).1 ∧
    (r.1.answered ≠ node.answered → node.ledger.low > 0) ∧
    AnsweredFrom node r.1 now := by
  dsimp only
  rcases rt with ⟨sys, env0, ctx, evt⟩
  simp only at h ⊢
  have hrefl : ∀ n : LogManagerImplementation.Node, n.answered =
      node.answered →
      AnsweredFrom node n now := fun n hn d hd => Or.inl ⟨hn ▸ hd, by rw [hn]⟩
  have hst : ∀ (e : TxBuf) (dest : NodeID) (full : Bool),
      (LogManagerImplementation.answerStable codec node sys e dest full now).1 =
        (LogManagerImplementation.answerStable codec node sys ∅
            dest full now).1 := by
    intro e dest full
    unfold LogManagerImplementation.answerStable
    split <;> rfl
  unfold LogManagerImplementation.answerStaleVote staleTxs StaleVoteAt
  rcases evt with _ | _ | ⟨m, s⟩
  · simp [hrefl]
  · simp [hrefl]
  · dsimp only
    by_cases hs : s.length = 1 ∧ node.ledger.low ≠ 0
    · obtain ⟨hs1, hl0⟩ := hs
      have h0 : node.ledger.low > 0 := Nat.pos_of_ne_zero hl0
      simp only [hs1, hl0, ne_eq, not_true_eq_false, decide_false, true_and,
          not_false_eq_true]
      rcases hdec : codec.dec m with _ | ⟨_ | _ | ⟨voter, craw⟩ | _ | _⟩ <;>
        try simp [hrefl]
      simp only [hl0, ↓reduceIte]
      by_cases hc : (node.params.size ≤ voter ∨ voter = node.params.id) ∨
          LogManagerImplementation.mayAnswer node voter now = false
      · have hn : ¬ (voter < node.params.size ∧ ¬voter = node.params.id ∧
            LogManagerImplementation.mayAnswer node voter now = true ∧
            match codec.dec craw with
            | some (LogManagerAPI.Message.rawCheckpoint cnum _) =>
              0 < cnum ∧ cnum ≤ node.ledger.low ∧
                sys.verify voter craw (s[0]?.getD default) () = true
            | _ => False) := by
          rintro ⟨a, b, c, _⟩
          rcases hc with (x | x) | x
          · exact absurd a (Nat.not_lt.2 x)
          · exact b x
          · simp [x] at c
        simp only [hc, hn, ↓reduceIte]
        simp [hrefl]
      · simp only [not_or, Nat.not_le, Bool.not_eq_false] at hc
        obtain ⟨⟨hv1, hv2⟩, hv3⟩ := hc
        simp only [hv1, hv2, hv3, Nat.not_le.2 hv1, not_false_eq_true,
          true_and, or_self, Bool.true_eq_false, ↓reduceIte]
        rcases hraw : codec.dec craw with _ | ⟨_ | _ | _ | ⟨cnum, st⟩ | _⟩ <;>
          try simp [hrefl]
        by_cases hk : (0 < cnum ∧ cnum ≤ node.ledger.low) ∧
            sys.verify voter craw (s[0]?.getD default) () = true
        · simp only [hk]
          have hs := answerStable_spec codec node sys env voter
            (decide (cnum < node.ledger.low)) now h
          dsimp only at hs
          refine ⟨by simpa [staleFull, hraw] using hs.1, hs.2.1, hst _ _ _,
            fun _ => h0, ?_⟩
          intro d hd
          by_cases hdd : d = voter
          · subst hdd
            rcases hs.2.2.2.1 hd with h1 | h1
            · exact Or.inl h1
            · exact Or.inr ⟨h1, h0⟩
          · exact Or.inl (hs.2.2.1 d ⟨hd, hdd⟩)
        · have hk' : ¬ (0 < cnum ∧ cnum ≤ node.ledger.low ∧
              sys.verify voter craw (s[0]?.getD default) () = true) :=
            fun x => hk ⟨⟨x.1, x.2.1⟩, x.2.2⟩
          simp only [hk, hk', ↓reduceIte]
          simp [hrefl]
    · have hc : (decide (s.length ≠ 1) || node.ledger.low == 0) = true := by
        by_cases h1 : s.length = 1
        · have : node.ledger.low = 0 := by by_contra h2; exact hs ⟨h1, h2⟩
          simp [this]
        · simp [h1]
      have hn : ¬ (s.length = 1 ∧ node.ledger.low ≠ 0 ∧
          match codec.dec m with
          | some (LogManagerAPI.Message.checkpoint voter craw) =>
            voter < node.params.size ∧ voter ≠ node.params.id ∧
              LogManagerImplementation.mayAnswer node voter now = true ∧
              match codec.dec craw with
              | some (LogManagerAPI.Message.rawCheckpoint cnum _) =>
                0 < cnum ∧ cnum ≤ node.ledger.low ∧
                    sys.verify voter craw s[0]! () = true
              | _ => False
          | _ => False) := fun x => hs ⟨x.1, x.2.1⟩
      simp only [hc, hn, ↓reduceIte]
      simp [hrefl]

theorem fetchFromVoter_spec
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context
        LazySignature) (env : TxBuf) {ρ : NodeID → Option NodeID}
          (h : NetSys ρ rt.sys) :
    LogManagerImplementation.fetchFromVoter codec node rt env =
      env ∪ routed ρ (voterFetchTxs codec node rt) := by
  rcases rt with ⟨sys, env0, ctx, evt⟩
  simp only at h ⊢
  unfold LogManagerImplementation.fetchFromVoter voterFetchTxs VoterFetchAt
  rcases evt with _ | _ | ⟨m, s⟩
  · simp
  · simp
  · dsimp only
    by_cases hs1 : s.length = 1
    · simp only [hs1, ne_eq, not_true_eq_false, true_and, ↓reduceIte]
      rcases hdec : codec.dec m with _ | ⟨_ | _ | ⟨voter, craw⟩ | _ | _⟩ <;>
        try simp
      by_cases hc : node.params.size ≤ voter ∨ voter = node.params.id
      · have hn : ¬ (voter < node.params.size ∧ ¬voter = node.params.id ∧
            match codec.dec craw with
            | some (LogManagerAPI.Message.rawCheckpoint cnum _) =>
              node.ledger.exec < cnum ∧
                (voter ∈ CheckpointCodec.voters
                  (LogManagerImplementation.records node cnum) ∨
                  node.ledger.low + node.params.window < cnum) ∧
                sys.verify voter craw (s[0]?.getD default) () = true
            | _ => False) := by
          rintro ⟨a, b, _⟩
          rcases hc with x | x
          · exact absurd a (Nat.not_lt.2 x)
          · exact b x
        simp only [hc, hn, ↓reduceIte]
        simp
      · simp only [not_or, Nat.not_le] at hc
        obtain ⟨hv1, hv2⟩ := hc
        simp only [hv1, hv2, Nat.not_le.2 hv1, not_false_eq_true, true_and,
            or_self, ↓reduceIte]
        rcases hraw : codec.dec craw with _ | ⟨_ | _ | _ | ⟨cnum, st⟩ | _⟩ <;>
          try simp
        simp only [and_assoc]
        split_ifs
        · rw [h.2]
        · simp
    · simp [hs1]

def UnsignedEncoded (codec : Codec.Bytes LogManagerImplementation.Message)
    (txs : Finset Tx) : Prop :=
  ∀ tx, tx ∈ txs → tx.sigs = [] ∧ ∃ m, tx.msg = codec.enc m

theorem allTxs_shape (codec : Codec.Bytes LogManagerImplementation.Message)
    (size : Nat) (m : LogManagerImplementation.Message) :
    UnsignedEncoded codec (allTxs size (codec.enc m)) := by
  intro tx htx
  simp only [allTxs, Dafny.Set.mem_ofFn] at htx
  obtain ⟨d, _, rfl⟩ := htx
  exact ⟨rfl, m, rfl⟩

theorem stableTxs_shape (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node) (dest : NodeID) (full : Bool)
    (now : Time) :
    UnsignedEncoded codec (stableTxs codec node dest full now) := by
  intro tx htx
  unfold stableTxs at htx
  split at htx
  · simp only [Finset.mem_singleton] at htx
    subst htx
    exact ⟨rfl, _, rfl⟩
  · simp at htx

theorem answerTxs_shape (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node) (ctx : LogManagerAPI.Context)
    (evt : Event) (now : Time) :
    UnsignedEncoded codec (answerTxs codec node ctx evt now) := by
  intro tx htx
  unfold answerTxs at htx
  dsimp only at htx
  split at htx
  · split at htx
    · split_ifs at htx
      · exact stableTxs_shape codec node _ _ now tx htx
      · simp only [Finset.mem_singleton] at htx
        subst htx
        exact ⟨rfl, _, rfl⟩
      · simp at htx
      · simp at htx
    · simp at htx
  · simp at htx

theorem staleTxs_shape (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context
        LazySignature) (now : Time) :
    UnsignedEncoded codec (staleTxs codec node rt now) := by
  intro tx htx
  unfold staleTxs at htx
  split_ifs at htx
  · split at htx
    · split at htx
      · exact stableTxs_shape codec node _ _ now tx htx
      · simp at htx
    · simp at htx
  · simp at htx

theorem voterFetchTxs_shape
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature) :
    UnsignedEncoded codec (voterFetchTxs codec node rt) := by
  intro tx htx
  unfold voterFetchTxs at htx
  split_ifs at htx
  · split at htx
    · split at htx
      · simp only [Finset.mem_singleton] at htx
        subst htx
        exact ⟨rfl, _, rfl⟩
      · simp at htx
    · simp at htx
  · simp at htx

def TxsOk (codec : Codec.Bytes LogManagerImplementation.Message)
    (txs : Finset Tx) : Prop :=
  ∀ tx, tx ∈ txs → (∃ m, tx.msg = codec.enc m) ∧ (tx.sigs = [] ∨
      (∃ n s, tx.sigs = [voteRaw codec n s]))

theorem voteTxs_ok (codec : Codec.Bytes LogManagerImplementation.Message)
    (id : NodeID)
    (size : Nat) (num : SeqNum) (state : Runtime.Message) :
    TxsOk codec (voteTxs codec id size num state) := by
  intro tx htx
  simp only [voteTxs, Dafny.Set.mem_ofFn] at htx
  obtain ⟨d, _, rfl⟩ := htx
  exact ⟨⟨_, rfl⟩, Or.inr ⟨num, state, rfl⟩⟩

theorem retxTxs_ok (codec : Codec.Bytes LogManagerImplementation.Message)
    (hash : Runtime.Hasher)
    (node : LogManagerImplementation.Node) (num : SeqNum) :
    TxsOk codec (retxTxs codec hash node num) ∧
    (∀ tx, tx ∈ retxTxs codec hash node num →
      ∃ n, n ∈ node.snaps ∧ node.ledger.low < n ∧ n ≤ num ∧
        tx.sigs = [voteRaw codec n (hash (node.snaps.get! n))]) := by
  induction num with
  | zero =>
    rw [retxTxs]
    simp only [Nat.zero_le, ↓reduceDIte]
    exact ⟨fun tx htx => by simp at htx, fun tx htx => by simp at htx⟩
  | succ n ih =>
    rw [retxTxs]
    by_cases hl : n + 1 ≤ node.ledger.low
    · simp only [hl, ↓reduceDIte]
      exact ⟨fun tx htx => by simp at htx, fun tx htx => by simp at htx⟩
    · simp only [hl, ↓reduceDIte, Nat.succ_sub_one]
      refine ⟨?_, ?_⟩
      · intro tx htx
        rcases Finset.mem_union.1 htx with htx | htx
        · split_ifs at htx
          · exact voteTxs_ok codec _ _ _ _ tx htx
          · simp at htx
        · exact ih.1 tx htx
      · intro tx htx
        rcases Finset.mem_union.1 htx with htx | htx
        · split_ifs at htx with hs
          · simp only [voteTxs, Dafny.Set.mem_ofFn] at htx
            obtain ⟨d, _, rfl⟩ := htx
            exact ⟨n + 1, hs, Nat.lt_of_not_le hl, le_refl _, rfl⟩
          · simp at htx
        · obtain ⟨k, hk1, hk2, hk3, hk4⟩ := ih.2 tx htx
          exact ⟨k, hk1, hk2, Nat.le_succ_of_le hk3, hk4⟩

theorem unsigned_txsOk (codec : Codec.Bytes LogManagerImplementation.Message)
    (txs : Finset Tx) (h : UnsignedEncoded codec txs) :
    TxsOk codec txs := by
  intro tx htx
  exact ⟨(h tx htx).2, Or.inl (h tx htx).1⟩

theorem nudgeTxs_shape (codec : Codec.Bytes LogManagerImplementation.Message)
    (verify : Verifier) (node : LogManagerImplementation.Node) (num : SeqNum)
    (cert : Runtime.Message) :
    UnsignedEncoded codec (nudgeTxs codec verify node num cert) := by
  intro tx htx
  unfold nudgeTxs at htx
  split at htx
  · simp at htx
  · split_ifs at htx
    · simp only [Finset.mem_image] at htx
      obtain ⟨d, -, rfl⟩ := htx
      exact ⟨rfl, _, rfl⟩
    · simp at htx

theorem nudgeTxs_below (codec : Codec.Bytes LogManagerImplementation.Message)
    (verify : Verifier) (node : LogManagerImplementation.Node) (num : SeqNum)
    (cert : Runtime.Message) :
    ∀ tx ∈ nudgeTxs codec verify node num cert, tx.dest < node.params.size := by
  intro tx htx
  unfold nudgeTxs at htx
  split at htx
  · simp at htx
  · split_ifs at htx
    · simp only [Finset.mem_image, List.mem_toFinset] at htx
      obtain ⟨d, hd, rfl⟩ := htx
      unfold LogManagerImplementation.nudgeDests at hd
      dsimp only
      split at hd
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        rcases List.mem_cons.1 hd with rfl | hd
        · exact hc.2
        · simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hd
          exact hd.2.2
      · simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hd
        exact hd.2.2
    · simp at htx

theorem timeoutTxs_ok (codec : Codec.Bytes LogManagerImplementation.Message)
    (hash : Runtime.Hasher) (verify : Verifier)
    (node : LogManagerImplementation.Node) (ctx : LogManagerAPI.Context)
    (t : Time) :
    TxsOk codec (timeoutTxs codec hash verify node ctx t) := by
  have hr := retxTxs_ok codec hash node node.ledger.exec
  intro tx htx
  unfold timeoutTxs at htx
  simp only [Finset.mem_union] at htx
  rcases htx with (h1 | h1) | h1
  · split_ifs at h1
    · exact unsigned_txsOk codec _ (allTxs_shape codec _ _) tx h1
    · simp at h1
  · split_ifs at h1
    · exact unsigned_txsOk codec _ (nudgeTxs_shape codec verify node _ _) tx h1
    · simp at h1
  · split_ifs at h1
    · exact hr.1 tx h1
    · simp at h1

def TxEncodingValid {M : Type} (codec : Codec.Bytes M) (txs : TxBuf) : Prop :=
  ∀ tx ∈ txs, ProofBuilder.ValidEncoding codec tx.msg ∧
    ∀ i : Nat, ∀ h : i < tx.sigs.length, ProofBuilder.ValidEncoding codec tx.sigs[i]

theorem txsOk_encoded (codec : Codec.Bytes LogManagerImplementation.Message)
    (txs : Finset Tx) (h : TxsOk codec txs) :
    TxEncodingValid codec txs := by
  intro tx htx
  obtain ⟨⟨m, hm⟩, hs⟩ := h tx htx
  refine ⟨⟨m, hm.symm⟩, ?_⟩
  intro i hi
  rcases hs with hs | ⟨n, st, hs⟩
  · simp [hs] at hi
  · have : i = 0 := by simp [hs] at hi; omega
    subst this
    simp only [hs, List.getElem_cons_zero]
    exact ⟨_, rfl⟩

theorem txsOk_routed (codec : Codec.Bytes LogManagerImplementation.Message)
    (ρ : NodeID → Option NodeID) (txs : Finset Tx)
    (h : TxsOk codec txs) : TxsOk codec (routed ρ txs) := by
  intro tx htx
  obtain ⟨t, ht, -, hm, hs⟩ := (mem_routed ρ txs tx).1 htx
  rw [hm, hs]
  exact h t ht

def DestsBelow (n : Nat) (txs : Finset Tx) : Prop :=
  ∀ tx, tx ∈ txs → tx.dest < n

theorem destsBelow_union {n : Nat} {a b : Finset Tx}
    (ha : DestsBelow n a) (hb : DestsBelow n b) : DestsBelow n (a ∪ b) := by
  intro tx htx
  rcases Finset.mem_union.1 htx with h | h
  · exact ha tx h
  · exact hb tx h

theorem destsBelow_ite {n : Nat} (c : Prop) [Decidable c]
    {a b : Finset Tx}
    (ha : c → DestsBelow n a) (hb : ¬ c → DestsBelow n b) :
    DestsBelow n (if c then a else b) := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

theorem destsBelow_empty (n : Nat) : DestsBelow n ∅ := by
  intro tx htx; simp at htx

theorem allTxs_below (size : Nat) (msg : Runtime.Message) :
    DestsBelow size (allTxs size msg) := by
  intro tx htx
  simp only [allTxs, Dafny.Set.mem_ofFn] at htx
  obtain ⟨d, hd, rfl⟩ := htx
  exact hd

theorem voteTxs_below (codec : Codec.Bytes LogManagerImplementation.Message)
    (id : NodeID) (size : Nat) (num : SeqNum) (state : Runtime.Message) :
    DestsBelow size (voteTxs codec id size num state) := by
  intro tx htx
  simp only [voteTxs, Dafny.Set.mem_ofFn] at htx
  obtain ⟨d, hd, rfl⟩ := htx
  exact hd

theorem retxTxs_below (codec : Codec.Bytes LogManagerImplementation.Message)
    (hash : Runtime.Hasher)
    (node : LogManagerImplementation.Node) (num : SeqNum) :
    DestsBelow node.params.size (retxTxs codec hash node num) := by
  induction num with
  | zero =>
    rw [retxTxs]
    simp only [Nat.zero_le, ↓reduceDIte]
    exact destsBelow_empty _
  | succ n ih =>
    rw [retxTxs]
    by_cases hl : n + 1 ≤ node.ledger.low
    · simp only [hl, ↓reduceDIte]
      exact destsBelow_empty _
    · simp only [hl, ↓reduceDIte, Nat.succ_sub_one]
      refine destsBelow_union (destsBelow_ite _ (fun _ => ?_)
        (fun _ => destsBelow_empty _)) ih
      exact voteTxs_below codec _ _ _ _

theorem stableTxs_below (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node) (dest : NodeID) (full : Bool)
    (now : Time) (n : Nat) (h : dest < n) : DestsBelow n
        (stableTxs codec node dest full now) := by
  intro tx htx
  unfold stableTxs at htx
  split at htx
  · simp only [Finset.mem_singleton] at htx
    subst htx
    exact h
  · simp at htx

theorem answerTxs_below (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node) (ctx : LogManagerAPI.Context)
    (evt : Event) (now : Time) :
    DestsBelow node.params.size (answerTxs codec node ctx evt now) := by
  intro tx htx
  unfold answerTxs at htx
  dsimp only at htx
  split at htx
  · split at htx
    · split_ifs at htx with h1 h2
      · exact stableTxs_below codec node _ _ now _ h1.1 tx htx
      · simp only [Finset.mem_singleton] at htx
        subst htx
        exact h2
      · simp at htx
      · simp at htx
    · simp at htx
  · simp at htx

theorem staleTxs_below (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature)
    (now : Time) :
    DestsBelow node.params.size (staleTxs codec node rt now) := by
  intro tx htx
  rcases rt with ⟨sys, env, ctx, evt⟩
  unfold staleTxs StaleVoteAt at htx
  rcases evt with _ | _ | ⟨m, s⟩
  · simp at htx
  · simp at htx
  · dsimp only at htx
    rcases hd : codec.dec m with
        _ | ⟨_ | _ | ⟨voter, craw⟩ | _ | _⟩ <;>
      simp only [hd, and_false, ↓reduceIte, Finset.notMem_empty] at htx
    split_ifs at htx with hS
    · exact stableTxs_below codec node voter _ now _ hS.2.2.1 tx htx
    · simp at htx

theorem voterFetchTxs_below
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature) :
    DestsBelow node.params.size (voterFetchTxs codec node rt) := by
  intro tx htx
  rcases rt with ⟨sys, env, ctx, evt⟩
  unfold voterFetchTxs VoterFetchAt at htx
  rcases evt with _ | _ | ⟨m, s⟩
  · simp at htx
  · simp at htx
  · dsimp only at htx
    rcases hd : codec.dec m with
        _ | ⟨_ | _ | ⟨voter, craw⟩ | _ | _⟩ <;>
      simp only [hd, and_false, ↓reduceIte, Finset.notMem_empty] at htx
    split_ifs at htx with hS
    · simp only [Finset.mem_singleton] at htx
      subst htx
      exact hS.2.1
    · simp at htx

theorem timeoutTxs_below (codec : Codec.Bytes LogManagerImplementation.Message)
    (hash : Runtime.Hasher) (verify : Verifier)
    (node : LogManagerImplementation.Node) (ctx : LogManagerAPI.Context)
    (t : Time) :
    DestsBelow node.params.size (timeoutTxs codec hash verify node ctx t) := by
  unfold timeoutTxs
  refine destsBelow_union (destsBelow_union ?_ ?_) ?_ <;>
    refine destsBelow_ite _ (fun _ => ?_) (fun _ => destsBelow_empty _)
  · exact allTxs_below _ _
  · exact nudgeTxs_below codec verify node _ _
  · exact retxTxs_below codec hash node _

theorem routed_timeoutTxs
    (codec : Codec.Bytes LogManagerImplementation.Message)
    (hash : Runtime.Hasher) (verify : Verifier)
    (node : LogManagerImplementation.Node) (ctx : LogManagerAPI.Context)
    (t : Time) :
    routed (below node.params.size) (timeoutTxs codec hash verify node ctx t) =
      timeoutTxs codec hash verify node ctx t :=
  routed_below _ _ (timeoutTxs_below codec hash verify node ctx t)

section Sim
open LogManagerImplementation (answerStable answer count snapshot
  answerStaleVote fetchFromVoter sendFetch sendNudge transmitVote transmitVoteD
  retransmitVotes idle
  messageStep handleHelper)

variable {E1 E2 L : Type}

structure SysSim (f : E1 → E2) (s1 : NodeRuntime.Procedures E1 L)
    (s2 : NodeRuntime.Procedures E2 L) : Prop where
  sign : s2.sign = s1.sign
  verify : s2.verify = s1.verify
  clock : s2.clock = s1.clock
  hash : s2.hash = s1.hash
  transmit : ∀ e d m sg, s2.transmit (f e) d m sg = f (s1.transmit e d m sg)

variable {f : E1 → E2} {s1 : NodeRuntime.Procedures E1 L}
  {s2 : NodeRuntime.Procedures E2 L}

theorem transmitAll_sim (h : SysSim f s1 s2) (e : E1) (m : Runtime.Message)
    (sg : List L) (n : Nat) :
    RuntimeLibrary.transmitAll s2.transmit (f e) m sg n =
      f (RuntimeLibrary.transmitAll s1.transmit e m sg n) := by
  induction n generalizing e with
  | zero => simp [RuntimeLibrary.transmitAll]
  | succ n ih =>
    rw [RuntimeLibrary.transmitAll.eq_1 s2.transmit (f e),
      RuntimeLibrary.transmitAll.eq_1 s1.transmit e]
    simp only [Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
    rw [h.transmit, ih]

theorem sendFetch_sim (h : SysSim f s1 s2) (codec : Codec.Bytes Message)
    (node : Node) (e : E1) (num : ProtocolDefinitions.SeqNum) :
    sendFetch codec node s2 (f e) num = f (sendFetch codec node s1 e num) := by
  simp only [sendFetch, transmitAll_sim h]

theorem transmitTo_sim (h : SysSim f s1 s2) (e : E1) (m : Runtime.Message)
    (sg : List L) (ds : List NodeID) :
    RuntimeLibrary.transmitTo s2.transmit (f e) m sg ds =
      f (RuntimeLibrary.transmitTo s1.transmit e m sg ds) := by
  induction ds generalizing e with
  | nil => rfl
  | cons d ds ih => simp only [RuntimeLibrary.transmitTo, h.transmit, ih]

theorem sendNudge_sim (h : SysSim f s1 s2) (codec : Codec.Bytes Message)
    (node : Node) (e : E1) (num : ProtocolDefinitions.SeqNum)
    (cert : Runtime.Message) :
    sendNudge codec node s2 (f e) num cert =
      f (sendNudge codec node s1 e num cert) := by
  unfold sendNudge
  split
  · rfl
  · simp only [h.verify, transmitTo_sim h]
    split <;> rfl

theorem answerStable_sim (h : SysSim f s1 s2) (codec : Codec.Bytes Message)
    (node : Node) (e : E1) (dest : NodeID) (full : Bool) (now : Time) :
    answerStable codec node s2 (f e) dest full now =
      Prod.map id f (answerStable codec node s1 e dest full now) := by
  unfold answerStable
  split <;> simp [h.transmit]

theorem transmitVoteD_sim (h : SysSim f s1 s2) (codec : Codec.Bytes Message)
    (node : Node) (e : E1) (num : ProtocolDefinitions.SeqNum)
    (d : Runtime.Message) :
    transmitVoteD codec node s2 (f e) num d =
      f (transmitVoteD codec node s1 e num d) := by
  simp only [transmitVoteD, h.sign, transmitAll_sim h]

theorem transmitVote_sim (h : SysSim f s1 s2) (codec : Codec.Bytes Message)
    (node : Node) (e : E1) (num : ProtocolDefinitions.SeqNum)
    (state : Runtime.Message) :
    transmitVote codec node s2 (f e) num state =
      f (transmitVote codec node s1 e num state) := by
  simp only [transmitVote, h.hash, transmitVoteD_sim h]

theorem retransmitVotes_sim (h : SysSim f s1 s2) (codec : Codec.Bytes Message)
    (node : Node) (e : E1) (num : ProtocolDefinitions.SeqNum) :
    retransmitVotes codec node s2 (f e) num =
      f (retransmitVotes codec node s1 e num) := by
  induction num generalizing e with
  | zero =>
    rw [LogManagerImplementation.retransmitVotes.eq_1 codec node s2,
      LogManagerImplementation.retransmitVotes.eq_1 codec node s1]
    simp
  | succ n ih =>
    rw [LogManagerImplementation.retransmitVotes.eq_1 codec node s2,
      LogManagerImplementation.retransmitVotes.eq_1 codec node s1]
    split
    · rfl
    · simp only []
      have : (if h2 : n + 1 ∈ node.snaps then
            transmitVote codec node s2 (f e) (n + 1) (node.snaps.get (n + 1) h2)
          else f e) = f (if h2 : n + 1 ∈ node.snaps then
            transmitVote codec node s1 e (n + 1) (node.snaps.get (n + 1) h2)
          else e) := by
        split <;> simp [transmitVote_sim h]
      rw [this]
      exact ih _

structure InSim (f : E1 → E2)
    (r1 : NodeRuntime.Input E1 LogManagerAPI.Context L)
    (r2 : NodeRuntime.Input E2 LogManagerAPI.Context L) : Prop where
  sys : SysSim f r1.sys r2.sys
  env : r2.env = f r1.env
  ctx : r2.ctx = r1.ctx
  evt : r2.evt = r1.evt

variable {r1 : NodeRuntime.Input E1 LogManagerAPI.Context L}
  {r2 : NodeRuntime.Input E2 LogManagerAPI.Context L}

theorem count_sim (h : InSim f r1 r2) (codec : Codec.Bytes Message)
    (node : Node) : count codec node r2 = count codec node r1 := by
  simp only [count, h.sys.verify, h.evt]

theorem answer_sim (h : InSim f r1 r2) (codec : Codec.Bytes Message)
    (node : Node) (now : Time) :
    answer codec node r2 now = Prod.map id f (answer codec node r1 now) := by
  simp only [answer, h.evt, h.ctx, h.env, h.sys.transmit,
    answerStable_sim h.sys]
  repeat' split
  all_goals simp_all

theorem snapshot_sim (h : InSim f r1 r2) (codec : Codec.Bytes Message)
    (node : Node) (e : E1) (before : ExecutionLedger.Ledger) :
    snapshot codec node r2 (f e) before =
      Prod.map id f (snapshot codec node r1 e before) := by
  unfold snapshot
  split
  · simp [h.ctx, h.sys.hash, transmitVoteD_sim h.sys]
  · rfl

theorem answerStaleVote_sim (h : InSim f r1 r2) (codec : Codec.Bytes Message)
    (node : Node) (e : E1) (now : Time) :
    answerStaleVote codec node r2 (f e) now =
      Prod.map id f (answerStaleVote codec node r1 e now) := by
  simp only [answerStaleVote, h.evt, h.sys.verify, answerStable_sim h.sys]
  repeat' split
  all_goals simp_all

theorem fetchFromVoter_sim (h : InSim f r1 r2) (codec : Codec.Bytes Message)
    (node : Node) (e : E1) :
    fetchFromVoter codec node r2 (f e) = f (fetchFromVoter codec node r1 e) := by
  simp only [fetchFromVoter, h.evt, h.ctx, h.sys.verify, h.sys.transmit]
  repeat' split
  all_goals simp_all

theorem ite_sim {α β : Type} (g : α → β) (c : Prop) [Decidable c] (a b : α) :
    (if c then g a else g b) = g (if c then a else b) := by
  split <;> rfl

theorem messageStep_sim (h : InSim f r1 r2) (codec : Codec.Bytes Message)
    (node : Node) (ledger : ExecutionLedger.Ledger) :
    messageStep codec node r2 ledger =
      Prod.map id f (messageStep codec node r1 ledger) := by
  unfold messageStep
  simp (maxSteps := 4000000) only [h.ctx, h.sys.clock, h.sys.verify, h.sys.hash,
    count_sim h, answer_sim h, Prod.map_fst, Prod.map_snd, Prod.map_apply,
    id_eq, answerStaleVote_sim h, fetchFromVoter_sim h, snapshot_sim h]

theorem handleHelper_sim (h : InSim f r1 r2) (codec : Codec.Bytes Message)
    (node : Node) :
    handleHelper codec node r2 = Prod.map id f (handleHelper codec node r1) := by
  unfold handleHelper
  rw [h.evt]
  split
  · simp only [h.ctx, h.env]
    by_cases hi : (!node.awake || idle node (r1.ctx.holding ())
        (r1.ctx.peerInitial ()) (r1.ctx.behind)) = true
    · simp only [hi, ↓reduceIte, Prod.map_apply, id_eq]
    · simp only [hi, Bool.false_eq_true, ↓reduceIte, Prod.map_apply, id_eq,
        Prod.mk.injEq, true_and]
      simp only [ite_sim f, sendFetch_sim h.sys, sendNudge_sim h.sys,
        retransmitVotes_sim h.sys]
  · rw [h.ctx]
    exact messageStep_sim h codec node _

end Sim

def idOf (d : Runtime.Directory.Indexed)
    (s : NodeRuntime.Procedures Buffer LazySignature) :
    NodeRuntime.Procedures TxBuf LazySignature :=
  { sign := s.sign, verify := s.verify, transmit := idTransmit d.size,
    clock := s.clock, hash := s.hash }

@[simp] theorem lift_empty (d : Runtime.Directory.Indexed) : lift d ∅ = ∅ := by
  simp [lift]

theorem lift_union (d : Runtime.Directory.Indexed) (a b : TxBuf) :
    lift d (a ∪ b) = lift d a ∪ lift d b := by
  simp only [lift, Finset.filter_union, Finset.image_union]

theorem mem_lift (d : Runtime.Directory.Indexed) (S : TxBuf)
    (tx : EnumeratedNetwork.Transmission) : tx ∈ lift d S ↔
      ∃ t ∈ S, t.dest < d.size ∧ tx = ⟨d.address! t.dest, t.msg, t.sigs⟩ := by
  simp only [lift, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨t, ⟨ht, hd⟩, rfl⟩; exact ⟨t, ht, hd, rfl⟩
  · rintro ⟨t, ht, hd, rfl⟩; exact ⟨t, ⟨ht, hd⟩, rfl⟩

theorem sysSim_lift (d : Runtime.Directory.Indexed) (env : Buffer)
    (s : NodeRuntime.Procedures Buffer LazySignature)
    (hT : ∀ e i m sg, s.transmit e i m sg = EnumeratedNetwork.nodeTransmit d e i m sg) :
    SysSim (fun e => env ∪ lift d e) (idOf d s) s := by
  refine ⟨rfl, rfl, rfl, rfl, fun e i m sg => ?_⟩
  rw [hT]
  simp only [EnumeratedNetwork.nodeTransmit, idOf, idTransmit]
  split
  · next hi =>
    have h1 : lift d {({ dest := i, msg := m, sigs := sg } : Tx)} =
        {⟨d.address! i, m, sg⟩} := by
      simp only [lift, Finset.filter_singleton, hi, ↓reduceIte,
        Finset.image_singleton]
    rw [lift_union, h1, ← Finset.union_assoc]
    rfl
  · rfl

theorem sysSim_below (n : Nat)
    (s : NodeRuntime.Procedures TxBuf LazySignature)
    (hT : s.transmit = idTransmit n) :
    SysSim (fun e : TxBuf => e.filter (fun t => t.dest < n)) s s := by
  refine ⟨rfl, rfl, rfl, rfl, fun e i m sg => ?_⟩
  rw [hT]
  simp only [idTransmit]
  split
  · next hi =>
    rw [Finset.filter_union, Finset.filter_singleton]
    simp only [hi, ↓reduceIte]
  · rfl

theorem handleHelper_lift (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node) (d : Runtime.Directory.Indexed)
    (s : NodeRuntime.Procedures Buffer LazySignature) (env : Buffer)
    (ctx : LogManagerAPI.Context) (evt : Event)
    (hT : ∀ e i m sg, s.transmit e i m sg = EnumeratedNetwork.nodeTransmit d e i m sg) :
    LogManagerImplementation.handleHelper codec node
        { sys := s, env := env, ctx := ctx, evt := evt } =
      Prod.map id (fun e => env ∪ lift d e)
        (LogManagerImplementation.handleHelper codec node
          { sys := idOf d s, env := ∅, ctx := ctx, evt := evt }) := by
  have := handleHelper_sim (f := fun e => env ∪ lift d e)
    (r1 := { sys := idOf d s, env := ∅, ctx := ctx, evt := evt })
    (r2 := { sys := s, env := env, ctx := ctx, evt := evt })
    ⟨sysSim_lift d env s hT, by simp, rfl, rfl⟩ codec node
  exact this

theorem handleHelper_below (codec : Codec.Bytes LogManagerImplementation.Message)
    (node : LogManagerImplementation.Node) (n : Nat)
    (rt : NodeRuntime.Input TxBuf LogManagerAPI.Context LazySignature)
    (hT : rt.sys.transmit = idTransmit n) (hE : rt.env = ∅) :
    ∀ tx ∈ (LogManagerImplementation.handleHelper codec node rt).2,
      tx.dest < n := by
  have := handleHelper_sim (f := fun e : TxBuf => e.filter (fun t => t.dest < n))
    (r1 := rt) (r2 := rt) ⟨sysSim_below n rt.sys hT, by simp [hE], rfl, rfl⟩
    codec node
  intro tx htx
  rw [this] at htx
  simp only [Prod.map_snd, Finset.mem_filter] at htx
  exact htx.2

theorem lift_valid {M : Type} (codec : Codec.Bytes M)
    (d : Runtime.Directory.Indexed) (S : TxBuf) (h : TxEncodingValid codec S) :
    ProofBuilder.TransmissionEncodingValidBuffer codec (lift d S) := by
  intro tx htx
  obtain ⟨t, ht, -, rfl⟩ := (mem_lift d S tx).1 htx
  exact h t ht

end LogManagerRemoveNetwork
