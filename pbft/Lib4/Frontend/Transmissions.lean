import Lib4.Frontend.FrontendRemoveNetwork
import Framework.Std.Lemmas

open Runtime (NodeID Time Event)
open NodeRuntime (Verifier)
open ProtocolDefinitions (SeqNum Counter)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace FrontendRemoveNetwork

theorem messageCodec_invertible (msg : FrontendAPI.Message) :
    FrontendImplementation.decodeMessage
      (FrontendImplementation.encodeMessage msg) = some msg := by
  cases msg <;> simp [FrontendImplementation.encodeMessage,
        FrontendImplementation.decodeMessage]

theorem codec_invertible_request (msg : FrontendAPI.Message)
    (h : match msg with | .request _ _ => True | _ => False) :
    let codec := FrontendImplementation.messageCodec
    codec.dec (codec.enc msg) = some msg :=
  messageCodec_invertible msg

theorem codec_invertible :
    Codec.Invertible FrontendImplementation.messageCodec := by
  intro x
  simp [Codec.invertibleFor, FrontendImplementation.messageCodec,
      messageCodec_invertible]

theorem decodes (codec : Codec.Bytes FrontendAPI.Message)
    (msg : FrontendAPI.Message) (h : Codec.Invertible codec) :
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

theorem ite_lt_le_iff (a b x : Nat) :
    (if a < b then b else a) ≤ x ↔ a ≤ x ∧ b ≤ x := by
  split_ifs <;> omega

theorem live_get? (node : FrontendImplementation.Node) (c : Nat) :
    node.live.get? c = if node.low ≤ c then node.issued.get? c else none :=
  node.own.liveOk c

theorem live_mem (node : FrontendImplementation.Node) (c : Nat) :
    c ∈ node.live ↔ node.low ≤ c ∧ c ∈ node.issued := by
  rw [Dafny.Map.mem_iff_get?_isSome, Dafny.Map.mem_iff_get?_isSome,
    live_get? node c]
  by_cases h : node.low ≤ c <;> simp [h]

theorem live_issuedAt (node : FrontendImplementation.Node) (c : Nat)
    (h : node.low ≤ c) : issuedAt node.live c = issuedAt node.issued c := by
  have hg := live_get? node c
  simp only [h, ↓reduceIte] at hg
  unfold issuedAt Dafny.Map.get!
  simp only [Dafny.Map.mem_iff_get?_isSome, hg]

theorem ownTxs_live (codec : Codec.Bytes FrontendAPI.Message)
    (node : FrontendImplementation.Node) (id : NodeID) (reps : List NodeID)
    (lo hi : Nat) : ownTxs codec node.live id reps lo hi =
      ownTxs codec node.issued id reps
        (if lo < node.low then node.low else lo) hi := by
  ext tx
  simp only [ownTxs, Finset.mem_image, Finset.mem_product, Finset.mem_filter,
    Finset.mem_range, Prod.exists, live_mem]
  constructor
  · rintro ⟨c, d, ⟨⟨hc1, hc2, hl, hc3⟩, hd⟩, rfl⟩
    refine ⟨c, d, ⟨⟨hc1, by split_ifs with h1; exacts [hl, hc2], hc3⟩, hd⟩, ?_⟩
    simp only [ownTx, reqMsg, reqRaw, live_issuedAt node c hl]
  · rintro ⟨c, d, ⟨⟨hc1, hc2, hc3⟩, hd⟩, rfl⟩
    have hl : node.low ≤ c := by
      split_ifs at hc2 with h1
      exacts [hc2, Nat.le_trans (Nat.le_of_not_lt h1) hc2]
    have hlo : lo ≤ c := by
      split_ifs at hc2 with h1
      exacts [Nat.le_trans (Nat.le_of_lt h1) hc2, hc2]
    refine ⟨c, d, ⟨⟨hc1, hlo, hl, hc3⟩, hd⟩, ?_⟩
    simp only [ownTx, reqMsg, reqRaw, live_issuedAt node c hl]

theorem ownTxsTo_live (codec : Codec.Bytes FrontendAPI.Message)
    (node : FrontendImplementation.Node) (id : NodeID)
    (lo hi : Nat) (d : NodeID) : ownTxsTo codec node.live id lo hi d =
      ownTxsTo codec node.issued id
        (if lo < node.low then node.low else lo) hi d := by
  ext tx
  simp only [ownTxsTo, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range, live_mem]
  constructor
  · rintro ⟨c, ⟨hc1, hc2, hl, hc3⟩, rfl⟩
    refine ⟨c, ⟨hc1, by split_ifs with h1; exacts [hl, hc2], hc3⟩, ?_⟩
    simp only [ownTx, reqMsg, reqRaw, live_issuedAt node c hl]
  · rintro ⟨c, ⟨hc1, hc2, hc3⟩, rfl⟩
    have hl : node.low ≤ c := by
      split_ifs at hc2 with h1
      exacts [hc2, Nat.le_trans (Nat.le_of_not_lt h1) hc2]
    have hlo : lo ≤ c := by
      split_ifs at hc2 with h1
      exacts [Nat.le_trans (Nat.le_of_lt h1) hc2, hc2]
    refine ⟨c, ⟨hc1, hlo, hl, hc3⟩, ?_⟩
    simp only [ownTx, reqMsg, reqRaw, live_issuedAt node c hl]

theorem transmitOwn_spec (codec : Codec.Bytes FrontendAPI.Message)
    (node : FrontendImplementation.Node)
    (sys : NodeRuntime.Procedures TxBuf LazySignature)
    (env : TxBuf) (cnt : FrontendAPI.Counter) {ρ : NodeID → Option NodeID}
    (h : NetSys ρ sys) :
    FrontendImplementation.transmitOwn codec node sys env cnt =
      env ∪ routed ρ
        (ownTxsAt codec node.live node.params.id node.params.replicas cnt) := by
  unfold FrontendImplementation.transmitOwn ownTxsAt
  by_cases hc : cnt ∈ node.live
  · simp only [hc, ↓reduceDIte, ↓reduceIte]
    rw [transmitTo_spec ρ _ _ _ _ _ h.2, h.1, List.toFinset_reverse]
    congr 1
    simp only [ownTx, reqMsg, reqMsgP, reqRaw, reqRawP, issuedAt,
      hc, ↓reduceIte, Dafny.Map.get_eq_get!]
  · simp [hc]

theorem ownTxs_empty (codec : Codec.Bytes FrontendAPI.Message)
    (issued : Dafny.Map FrontendAPI.Counter Runtime.Message)
    (id : NodeID) (size : List NodeID) (lo : Nat) (hi : Nat) (h : hi ≤ lo) :
    ownTxs codec issued id size lo hi = ∅ := by
  unfold ownTxs
  ext tx
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_filter,
    Finset.mem_range, Finset.notMem_empty, iff_false, not_exists, not_and]
  intro cd hcd
  omega

theorem ownTxs_split (codec : Codec.Bytes FrontendAPI.Message)
    (issued : Dafny.Map FrontendAPI.Counter Runtime.Message)
    (id : NodeID) (size : List NodeID) (lo : Nat) (hi : Nat) (h : lo < hi) :
    ownTxs codec issued id size lo hi =
      ownTxsAt codec issued id size lo ∪ ownTxs codec issued id size
        (lo + 1) hi := by
  ext tx
  simp only [ownTxs, ownTxsAt, Finset.mem_union, Finset.mem_image,
    Finset.mem_product, Finset.mem_filter, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨c, d, ⟨⟨hc1, hc2, hc3⟩, hd⟩, rfl⟩
    by_cases hcl : c = lo
    · subst hcl
      left
      simp only [hc3, ↓reduceIte, Finset.mem_image]
      exact ⟨d, hd, rfl⟩
    · right
      exact ⟨c, d, ⟨⟨hc1, by omega, hc3⟩, hd⟩, rfl⟩
  · rintro (hx | ⟨c, d, ⟨⟨hc1, hc2, hc3⟩, hd⟩, rfl⟩)
    · by_cases hl : lo ∈ issued
      · simp only [hl, ↓reduceIte, Finset.mem_image] at hx
        obtain ⟨d, hd, rfl⟩ := hx
        exact ⟨lo, d, ⟨⟨h, le_refl _, hl⟩, hd⟩, rfl⟩
      · simp [hl] at hx
    · exact ⟨c, d, ⟨⟨hc1, by omega, hc3⟩, hd⟩, rfl⟩

theorem retransmit_spec (codec : Codec.Bytes FrontendAPI.Message)
    (node : FrontendImplementation.Node)
    (sys : NodeRuntime.Procedures TxBuf LazySignature) (env : TxBuf)
    (cnt : FrontendAPI.Counter) (budget : Nat) {ρ : NodeID → Option NodeID}
    (h : NetSys ρ sys) :
    FrontendImplementation.retransmit codec node sys env cnt budget =
      env ∪ routed ρ (ownTxs codec node.live node.params.id node.params.replicas
        cnt (cnt + budget)) := by
  induction budget generalizing env cnt with
  | zero =>
    rw [FrontendImplementation.retransmit,
      ownTxs_empty codec node.live node.params.id node.params.replicas cnt
        (cnt + 0) (by simp)]
    simp
  | succ b ih =>
    rw [FrontendImplementation.retransmit]
    simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
    rw [ih, transmitOwn_spec codec node sys env cnt h,
      ownTxs_split codec node.live node.params.id node.params.replicas cnt
        (cnt + (b + 1)) (by simp), routed_union]
    rw [show cnt + 1 + b = cnt + (b + 1) by simp only [Nat.add_assoc,
                                             Nat.add_comm 1 b],
      Finset.union_assoc]

def submitFinal (node : FrontendImplementation.Node)
    (expected : FrontendAPI.Counter)
    (budget : Nat) : FrontendAPI.Counter :=
  let top0 := if node.nextCounter < expected + node.params.allotment then node.nextCounter
    else expected + node.params.allotment
  let top := if top0 < node.submitted + budget then top0 else node.submitted +
                                                               budget
  if node.submitted < top then top else node.submitted

theorem transmitOwnTo_spec (codec : Codec.Bytes FrontendAPI.Message)
    (node : FrontendImplementation.Node)
    (sys : NodeRuntime.Procedures TxBuf LazySignature)
    (env : TxBuf) (cnt : FrontendAPI.Counter) (d : NodeID)
    {ρ : NodeID → Option NodeID} (h : NetSys ρ sys) :
    FrontendImplementation.transmitOwnTo codec node sys env cnt d =
      env ∪ routed ρ (ownTxAtTo codec node.live node.params.id cnt d) := by
  unfold FrontendImplementation.transmitOwnTo ownTxAtTo
  by_cases hc : cnt ∈ node.live
  · simp only [hc, ↓reduceDIte, ↓reduceIte]
    rw [h.2, h.1]
    congr 3
    simp only [ownTx, reqMsg, reqMsgP, reqRaw, reqRawP, issuedAt,
      hc, ↓reduceIte, Dafny.Map.get_eq_get!]
  · simp [hc]

theorem ownTxsTo_empty (codec : Codec.Bytes FrontendAPI.Message)
    (issued : Dafny.Map FrontendAPI.Counter Runtime.Message)
    (id : NodeID) (lo : Nat) (hi : Nat) (d : NodeID) (h : hi ≤ lo) :
    ownTxsTo codec issued id lo hi d = ∅ := by
  unfold ownTxsTo
  ext tx
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range,
    Finset.notMem_empty, iff_false, not_exists, not_and]
  intro c hc
  omega

theorem ownTxsTo_split (codec : Codec.Bytes FrontendAPI.Message)
    (issued : Dafny.Map FrontendAPI.Counter Runtime.Message)
    (id : NodeID) (lo : Nat) (hi : Nat) (d : NodeID) (h : lo < hi) :
    ownTxsTo codec issued id lo hi d =
      ownTxAtTo codec issued id lo d ∪ ownTxsTo codec issued id (lo + 1) hi d := by
  ext tx
  simp only [ownTxsTo, ownTxAtTo, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨c, ⟨hc1, hc2, hc3⟩, rfl⟩
    by_cases hcl : c = lo
    · subst hcl
      left
      simp [hc3]
    · right
      exact ⟨c, ⟨hc1, Nat.lt_of_le_of_ne hc2 (Ne.symm hcl), hc3⟩, rfl⟩
  · rintro (hx | ⟨c, ⟨hc1, hc2, hc3⟩, rfl⟩)
    · by_cases hl : lo ∈ issued
      · simp only [hl, ↓reduceIte, Finset.mem_singleton] at hx
        subst hx
        exact ⟨lo, ⟨h, le_refl _, hl⟩, rfl⟩
      · simp [hl] at hx
    · exact ⟨c, ⟨hc1, by omega, hc3⟩, rfl⟩

theorem submit_spec (codec : Codec.Bytes FrontendAPI.Message)
    (node : FrontendImplementation.Node)
    (sys : NodeRuntime.Procedures TxBuf LazySignature) (env : TxBuf)
    (expected : FrontendAPI.Counter) (budget : Nat) (p : NodeID)
    {ρ : NodeID → Option NodeID} (h : NetSys ρ sys) :
    (FrontendImplementation.submit codec node sys env expected budget p).1 =
      { node with submitted := submitFinal node expected budget } ∧
    (FrontendImplementation.submit codec node sys env expected budget p).2 =
      env ∪ routed ρ (ownTxsTo codec node.live node.params.id
        node.submitted (submitFinal node expected budget) p) := by
  induction budget generalizing node env with
  | zero =>
    rw [FrontendImplementation.submit]
    have hf : submitFinal node expected 0 = node.submitted := by
      simp only [submitFinal]; split_ifs <;>
        (unfold FrontendImplementation.Counter FrontendAPI.Counter
          Counter at *; omega)
    simp [hf, ownTxsTo_empty codec node.live node.params.id
      node.submitted node.submitted p (le_refl _)]
  | succ b ih =>
    rw [FrontendImplementation.submit]
    by_cases hc : b + 1 = 0 ∨ node.submitted ≥ node.nextCounter ∨
        node.submitted ≥ expected + node.params.allotment
    · have hf : submitFinal node expected (b + 1) = node.submitted := by
        simp only [submitFinal]; split_ifs <;>
          (unfold FrontendImplementation.Counter FrontendAPI.Counter
            Counter at *; omega)
      simp only [hc, ↓reduceDIte, hf]
      simp [ownTxsTo_empty codec node.live node.params.id
        node.submitted node.submitted p (le_refl _)]
    · simp only [hc, ↓reduceDIte, Nat.add_sub_cancel]
      have ih' := ih { node with submitted := node.submitted + 1 }
        (FrontendImplementation.transmitOwnTo codec node sys env
            node.submitted p)
      have hf :
          submitFinal { node with submitted := node.submitted + 1 } expected b =
          submitFinal node expected (b + 1) := by
        simp only [submitFinal]; split_ifs <;>
          (unfold FrontendImplementation.Counter FrontendAPI.Counter
            Counter at *; omega)
      have hlt : node.submitted < submitFinal node expected (b + 1) := by
        simp only [submitFinal]; split_ifs <;>
          (unfold FrontendImplementation.Counter FrontendAPI.Counter
            Counter at *; omega)
      simp only [hf] at ih'
      refine ⟨by rw [ih'.1], ?_⟩
      rw [ih'.2, transmitOwnTo_spec codec node sys env node.submitted p h,
        ownTxsTo_split codec node.live node.params.id
          node.submitted _ p hlt, routed_union,
        Finset.union_assoc]

def repRaw (codec : Codec.Bytes FrontendAPI.Message) (ep : Nat)
    (kr : Key × Runtime.Message) : Runtime.Message :=
  codec.enc (.rawReply kr.1.1 kr.1.2 ep kr.2)

def replyTx (codec : Codec.Bytes FrontendAPI.Message) (self : NodeID)
    (ep : Nat) (kr : Key × Runtime.Message) : Tx :=
  { dest := kr.1.1, msg := codec.enc (.reply self (repRaw codec ep kr)),
    sigs := [repRaw codec ep kr] }

def replyTxs (codec : Codec.Bytes FrontendAPI.Message) (self : NodeID)
    (ep : Nat) (rs : List (Key × Runtime.Message)) : TxBuf :=
  (rs.map (replyTx codec self ep)).toFinset

theorem mem_replyTxs (codec : Codec.Bytes FrontendAPI.Message)
    (self : NodeID) (ep : Nat) (rs : List (Key × Runtime.Message)) (tx : Tx) :
    tx ∈ replyTxs codec self ep rs ↔ ∃ kr ∈ rs, tx = replyTx codec self ep kr := by
  simp only [replyTxs, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨kr, h, rfl⟩; exact ⟨kr, h, rfl⟩
  · rintro ⟨kr, h, rfl⟩; exact ⟨kr, h, rfl⟩

theorem replyOne_spec (codec : Codec.Bytes FrontendAPI.Message)
    (self : NodeID) (ep : Nat) (sys : NodeRuntime.Procedures TxBuf LazySignature)
    (env : TxBuf) (kr : Key × Runtime.Message) {ρ : NodeID → Option NodeID}
    (h : NetSys ρ sys) :
    FrontendImplementation.replyOne codec self ep sys env kr =
      env ∪ routed ρ {replyTx codec self ep kr} := by
  unfold FrontendImplementation.replyOne
  rw [h.2, h.1]
  rfl

theorem replyAll_spec (codec : Codec.Bytes FrontendAPI.Message)
    (self : NodeID) (ep : Nat) (sys : NodeRuntime.Procedures TxBuf LazySignature)
    (env : TxBuf) (rs : List (Key × Runtime.Message))
    {ρ : NodeID → Option NodeID} (h : NetSys ρ sys) :
    FrontendImplementation.replyAll codec self ep sys env rs =
      env ∪ routed ρ (replyTxs codec self ep rs) := by
  induction rs generalizing env with
  | nil => simp [FrontendImplementation.replyAll, replyTxs]
  | cons kr rs ih =>
    show FrontendImplementation.replyAll codec self ep sys
      (FrontendImplementation.replyOne codec self ep sys env kr) rs = _
    rw [ih, replyOne_spec codec self ep sys env kr h, Finset.union_assoc,
      ← routed_union]
    congr 2
    ext tx
    simp [replyTxs]

def replyBuf (codec : Codec.Bytes FrontendAPI.Message)
    (node0 : FrontendImplementation.Node)
    (rt : NodeRuntime.Input TxBuf FrontendAPI.Context LazySignature) : TxBuf :=
  if FrontendImplementation.skipsReplies node0 rt = true then ∅ else
    replyTxs codec node0.params.id (rt.ctx.epoch ()) (rt.ctx.results ()) ∪
      match FrontendImplementation.rereply codec node0.params.size
          rt.sys.verify node0.kept rt.evt with
      | some kr => {replyTx codec node0.params.id (rt.ctx.epoch ()) kr}
      | none => ∅

theorem replyEnv_spec (codec : Codec.Bytes FrontendAPI.Message)
    (node0 : FrontendImplementation.Node)
    (rt : NodeRuntime.Input TxBuf FrontendAPI.Context LazySignature)
    (env : TxBuf) {ρ : NodeID → Option NodeID} (h : NetSys ρ rt.sys) :
    FrontendImplementation.replyEnv codec node0 rt env =
      env ∪ routed ρ (replyBuf codec node0 rt) := by
  unfold FrontendImplementation.replyEnv replyBuf
  split
  · simp
  · rw [replyAll_spec codec _ _ rt.sys env _ h]
    split
    · next kr hkr =>
      rw [replyOne_spec codec _ _ rt.sys _ kr h, Finset.union_assoc,
        ← routed_union, hkr]
    · next hkr => rw [hkr]; simp

def TxEncodingValid {M : Type} (codec : Codec.Bytes M) (txs : TxBuf) : Prop :=
  ∀ tx ∈ txs, ProofBuilder.ValidEncoding codec tx.msg ∧
    ∀ i : Nat, ∀ h : i < tx.sigs.length, ProofBuilder.ValidEncoding codec tx.sigs[i]

section Sim
open FrontendImplementation

variable {E1 E2 L : Type}

structure SysSim (f : E1 → E2) (s1 : NodeRuntime.Procedures E1 L)
    (s2 : NodeRuntime.Procedures E2 L) : Prop where
  sign : s2.sign = s1.sign
  verify : s2.verify = s1.verify
  clock : s2.clock = s1.clock
  transmit : ∀ e d m sg, s2.transmit (f e) d m sg = f (s1.transmit e d m sg)

variable {f : E1 → E2} {s1 : NodeRuntime.Procedures E1 L}
  {s2 : NodeRuntime.Procedures E2 L}

theorem transmitTo_sim (h : SysSim f s1 s2) (e : E1) (m : Runtime.Message)
    (sg : List L) (ds : List NodeID) :
    RuntimeLibrary.transmitTo s2.transmit (f e) m sg ds =
      f (RuntimeLibrary.transmitTo s1.transmit e m sg ds) := by
  induction ds generalizing e with
  | nil => rfl
  | cons d ds ih => simp only [RuntimeLibrary.transmitTo, h.transmit, ih]

theorem transmitOwn_sim (h : SysSim f s1 s2) (codec : Codec.Bytes FrontendAPI.Message)
    (node : Node) (e : E1) (cnt : FrontendImplementation.Counter) :
    transmitOwn codec node s2 (f e) cnt = f (transmitOwn codec node s1 e cnt) := by
  unfold transmitOwn
  split
  · simp only [h.sign, transmitTo_sim h]
  · rfl

theorem transmitOwnTo_sim (h : SysSim f s1 s2) (codec : Codec.Bytes FrontendAPI.Message)
    (node : Node) (e : E1) (cnt : FrontendImplementation.Counter) (d : NodeID) :
    transmitOwnTo codec node s2 (f e) cnt d =
      f (transmitOwnTo codec node s1 e cnt d) := by
  unfold transmitOwnTo
  split
  · simp only [h.sign, h.transmit]
  · rfl

theorem submit_sim (h : SysSim f s1 s2) (codec : Codec.Bytes FrontendAPI.Message)
    (node : Node) (e : E1) (expected : FrontendImplementation.Counter) (budget : Nat)
    (p : NodeID) :
    submit codec node s2 (f e) expected budget p =
      Prod.map id f (submit codec node s1 e expected budget p) := by
  induction budget generalizing node e with
  | zero =>
    rw [submit.eq_1 codec node s2, submit.eq_1 codec node s1]; simp
  | succ b ih =>
    rw [submit.eq_1 codec node s2, submit.eq_1 codec node s1]
    split
    · rfl
    · simp only [transmitOwnTo_sim h, Nat.add_sub_cancel]
      exact ih _ _

theorem retransmit_sim (h : SysSim f s1 s2) (codec : Codec.Bytes FrontendAPI.Message)
    (node : Node) (e : E1) (cnt : FrontendImplementation.Counter) (budget : Nat) :
    retransmit codec node s2 (f e) cnt budget =
      f (retransmit codec node s1 e cnt budget) := by
  induction budget generalizing cnt e with
  | zero =>
    rw [retransmit.eq_1 codec node s2, retransmit.eq_1 codec node s1]; simp
  | succ b ih =>
    rw [retransmit.eq_1 codec node s2, retransmit.eq_1 codec node s1]
    simp only [Nat.add_one_ne_zero, ↓reduceDIte, transmitOwn_sim h,
      Nat.add_sub_cancel]
    exact ih _ _

theorem replyOne_sim (h : SysSim f s1 s2) (codec : Codec.Bytes FrontendAPI.Message)
    (self : NodeID) (ep : Nat) (e : E1) (kr : FrontendAPI.Key × Runtime.Message) :
    replyOne codec self ep s2 (f e) kr = f (replyOne codec self ep s1 e kr) := by
  unfold replyOne
  rw [h.sign, h.transmit]

theorem replyAll_sim (h : SysSim f s1 s2) (codec : Codec.Bytes FrontendAPI.Message)
    (self : NodeID) (ep : Nat) (e : E1)
    (rs : List (FrontendAPI.Key × Runtime.Message)) :
    replyAll codec self ep s2 (f e) rs = f (replyAll codec self ep s1 e rs) := by
  induction rs generalizing e with
  | nil => rfl
  | cons kr rs ih =>
    show replyAll codec self ep s2 (replyOne codec self ep s2 (f e) kr) rs =
      f (replyAll codec self ep s1 (replyOne codec self ep s1 e kr) rs)
    rw [replyOne_sim h, ih]

structure InSim (f : E1 → E2)
    (r1 : NodeRuntime.Input E1 FrontendAPI.Context L)
    (r2 : NodeRuntime.Input E2 FrontendAPI.Context L) : Prop where
  sys : SysSim f r1.sys r2.sys
  env : r2.env = f r1.env
  ctx : r2.ctx = r1.ctx
  evt : r2.evt = r1.evt

variable {r1 : NodeRuntime.Input E1 FrontendAPI.Context L}
  {r2 : NodeRuntime.Input E2 FrontendAPI.Context L}

theorem ite_sim {α β : Type} (g : α → β) (c : Prop) [Decidable c] (a b : α) :
    (if c then g a else g b) = g (if c then a else b) := by
  split <;> rfl

theorem ownStep_sim (h : InSim f r1 r2) (codec : Codec.Bytes FrontendAPI.Message)
    (node : Node) (e : FrontendImplementation.Counter) :
    ownStep codec node r2 e = Prod.map id f (ownStep codec node r1 e) := by
  unfold ownStep
  rw [h.evt]
  split
  · simp only [h.env, retransmit_sim h.sys]
    by_cases hi : idle node = true
    · simp only [hi, ↓reduceIte, Prod.map_apply, id_eq]
    · simp only [hi, Bool.false_eq_true, ↓reduceIte, Prod.map_apply, id_eq,
        ite_sim f]
  · simp only [h.ctx, h.env, h.sys.clock, submit_sim h.sys, Prod.map_fst,
      Prod.map_snd, id_eq]
    split <;> (try split) <;> simp only [Prod.map_apply, id_eq]

theorem skipsReplies_sim (h : InSim f r1 r2) (node0 : Node) :
    skipsReplies node0 r2 = skipsReplies node0 r1 := by
  unfold skipsReplies
  rw [h.evt]

theorem collectEvt_sim (h : InSim f r1 r2) (codec : Codec.Bytes FrontendAPI.Message)
    (node0 : Node) :
    collectEvt codec node0 r2 = collectEvt codec node0 r1 := by
  unfold collectEvt readReplyEvt
  rw [h.evt, h.sys.verify]

theorem notifiedOf_sim (h : InSim f r1 r2) (node0 : Node)
    (col : FrontendImplementation.Counter × FrontendAPI.Replies × List (FrontendImplementation.Counter × Runtime.Message)) :
    notifiedOf node0 r2 col = notifiedOf node0 r1 col := by
  unfold notifiedOf
  rw [skipsReplies_sim h]

theorem replyNodeCol_sim (h : InSim f r1 r2) (node0 node1 : Node)
    (col : FrontendImplementation.Counter × FrontendAPI.Replies × List (FrontendImplementation.Counter × Runtime.Message))
    (vw : Dafny.Map NodeID Nat × Nat) :
    replyNodeCol node0 node1 r2 col vw = replyNodeCol node0 node1 r1 col vw := by
  unfold replyNodeCol
  rw [skipsReplies_sim h, h.ctx]

theorem viewEvt_sim (h : InSim f r1 r2) (codec : Codec.Bytes FrontendAPI.Message)
    (node0 : Node) :
    viewEvt codec node0 r2 = viewEvt codec node0 r1 := by
  unfold viewEvt trackView readReplyRel
  rw [h.evt, h.sys.verify]

theorem replyNode_sim (h : InSim f r1 r2) (codec : Codec.Bytes FrontendAPI.Message)
    (node0 node1 : Node) :
    replyNode codec node0 node1 r2 = replyNode codec node0 node1 r1 := by
  unfold replyNode
  rw [collectEvt_sim h, viewEvt_sim h, replyNodeCol_sim h]

theorem replyEnv_sim (h : InSim f r1 r2) (codec : Codec.Bytes FrontendAPI.Message)
    (node0 : Node) (e : E1) :
    replyEnv codec node0 r2 (f e) = f (replyEnv codec node0 r1 e) := by
  unfold replyEnv
  rw [skipsReplies_sim h, h.evt, h.ctx, h.sys.verify]
  by_cases hs : skipsReplies node0 r1 = true
  · simp only [hs, ↓reduceIte]
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]
    rw [replyAll_sim h.sys]
    split
    · rw [replyOne_sim h.sys]
    · rfl

theorem handleHelper_sim (h : InSim f r1 r2) (codec : Codec.Bytes FrontendAPI.Message)
    (node : Node) :
    handleHelper codec node r2 = Prod.map id f (handleHelper codec node r1) := by
  rw [handleHelper_eq, handleHelper_eq]
  unfold replyStep
  rw [collectEvt_sim h, notifiedOf_sim h, ownStep_sim h codec node]
  simp only [Prod.map_fst, Prod.map_snd, id_eq, Prod.map_apply,
    replyNode_sim h, replyEnv_sim h]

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
  refine ⟨rfl, rfl, rfl, fun e i m sg => ?_⟩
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
  refine ⟨rfl, rfl, rfl, fun e i m sg => ?_⟩
  rw [hT]
  simp only [idTransmit]
  split
  · next hi =>
    rw [Finset.filter_union, Finset.filter_singleton]
    simp only [hi, ↓reduceIte]
  · rfl

theorem handleHelper_lift (codec : Codec.Bytes FrontendAPI.Message)
    (node : FrontendImplementation.Node) (d : Runtime.Directory.Indexed)
    (s : NodeRuntime.Procedures Buffer LazySignature) (env : Buffer)
    (ctx : FrontendAPI.Context) (evt : Event)
    (hT : ∀ e i m sg, s.transmit e i m sg = EnumeratedNetwork.nodeTransmit d e i m sg) :
    FrontendImplementation.handleHelper codec node
        { sys := s, env := env, ctx := ctx, evt := evt } =
      Prod.map id (fun e => env ∪ lift d e)
        (FrontendImplementation.handleHelper codec node
          { sys := idOf d s, env := ∅, ctx := ctx, evt := evt }) := by
  have := handleHelper_sim (f := fun e => env ∪ lift d e)
    (r1 := { sys := idOf d s, env := ∅, ctx := ctx, evt := evt })
    (r2 := { sys := s, env := env, ctx := ctx, evt := evt })
    ⟨sysSim_lift d env s hT, by simp, rfl, rfl⟩ codec node
  exact this

theorem handleHelper_below (codec : Codec.Bytes FrontendAPI.Message)
    (node : FrontendImplementation.Node) (n : Nat)
    (rt : NodeRuntime.Input TxBuf FrontendAPI.Context LazySignature)
    (hT : rt.sys.transmit = idTransmit n) (hE : rt.env = ∅) :
    ∀ tx ∈ (FrontendImplementation.handleHelper codec node rt).2,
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

end FrontendRemoveNetwork
