import Lib4.CoreReq.RemoveNetwork
import Framework.Std.Lemmas

open Runtime (NodeID Time Event)
open NodeRuntime (Verifier)
open ProtocolDefinitions (SeqNum ValueCertificate Counter)
open EnumeratedNetwork (Cryptosystem LazySignature Buffer)
open Classical

namespace CoreReqRemoveNetwork

theorem decodes (codec : Codec.Bytes Message)
    (msg : Message) (h : Codec.Invertible codec) :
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

theorem below_ge {n d : Nat} (h : n ≤ d) : below n d = none := by
  simp [below, Nat.not_lt.2 h]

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

def gossipTxs (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node) : Finset Tx :=
  allTxs node.params.size (gossipMsg codec node)

noncomputable def relayTxs
    (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node)
    (expected : CoreAPI.ExpectedQ) (i : Nat) :
    Finset Tx :=
  if h : i ≥ node.arrivals.length then
    ∅
  else
    let key := node.arrivals[i]'(by omega)
    let here : Finset Tx :=
      if key ∈ node.held ∧ key.2 = expected key.1 ∧
        relayLeader node ≠ node.params.id ∧
        relayLeader node < node.params.size then
        {({ dest := relayLeader node, msg := relayMsg codec node key, sigs :=
             [] } :
          Tx)}
      else
        ∅
    here ∪ relayTxs codec node expected (i + 1)
termination_by node.arrivals.length - i

noncomputable def timeoutTxs
    (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node) (ctx : CoreReqAPI.Context)
    (time : Time) : Finset Tx :=
  let due := node.sent + node.params.duration < time
  (if due ∧ node.epoch > 0 ∧ node.held.size > 0 then gossipTxs codec node
    else ∅)
  ∪ (if due then relayTxs codec node ctx.expected 0 else ∅)

theorem transmitAll_unsigned (sys : NodeRuntime.Procedures TxBuf LazySignature)
    (env : TxBuf) (msg : Runtime.Message) (size : Nat)
    {ρ : NodeID → Option NodeID} (h : NetSys ρ sys) :
    RuntimeLibrary.transmitAll sys.transmit env msg [] size =
      env ∪ routed ρ (allTxs size msg) := by
  rw [transmitAll_spec ρ _ _ _ _ _ h.2]
  rfl

theorem gossip_spec (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node)
    (sys : NodeRuntime.Procedures TxBuf LazySignature)
    (env : TxBuf) {ρ : NodeID → Option NodeID} (h : NetSys ρ sys) :
    CoreReqImplementation.gossip codec node sys env =
      env ∪ routed ρ (gossipTxs codec node) :=
  transmitAll_unsigned sys env _ _ h

theorem relay_spec (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node)
    (sys : NodeRuntime.Procedures TxBuf LazySignature) (env : TxBuf)
    (expected : CoreAPI.ExpectedQ) (i : Nat)
    {ρ : NodeID → Option NodeID} (h : NetSys ρ sys)
    (hr : ∀ d, node.params.size ≤ d → ρ d = none) :
    CoreReqImplementation.relayHeld codec node sys env expected i =
      env ∪ routed ρ (relayTxs codec node expected i) := by
  induction hn : node.arrivals.length - i using Nat.strong_induction_on
      generalizing i env with
  | _ n ih =>
    rw [CoreReqImplementation.relayHeld, relayTxs]
    by_cases hi : i ≥ node.arrivals.length
    · simp [hi]
    · simp only [hi, ↓reduceDIte]
      rw [ih (n - 1) (by omega) _ (i + 1) (by omega)]
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
        ← KeyMap.mem_iff_contains]
      by_cases hl : relayLeader node < node.params.size
      · have hl' : ProtocolDefinitions.leader node.params.leader0
            node.params.size node.epoch < node.params.size := hl
        simp only [relayLeader, hl', and_true]
        split_ifs with hc1 hc2 hc2
        · rw [h.2, routed_union]
          simp only [relayMsg, Finset.union_assoc]
        · exact absurd (by simpa [and_assoc] using hc1) hc2
        · exact absurd (by simpa [and_assoc] using hc2) hc1
        · simp
      · have hl' : ¬ ProtocolDefinitions.leader node.params.leader0
            node.params.size node.epoch < node.params.size := hl
        have hn : ∀ d m, ¬ d < node.params.size →
            routed ρ {({ dest := d, msg := m, sigs := [] } :
              Tx)} = ∅ := by
          intro d m hd
          simp [routed, hr _ (Nat.le_of_not_lt hd)]
        simp only [relayLeader, hl', and_false, ↓reduceIte, Finset.empty_union]
        split_ifs
        · rw [h.2, hn _ _ hl', Finset.union_empty]
        · rfl

theorem relayTxs_shape (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node)
    (expected : CoreAPI.ExpectedQ) (i : Nat) :
    ∀ tx, tx ∈ relayTxs codec node expected i →
      tx.sigs = [] ∧ ∃ m, tx.msg = codec.enc m := by
  induction hn :
      node.arrivals.length - i using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    intro tx htx
    rw [relayTxs] at htx
    by_cases hi : i ≥ node.arrivals.length
    · simp [hi] at htx
    · simp only [hi, ↓reduceDIte, Finset.mem_union] at htx
      rcases htx with htx | htx
      · split_ifs at htx
        · simp only [Finset.mem_singleton] at htx
          subst htx
          exact ⟨rfl, _, rfl⟩
        · simp at htx
      · exact ih (n - 1) (by omega) (i + 1) (by omega) tx htx

def UnsignedEncoded (codec : Codec.Bytes Message)
    (txs : Finset Tx) : Prop :=
  ∀ tx, tx ∈ txs → tx.sigs = [] ∧ ∃ m, tx.msg = codec.enc m

theorem allTxs_shape (codec : Codec.Bytes Message)
    (size : Nat) (m : Message) :
    UnsignedEncoded codec (allTxs size (codec.enc m)) := by
  intro tx htx
  simp only [allTxs, Dafny.Set.mem_ofFn] at htx
  obtain ⟨d, _, rfl⟩ := htx
  exact ⟨rfl, m, rfl⟩

def TxsOk (codec : Codec.Bytes Message)
    (txs : Finset Tx) : Prop :=
  ∀ tx, tx ∈ txs → (∃ m, tx.msg = codec.enc m) ∧ tx.sigs = []

theorem unsigned_txsOk (codec : Codec.Bytes Message)
    (txs : Finset Tx) (h : UnsignedEncoded codec txs) :
    TxsOk codec txs := by
  intro tx htx
  exact ⟨(h tx htx).2, (h tx htx).1⟩

theorem timeoutTxs_ok (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node) (ctx : CoreReqAPI.Context)
    (time : Time) : TxsOk codec (timeoutTxs codec node ctx time) := by
  intro tx htx
  unfold timeoutTxs at htx
  simp only [Finset.mem_union] at htx
  rcases htx with (h1 | h1)
  · split_ifs at h1
    · exact unsigned_txsOk codec _ (allTxs_shape codec _ _) tx h1
    · simp at h1
  · split_ifs at h1
    · exact unsigned_txsOk codec _
          (relayTxs_shape codec node _ 0) tx h1
    · simp at h1

def TxEncodingValid {M : Type} (codec : Codec.Bytes M) (txs : TxBuf) : Prop :=
  ∀ tx ∈ txs, ProofBuilder.ValidEncoding codec tx.msg ∧
    ∀ i : Nat, ∀ h : i < tx.sigs.length, ProofBuilder.ValidEncoding codec tx.sigs[i]

theorem txsOk_encoded (codec : Codec.Bytes Message)
    (txs : Finset Tx) (h : TxsOk codec txs) :
    TxEncodingValid codec txs := by
  intro tx htx
  obtain ⟨⟨m, hm⟩, hs⟩ := h tx htx
  refine ⟨⟨m, hm.symm⟩, ?_⟩
  intro i hi
  simp [hs] at hi

theorem txsOk_routed (codec : Codec.Bytes Message)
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

theorem relayTxs_below (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node)
    (expected : CoreAPI.ExpectedQ) (i : Nat) :
    DestsBelow node.params.size (relayTxs codec node expected i) := by
  induction hn :
      node.arrivals.length - i using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    intro tx htx
    rw [relayTxs] at htx
    by_cases hi : i ≥ node.arrivals.length
    · simp [hi] at htx
    · simp only [hi, ↓reduceDIte, Finset.mem_union] at htx
      rcases htx with htx | htx
      · split_ifs at htx with hc
        · simp only [Finset.mem_singleton] at htx
          subst htx
          exact hc.2.2.2
        · simp at htx
      · exact ih (n - 1) (by omega) (i + 1) (by omega) tx htx

theorem timeoutTxs_below (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node) (ctx : CoreReqAPI.Context)
    (time : Time) :
    DestsBelow node.params.size (timeoutTxs codec node ctx time) := by
  unfold timeoutTxs
  refine destsBelow_union ?_ ?_ <;>
    refine destsBelow_ite _ (fun _ => ?_) (fun _ => destsBelow_empty _)
  · exact allTxs_below _ _
  · exact relayTxs_below codec node _ 0

theorem routed_timeoutTxs
    (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node) (ctx : CoreReqAPI.Context)
    (time : Time) :
    routed (below node.params.size) (timeoutTxs codec node ctx time) =
      timeoutTxs codec node ctx time :=
  routed_below _ _ (timeoutTxs_below codec node ctx time)

section Sim
open CoreReqImplementation

variable {E1 E2 L : Type}

structure SysSim (f : E1 → E2) (s1 : NodeRuntime.Procedures E1 L)
    (s2 : NodeRuntime.Procedures E2 L) : Prop where
  sign : s2.sign = s1.sign
  clock : s2.clock = s1.clock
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

theorem gossip_sim (h : SysSim f s1 s2) (codec : Codec.Bytes Message)
    (node : Node) (e : E1) :
    gossip codec node s2 (f e) = f (gossip codec node s1 e) := by
  simp only [gossip, transmitAll_sim h]

theorem relayHeld_sim (h : SysSim f s1 s2) (codec : Codec.Bytes Message)
    (node : Node) (e : E1) (expected : CoreAPI.ExpectedQ) (i : Nat) :
    relayHeld codec node s2 (f e) expected i =
      f (relayHeld codec node s1 e expected i) := by
  induction h' : node.arrivals.length - i generalizing i e with
  | zero =>
    rw [relayHeld.eq_1 codec node s2, relayHeld.eq_1 codec node s1]
    simp only [show i ≥ node.arrivals.length by omega, ↓reduceDIte]
  | succ k ih =>
    rw [relayHeld.eq_1 codec node s2, relayHeld.eq_1 codec node s1]
    simp only [show ¬ i ≥ node.arrivals.length by omega, ↓reduceDIte]
    have : (if node.held.contains node.arrivals[i] &&
          node.arrivals[i].2 == expected node.arrivals[i].1 &&
          ProtocolDefinitions.leader node.params.leader0 node.params.size
            node.epoch != node.params.id then
        s2.transmit (f e) (ProtocolDefinitions.leader node.params.leader0
            node.params.size node.epoch)
          (codec.enc (.relay (node.held.get! node.arrivals[i]).2)) []
        else f e) = f (if node.held.contains node.arrivals[i] &&
          node.arrivals[i].2 == expected node.arrivals[i].1 &&
          ProtocolDefinitions.leader node.params.leader0 node.params.size
            node.epoch != node.params.id then
        s1.transmit e (ProtocolDefinitions.leader node.params.leader0
            node.params.size node.epoch)
          (codec.enc (.relay (node.held.get! node.arrivals[i]).2)) []
        else e) := by
      split <;> simp [h.transmit]
    rw [this]
    exact ih _ _ (by omega)

structure InSim (f : E1 → E2)
    (r1 : NodeRuntime.Input E1 CoreReqAPI.Context L)
    (r2 : NodeRuntime.Input E2 CoreReqAPI.Context L) : Prop where
  sys : SysSim f r1.sys r2.sys
  env : r2.env = f r1.env
  ctx : r2.ctx = r1.ctx
  evt : r2.evt = r1.evt

variable {r1 : NodeRuntime.Input E1 CoreReqAPI.Context L}
  {r2 : NodeRuntime.Input E2 CoreReqAPI.Context L}

theorem admit_sim (h : InSim f r1 r2) (codec : Codec.Bytes Message)
    (node : Node) : admit_ codec node r2 = admit_ codec node r1 := by
  simp only [admit_, h.sys.clock, h.ctx, h.evt]

theorem learn_sim (h : InSim f r1 r2) (codec : Codec.Bytes Message)
    (node : Node) (now : Time) : learn codec node r2 now = learn codec node r1 now := by
  simp only [learn, h.ctx, h.evt]

theorem ite_sim {α β : Type} (g : α → β) (c : Prop) [Decidable c] (a b : α) :
    (if c then g a else g b) = g (if c then a else b) := by
  split <;> rfl

theorem handleHelper_sim (h : InSim f r1 r2) (codec : Codec.Bytes Message)
    (node : Node) :
    handleHelper codec node r2 = Prod.map id f (handleHelper codec node r1) := by
  unfold handleHelper
  rw [h.evt]
  split
  · simp (maxSteps := 4000000) only [h.ctx, h.env]
    by_cases hi : (!node.awake || idle node (r1.ctx.peerQuiet ())
        (r1.ctx.peerInitial ()) (r1.ctx.behind)) = true
    · simp only [hi, ↓reduceIte, Prod.map_apply, id_eq]
    · simp only [hi, Bool.false_eq_true, ↓reduceIte, Prod.map_apply, id_eq,
        Prod.mk.injEq, true_and]
      simp only [ite_sim f, gossip_sim h.sys, relayHeld_sim h.sys]
  · simp (maxSteps := 4000000) only [h.ctx, h.env, h.sys.clock,
      admit_sim h, learn_sim h, Prod.map_apply, id_eq, gossip_sim h.sys, ite_sim f]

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
  refine ⟨rfl, rfl, fun e i m sg => ?_⟩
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
  refine ⟨rfl, rfl, fun e i m sg => ?_⟩
  rw [hT]
  simp only [idTransmit]
  split
  · next hi =>
    rw [Finset.filter_union, Finset.filter_singleton]
    simp only [hi, ↓reduceIte]
  · rfl

theorem handleHelper_lift (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node) (d : Runtime.Directory.Indexed)
    (s : NodeRuntime.Procedures Buffer LazySignature) (env : Buffer)
    (ctx : CoreReqAPI.Context) (evt : Event)
    (hT : ∀ e i m sg, s.transmit e i m sg = EnumeratedNetwork.nodeTransmit d e i m sg) :
    CoreReqImplementation.handleHelper codec node
        { sys := s, env := env, ctx := ctx, evt := evt } =
      Prod.map id (fun e => env ∪ lift d e)
        (CoreReqImplementation.handleHelper codec node
          { sys := idOf d s, env := ∅, ctx := ctx, evt := evt }) := by
  have := handleHelper_sim (f := fun e => env ∪ lift d e)
    (r1 := { sys := idOf d s, env := ∅, ctx := ctx, evt := evt })
    (r2 := { sys := s, env := env, ctx := ctx, evt := evt })
    ⟨sysSim_lift d env s hT, by simp, rfl, rfl⟩ codec node
  exact this

theorem handleHelper_below (codec : Codec.Bytes Message)
    (node : CoreReqImplementation.Node) (n : Nat)
    (rt : NodeRuntime.Input TxBuf CoreReqAPI.Context LazySignature)
    (hT : rt.sys.transmit = idTransmit n) (hE : rt.env = ∅) :
    ∀ tx ∈ (CoreReqImplementation.handleHelper codec node rt).2,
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

end CoreReqRemoveNetwork
