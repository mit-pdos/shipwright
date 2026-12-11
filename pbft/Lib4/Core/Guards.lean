import Lib4.Core.Spec
import Framework.HonestNodeProof

open Runtime (NodeID Event Signature)
open ProtocolDefinitions (SeqNum ViewProof)
open Classical

theorem AbstractCore.raise_frame (node : AbstractCore.Node) (c : Option (SeqNum × Runtime.Message)) :
    AbstractCore.raise node c =
      { node with wm := (AbstractCore.raise node c).wm,
                  wmcert := (AbstractCore.raise node c).wmcert } := by
  unfold AbstractCore.raise
  rcases c with _ | ⟨k, cert⟩
  · rfl
  · dsimp only
    split <;> rfl

@[simp] theorem AbstractCore.raise_none (node : AbstractCore.Node) :
    AbstractCore.raise node none = node := rfl

theorem AbstractCore.raise_wm_ge (node : AbstractCore.Node) (c : Option (SeqNum × Runtime.Message)) :
    (AbstractCore.raise node c).wm ≥ node.wm := by
  unfold AbstractCore.raise
  rcases c with _ | ⟨k, cert⟩
  · exact Nat.le_refl _
  · dsimp only
    by_cases h : k > node.wm
    · rw [ite_eq_left h]; exact Nat.le_of_lt h
    · rw [ite_eq_right h]

theorem AbstractCore.raise_wm_some_ge (node : AbstractCore.Node) (k : SeqNum) (cert : Runtime.Message) :
    (AbstractCore.raise node (some (k, cert))).wm ≥ k := by
  unfold AbstractCore.raise
  dsimp only
  by_cases h : k > node.wm
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]; exact Nat.le_of_not_lt h

theorem AbstractCore.raise_wm_eq (node : AbstractCore.Node) (c : Option (SeqNum × Runtime.Message)) :
    ((AbstractCore.raise node c).wm, (AbstractCore.raise node c).wmcert) =
      (match c with
        | some (k, cert) => if k > node.wm then (k, cert) else (node.wm, node.wmcert)
        | none => (node.wm, node.wmcert)) := by
  unfold AbstractCore.raise
  rcases c with _ | ⟨k, cert⟩
  · rfl
  · dsimp only
    split <;> rfl

@[simp] theorem AbstractCore.raise_time (node : AbstractCore.Node) (c : Option (SeqNum × Runtime.Message)) :
    (AbstractCore.raise node c).time = node.time := by
  rw [AbstractCore.raise_frame]

@[simp] theorem AbstractCore.raise_sent (node : AbstractCore.Node) (c : Option (SeqNum × Runtime.Message)) :
    (AbstractCore.raise node c).sent = node.sent := by
  rw [AbstractCore.raise_frame]

@[simp] theorem AbstractCore.raise_held (node : AbstractCore.Node) (c : Option (SeqNum × Runtime.Message)) :
    (AbstractCore.raise node c).held = node.held := by
  rw [AbstractCore.raise_frame]

@[simp] theorem AbstractCore.raise_arrivals (node : AbstractCore.Node) (c : Option (SeqNum × Runtime.Message)) :
    (AbstractCore.raise node c).arrivals = node.arrivals := by
  rw [AbstractCore.raise_frame]

@[simp] theorem AbstractCore.raise_inflight (node : AbstractCore.Node) (c : Option (SeqNum × Runtime.Message)) :
    (AbstractCore.raise node c).inflight = node.inflight := by
  rw [AbstractCore.raise_frame]

@[simp] theorem AbstractCore.raise_load (node : AbstractCore.Node) (c : Option (SeqNum × Runtime.Message)) :
    (AbstractCore.raise node c).load = node.load := by
  rw [AbstractCore.raise_frame]

@[simp] theorem AbstractCore.raise_allocation (node : AbstractCore.Node) (c : Option (SeqNum × Runtime.Message)) :
    (AbstractCore.raise node c).allocation = node.allocation := by
  rw [AbstractCore.raise_frame]

@[simp] theorem AbstractCore.raise_since (node : AbstractCore.Node) (c : Option (SeqNum × Runtime.Message)) :
    (AbstractCore.raise node c).since = node.since := by
  rw [AbstractCore.raise_frame]

@[simp] theorem AbstractCore.raise_proposed (node : AbstractCore.Node) (c : Option (SeqNum × Runtime.Message)) :
    (AbstractCore.raise node c).proposed = node.proposed := by
  rw [AbstractCore.raise_frame]

@[simp] theorem AbstractCore.raise_fetched (node : AbstractCore.Node) (c : Option (SeqNum × Runtime.Message)) :
    (AbstractCore.raise node c).fetched = node.fetched := by
  rw [AbstractCore.raise_frame]

@[simp] theorem AbstractCore.raise_epoch (node : AbstractCore.Node) (c : Option (SeqNum × Runtime.Message)) :
    (AbstractCore.raise node c).epoch = node.epoch := by
  rw [AbstractCore.raise_frame]

@[simp] theorem AbstractCore.raise_ecert (node : AbstractCore.Node) (c : Option (SeqNum × Runtime.Message)) :
    (AbstractCore.raise node c).ecert = node.ecert := by
  rw [AbstractCore.raise_frame]

@[simp] theorem AbstractCore.raise_suspected (node : AbstractCore.Node) (c : Option (SeqNum × Runtime.Message)) :
    (AbstractCore.raise node c).suspected = node.suspected := by
  rw [AbstractCore.raise_frame]

@[simp] theorem AbstractCore.raise_top (node : AbstractCore.Node) (c : Option (SeqNum × Runtime.Message)) :
    (AbstractCore.raise node c).top = node.top := by
  rw [AbstractCore.raise_frame]

@[simp] theorem AbstractCore.raise_slots (node : AbstractCore.Node) (c : Option (SeqNum × Runtime.Message)) :
    (AbstractCore.raise node c).slots = node.slots := by
  rw [AbstractCore.raise_frame]

@[simp] theorem AbstractCore.raise_ledger (node : AbstractCore.Node) (c : Option (SeqNum × Runtime.Message)) :
    (AbstractCore.raise node c).ledger = node.ledger := by
  rw [AbstractCore.raise_frame]

@[simp] theorem AbstractCore.raise_scert (node : AbstractCore.Node) (c : Option (SeqNum × Runtime.Message)) :
    (AbstractCore.raise node c).scert = node.scert := by
  rw [AbstractCore.raise_frame]

@[simp] theorem AbstractCore.raise_sstate (node : AbstractCore.Node) (c : Option (SeqNum × Runtime.Message)) :
    (AbstractCore.raise node c).sstate = node.sstate := by
  rw [AbstractCore.raise_frame]

@[simp] theorem AbstractCore.raise_snaps (node : AbstractCore.Node) (c : Option (SeqNum × Runtime.Message)) :
    (AbstractCore.raise node c).snaps = node.snaps := by
  rw [AbstractCore.raise_frame]

@[simp] theorem AbstractCore.raise_ckvotes (node : AbstractCore.Node) (c : Option (SeqNum × Runtime.Message)) :
    (AbstractCore.raise node c).ckvotes = node.ckvotes := by
  rw [AbstractCore.raise_frame]

@[simp] theorem AbstractCore.raise_answered (node : AbstractCore.Node) (c : Option (SeqNum × Runtime.Message)) :
    (AbstractCore.raise node c).answered = node.answered := by
  rw [AbstractCore.raise_frame]

namespace AbstractCore

variable {Private Message Nonce : Type}

theorem exists2_honestNode_iff (nodes : List (Option Node)) (i j : Nat)
    (P : Node → Node → Prop) :
    (∃ a b, HonestNode nodes i a ∧ HonestNode nodes j b ∧ P a b) ↔
      (i < nodes.length ∧ nodes[i]!.isSome = true) ∧
        (j < nodes.length ∧ nodes[j]!.isSome = true) ∧
        P nodes[i]!.get! nodes[j]!.get! := by
  constructor
  · rintro ⟨a, b, ha, hb, hp⟩
    obtain ⟨hl, hs, e⟩ := honestNode_iff_get!.1 ha
    obtain ⟨hl', hs', e'⟩ := honestNode_iff_get!.1 hb
    subst e e'
    exact ⟨⟨hl, hs⟩, ⟨hl', hs'⟩, hp⟩
  · rintro ⟨g, g', hp⟩
    exact ⟨_, _, honestNode_of_guard' g, honestNode_of_guard' g', hp⟩
where
  honestNode_of_guard' {id : Nat}
      (g : id < nodes.length ∧ nodes[id]!.isSome = true) :
      HonestNode nodes id nodes[id]!.get! :=
    honestNode_iff_get!.2 ⟨g.1, g.2, rfl⟩

theorem get_eq_get! (o : Option Node) (h : o.isSome = true) :
    o.get h = o.get! := by
  cases o <;> simp_all

theorem initNodes_iff (nodes : List (Option Node)) : InitNodes nodes ↔
      ∀ id : Nat, ∀ h : id < nodes.length ∧ nodes[id]!.isSome = true,
        nodes[id]!.get h.2 = initNode := by
  simp only [InitNodes]
  constructor
  · intro h id g
    have := h id _ (honestNode_of_guard g)
    simpa using this
  · intro h id node hn
    have := h id hn.guard
    rw [hn.get hn.guard] at this
    exact this

theorem clocksOk_iff (st : State Private) : ClocksOk st ↔
      ∀ id : NodeID, id < st.nodes.length ∧ st.nodes[id]!.isSome = true →
        ∃ h : id ∈ st.extra.clocks, st.time ≤
          st.extra.clocks.get id h + st.delay := by
  simp only [ClocksOk]
  exact forall_congr' fun id => forall_honest_iff st.nodes id _

theorem agreeing_eq (st : State Private)
    (votes : Dafny.Map NodeID Runtime.Message) (w : NodeID) :
    agreeing st votes w = votes.keys.filter (fun v =>
        v < st.nodes.length ∧ st.nodes[v]!.isSome = true ∧
            votes.get! v = votes.get! w) := by
  unfold agreeing
  congr 1
  ext v
  simp only [honestNode_iff_guard, and_assoc]

theorem ckcheckSecure_iff (pcall : PrivateCall Private) (st : State Private) :
    CkcheckSecure pcall st ↔
      ∀ (num : SeqNum) (cert : Runtime.Message) (state : Runtime.Message),
        pcall.ckcheck st.extra.priv num cert = some state →
        if num = 0 then cert = ByteArray.empty ∧ state = ByteArray.empty
        else ∃ hm : Dafny.IMap.Mem st.extra.ckcast num,
          ∃ h : NodeID, h < st.nodes.length ∧ st.nodes[h]!.isSome = true ∧
            ∃ hh : h ∈ Dafny.IMap.get st.extra.ckcast num hm,
              (Dafny.IMap.get st.extra.ckcast num hm).get h hh = state := by
  unfold CkcheckSecure
  simp only [honestNode_iff_guard, and_assoc]

theorem ckvoteAuthentic_iff (pcall : PrivateCall Private) (st : State Private)
    (node : Node) : CkvoteAuthentic pcall st node ↔
      (∀ (msg : Runtime.Message) (sigs : List Signature),
        (pcall.ckvote st.extra.priv msg sigs).isSome = true →
        let v := (pcall.ckvote st.extra.priv msg sigs).get!
        v.1 < st.nodes.length ∧ st.nodes[v.1]!.isSome = true →
          ∃ hm : Dafny.IMap.Mem st.extra.ckcast v.2.1,
            ∃ hh : v.1 ∈ Dafny.IMap.get st.extra.ckcast v.2.1 hm,
              (Dafny.IMap.get st.extra.ckcast v.2.1 hm).get v.1 hh = v.2.2) ∧
      (∀ (num : SeqNum) (h : NodeID),
        ∀ hn : num ∈ node.ckvotes, ∀ hh : h ∈ node.ckvotes.get num hn,
        h < st.nodes.length ∧ st.nodes[h]!.isSome = true →
          ∃ hm : Dafny.IMap.Mem st.extra.ckcast num,
            ∃ hh' : h ∈ Dafny.IMap.get st.extra.ckcast num hm,
              (Dafny.IMap.get st.extra.ckcast num hm).get h hh' =
                (node.ckvotes.get num hn).get h hh) := by
  unfold CkvoteAuthentic
  simp only [honestNode_iff_guard]

theorem queryValid_eq (pcall : PrivateCall Private)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage) (st : State Private)
    (id : NodeID) (evt : Event) (query : CoreAPI.Query) :
    QueryValid pcall codec st id evt query =
      (if h : id < st.nodes.length ∧ st.nodes[id]!.isSome = true then
        QueryValidHelper pcall codec st id evt query (st.nodes[id]!.get h.2) ∧
        (∀ msg : Runtime.Message, pcall.relay msg = relayOf codec msg) ∧
        (∀ msg : Runtime.Message, pcall.epochcert msg = epochCertOf codec msg) ∧
        (∀ msg : Runtime.Message, pcall.fetch msg = fetchOf codec msg) ∧
        (∀ (msg : Runtime.Message) (sigs : List Signature),
          (pcall.ckvote st.extra.priv msg sigs).isSome = true →
            fetchOf codec msg = none) ∧
        (∀ msg : Runtime.Message, pcall.decision msg = decisionOf codec msg) ∧
        (∀ msg : Runtime.Message, pcall.stablemsg msg = stableOf codec msg)
      else
        True) := by
  unfold QueryValid
  rw [ifHonest_eq_ite_get!]
  by_cases h : id < st.nodes.length ∧ st.nodes[id]!.isSome = true
  · simp only [h, and_self, ↓reduceIte, ↓reduceDIte, get_eq_get! _ h.2]
  · simp only [h, ↓reduceIte, ↓reduceDIte]

theorem proposables_head (node : Node) (expected : CoreAPI.ExpectedQ)
    (i : Nat) :
    (proposables node expected i).head? = firstProposable node expected i := by
  induction h : node.arrivals.length - i generalizing i with
  | zero =>
    rw [proposables, firstProposable]
    simp [show i ≥ node.arrivals.length by omega]
  | succ n ih =>
    rw [proposables, firstProposable]
    have hi : ¬ i ≥ node.arrivals.length := by omega
    simp only [hi, ↓reduceDIte]
    split
    · rfl
    · exact ih (i + 1) (by omega)

end AbstractCore
