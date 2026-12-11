import Lib4.Core.Window.LeafParts
import Framework.Std.Lemmas

open Runtime (NodeID Time Event)
open ProtocolDefinitions (SeqNum ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical

theorem AbstractCoreReq.raise_frame (node : AbstractCoreReq.Node) (c : Option (SeqNum × Runtime.Message)) :
    AbstractCoreReq.raise node c =
      { node with wm := (AbstractCoreReq.raise node c).wm,
                  wmcert := (AbstractCoreReq.raise node c).wmcert } := by
  unfold AbstractCoreReq.raise
  rcases c with _ | ⟨k, cert⟩
  · rfl
  · dsimp only
    split <;> rfl

@[simp] theorem AbstractCoreReq.raise_none (node : AbstractCoreReq.Node) :
    AbstractCoreReq.raise node none = node := rfl

theorem AbstractCoreReq.raise_wm_ge (node : AbstractCoreReq.Node) (c : Option (SeqNum × Runtime.Message)) :
    (AbstractCoreReq.raise node c).wm ≥ node.wm := by
  unfold AbstractCoreReq.raise
  rcases c with _ | ⟨k, cert⟩
  · exact Nat.le_refl _
  · dsimp only
    by_cases h : k > node.wm
    · rw [ite_eq_left h]; exact Nat.le_of_lt h
    · rw [ite_eq_right h]

theorem AbstractCoreReq.raise_wm_some_ge (node : AbstractCoreReq.Node) (k : SeqNum) (cert : Runtime.Message) :
    (AbstractCoreReq.raise node (some (k, cert))).wm ≥ k := by
  unfold AbstractCoreReq.raise
  dsimp only
  by_cases h : k > node.wm
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]; exact Nat.le_of_not_lt h

theorem AbstractCoreReq.raise_wm_eq (node : AbstractCoreReq.Node) (c : Option (SeqNum × Runtime.Message)) :
    ((AbstractCoreReq.raise node c).wm, (AbstractCoreReq.raise node c).wmcert) =
      (match c with
        | some (k, cert) => if k > node.wm then (k, cert) else (node.wm, node.wmcert)
        | none => (node.wm, node.wmcert)) := by
  unfold AbstractCoreReq.raise
  rcases c with _ | ⟨k, cert⟩
  · rfl
  · dsimp only
    split <;> rfl

@[simp] theorem AbstractCoreReq.raise_time (node : AbstractCoreReq.Node) (c : Option (SeqNum × Runtime.Message)) :
    (AbstractCoreReq.raise node c).time = node.time := by
  rw [AbstractCoreReq.raise_frame]

@[simp] theorem AbstractCoreReq.raise_sent (node : AbstractCoreReq.Node) (c : Option (SeqNum × Runtime.Message)) :
    (AbstractCoreReq.raise node c).sent = node.sent := by
  rw [AbstractCoreReq.raise_frame]

@[simp] theorem AbstractCoreReq.raise_held (node : AbstractCoreReq.Node) (c : Option (SeqNum × Runtime.Message)) :
    (AbstractCoreReq.raise node c).held = node.held := by
  rw [AbstractCoreReq.raise_frame]

@[simp] theorem AbstractCoreReq.raise_arrivals (node : AbstractCoreReq.Node) (c : Option (SeqNum × Runtime.Message)) :
    (AbstractCoreReq.raise node c).arrivals = node.arrivals := by
  rw [AbstractCoreReq.raise_frame]

@[simp] theorem AbstractCoreReq.raise_inflight (node : AbstractCoreReq.Node) (c : Option (SeqNum × Runtime.Message)) :
    (AbstractCoreReq.raise node c).inflight = node.inflight := by
  rw [AbstractCoreReq.raise_frame]

@[simp] theorem AbstractCoreReq.raise_load (node : AbstractCoreReq.Node) (c : Option (SeqNum × Runtime.Message)) :
    (AbstractCoreReq.raise node c).load = node.load := by
  rw [AbstractCoreReq.raise_frame]

@[simp] theorem AbstractCoreReq.raise_allocation (node : AbstractCoreReq.Node) (c : Option (SeqNum × Runtime.Message)) :
    (AbstractCoreReq.raise node c).allocation = node.allocation := by
  rw [AbstractCoreReq.raise_frame]

@[simp] theorem AbstractCoreReq.raise_since (node : AbstractCoreReq.Node) (c : Option (SeqNum × Runtime.Message)) :
    (AbstractCoreReq.raise node c).since = node.since := by
  rw [AbstractCoreReq.raise_frame]

@[simp] theorem AbstractCoreReq.raise_proposed (node : AbstractCoreReq.Node) (c : Option (SeqNum × Runtime.Message)) :
    (AbstractCoreReq.raise node c).proposed = node.proposed := by
  rw [AbstractCoreReq.raise_frame]

@[simp] theorem AbstractCoreReq.raise_epoch (node : AbstractCoreReq.Node) (c : Option (SeqNum × Runtime.Message)) :
    (AbstractCoreReq.raise node c).epoch = node.epoch := by
  rw [AbstractCoreReq.raise_frame]

@[simp] theorem AbstractCoreReq.raise_ecert (node : AbstractCoreReq.Node) (c : Option (SeqNum × Runtime.Message)) :
    (AbstractCoreReq.raise node c).ecert = node.ecert := by
  rw [AbstractCoreReq.raise_frame]

@[simp] theorem AbstractCoreReq.raise_suspected (node : AbstractCoreReq.Node) (c : Option (SeqNum × Runtime.Message)) :
    (AbstractCoreReq.raise node c).suspected = node.suspected := by
  rw [AbstractCoreReq.raise_frame]

@[simp] theorem AbstractCoreReq.raise_top (node : AbstractCoreReq.Node) (c : Option (SeqNum × Runtime.Message)) :
    (AbstractCoreReq.raise node c).top = node.top := by
  rw [AbstractCoreReq.raise_frame]

@[simp] theorem AbstractCoreReq.raise_slots (node : AbstractCoreReq.Node) (c : Option (SeqNum × Runtime.Message)) :
    (AbstractCoreReq.raise node c).slots = node.slots := by
  rw [AbstractCoreReq.raise_frame]

@[simp] theorem AbstractCoreReq.raise_awake (node : AbstractCoreReq.Node) (c : Option (SeqNum × Runtime.Message)) :
    (AbstractCoreReq.raise node c).awake = node.awake := by
  rw [AbstractCoreReq.raise_frame]

namespace LeafStep

def dueBoundOf (clocks : Dafny.Map NodeID Time)
    (src : NodeID) (sent duration delay : Time) : Nat :=
  let c := if src ∈ clocks then clocks.get! src else 0
  let b := sent + duration
  (if c > b then c else b) + delay

theorem ite_false_c {α : Type} {c : Prop} {_ : Decidable c}
    (h : ¬ c) (a b : α) : (if c then a else b) = b := by
  simp [h]

theorem ite_true_c {α : Type} {c : Prop} {_ : Decidable c} (h : c) (a b : α) :
    (if c then a else b) = a := by
  simp [h]

theorem boundary_above (exec period : SeqNum)
    (budget : Nat) : ExecutionLedger.boundary exec period budget > exec := by
  unfold ExecutionLedger.boundary
  split
  · unfold SeqNum at *; omega
  · have := Nat.mod_lt exec (Nat.pos_of_ne_zero ‹_›)
    unfold SeqNum at *; omega

theorem gd_ite_t {α : Type} {c : Prop} [Decidable c] (a b : α) (h : c) :
    (if c then a else b) = a := by simp [h]

theorem gd_ite_f {α : Type} {c : Prop} [Decidable c] (a b : α) (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

theorem boundary_mod (lo p : Nat) (h1 : p > 0 ∧ lo % p = 0) :
    (lo + p) % p = 0 := by
  rw [Nat.add_mod_right]; exact h1.2

theorem execute_shape (wf : Runtime.Message → Bool) (size : Nat)
    (xn : ExecutionLedger.Ledger) (budget : Nat) (stop : SeqNum) :
    let xn' := (ExecutionLedger.execute wf size xn budget stop).1
    xn'.log = xn.log ∧ xn'.hi = xn.hi ∧ xn'.low = xn.low := by
  induction budget generalizing xn with
  | zero => rw [ExecutionLedger.execute]; simp
  | succ b ih =>
    rw [ExecutionLedger.execute]
    split
    · exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨a, c, d⟩ := ih (ExecutionLedger.executeOne wf size xn).1
      simp only [Nat.add_sub_cancel] at a c d ⊢
      have e := ExecutionLedger.executeOne_fields wf size xn
      exact ⟨a.trans e.1, c.trans e.2.2.2.1, d.trans e.2.2.2.2⟩

theorem step_low (wf : Runtime.Message → Bool) (size : Nat) (period : SeqNum)
    (xn : ExecutionLedger.Ledger) (d : ExecutionLedger.Decision) (run : Bool) :
    (ExecutionLedger.step wf size period xn d run).1.low = xn.low := by
  unfold ExecutionLedger.step
  have hR : (ExecutionLedger.record xn d).low = xn.low := by
    unfold ExecutionLedger.record; split <;> rfl
  split
  · simp only [ExecutionLedger.run]
    rw [(execute_shape _ _ _ _ _).2.2, hR]
  · exact hR

theorem kept_core (prev n : Option Nat) (c : Prop)
    [Decidable c] (t : Nat)
    (hn : n = if c then some (CoreAPI.rearm prev t) else prev) :
    (prev.isSome = true → n.isSome = true ∧ n.get! ≤ prev.get!) ∧
    (n.isSome = true ∧ ¬ prev.isSome = true → n.get! = t) ∧
    (c → n.isSome = true ∧ n.get! ≤ t) := by
  subst hn
  unfold CoreAPI.rearm
  cases prev with
  | none => by_cases hc : c <;> simp [hc]
  | some v =>
    by_cases hc : c
    · by_cases hv : v < t
      · simp [hc, hv]; omega
      · simp [hc, hv]; omega
    · simp [hc]

theorem of_pred_get {K V : Type} [Inhabited V]
    (f : K → Option V) (k : K) :
    Dafny.IMap.ofPred (fun k => (f k).isSome = true) (fun k => (f k).get!) k =
      f k := by
  simp only [Dafny.IMap.ofPred]; cases f k <;> rfl

section LM

variable {P2 Nonce : Type}

def Stabilizes (pcall : AbstractLogManager.PrivateCall P2) (priv : P2) (low : SeqNum)
    (stable : Option (SeqNum × Runtime.Message × Runtime.Message)) : Prop :=
  stable.isSome = true ∧ stable.get!.1 > low ∧
  pcall.ckcheck priv stable.get!.1 stable.get!.2.1 = some stable.get!.2.2

noncomputable def ledgerAfter (pcall : AbstractLogManager.PrivateCall P2) (priv : P2)
    (l : ExecutionLedger.Ledger)
    (stable : Option (SeqNum × Runtime.Message × Runtime.Message)) :
    ExecutionLedger.Ledger :=
  if Stabilizes pcall priv l.low stable then
    ExecutionLedger.install l stable.get!.1
        (CheckpointCodec.decodeState stable.get!.2.2).cnts
  else l

theorem stabilize_shape (pcall : AbstractLogManager.PrivateCall P2) (priv : P2)
    (node : AbstractLogManager.Node)
    (stable : Option (SeqNum × Runtime.Message × Runtime.Message)) :
    let n' := AbstractLogManager.stabilize pcall priv node stable
    if Stabilizes pcall priv node.ledger.low stable then
      n'.ledger = ExecutionLedger.install node.ledger stable.get!.1
        (CheckpointCodec.decodeState stable.get!.2.2).cnts ∧
      n'.scert = stable.get!.2.1 ∧ n'.sstate = stable.get!.2.2 ∧
      n'.fetched = node.fetched.filter (fun n => decide (n ≥ stable.get!.1)) ∧
      n'.snaps = node.snaps.filter (fun n => decide (n > stable.get!.1)) ∧
      n'.ckvotes = node.ckvotes.filter (fun n => decide (n > stable.get!.1)) ∧
      n'.answered = node.answered ∧ n'.awake = node.awake
    else
      n' = node := by
  dsimp only
  rcases stable with _ | ⟨num, cert, state⟩
  · have hn : ¬ Stabilizes pcall priv node.ledger.low none := fun h => by
      simp [Stabilizes] at h
    rw [ite_eq_right hn]; rfl
  by_cases hc : num > node.ledger.low ∧ pcall.ckcheck priv num cert = some state
  · have hs : Stabilizes pcall priv node.ledger.low (some (num, cert, state)) :=
      ⟨rfl, hc.1, hc.2⟩
    rw [ite_eq_left hs]
    simp [AbstractLogManager.stabilize, hc]
  · have hn : ¬ Stabilizes pcall priv node.ledger.low (some (num, cert, state)) :=
      fun h => hc ⟨h.2.1, h.2.2⟩
    rw [ite_eq_right hn]
    simp only [AbstractLogManager.stabilize, ite_eq_right hc]

theorem snapshot_frame (params : AbstractLogManager.Parameters) (size : Nat)
    (before : ExecutionLedger.Ledger) (node : AbstractLogManager.Node)
    (tr : AbstractLogManager.Transition P2 Nonce) :
    { AbstractLogManager.snapshot params size before node tr with snaps := node.snaps } =
      node := by
  unfold AbstractLogManager.snapshot
  split
  · split_ifs <;> rfl
  · rfl

theorem lmNode5_ledger (pcall : AbstractLogManager.PrivateCall P2)
    (crypto : Cryptosystem Nonce) (st : AbstractLogManager.State P2) (dest : NodeID)
    (ctx : LogManagerAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractLogManager.ExtraTransition P2) (node : AbstractLogManager.Node) :
    (lmNode5 pcall crypto st ⟨.local_ dest ctx l, abs⟩ node).ledger =
      (ExecutionLedger.step ctx.wellformed st.extra.params.issuers
        st.extra.params.period node.ledger (ctx.record) (ctx.run)).1 := rfl

theorem lm_post (pcall : AbstractLogManager.PrivateCall P2)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes AbstractLogManager.Message)
    (st : AbstractLogManager.State P2) (dest : NodeID)
    (ctx : LogManagerAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractLogManager.ExtraTransition P2) (node : AbstractLogManager.Node)
    (h1 : ¬ (match l with | .timeout _ => True | _ => False)) :
    let tr : AbstractLogManager.Transition P2 Nonce := ⟨.local_ dest ctx l, abs⟩
    let n' := AbstractLogManager.nextNodeLocal pcall crypto codec st tr node
    let node5 := lmNode5 pcall crypto st tr node
    let stable := ctx.stable
    n'.ledger = ledgerAfter pcall st.extra.priv node5.ledger stable ∧
    node5.ledger = (ExecutionLedger.step ctx.wellformed st.extra.params.issuers
      st.extra.params.period node.ledger (ctx.record) (ctx.run)).1 ∧
    (if Stabilizes pcall st.extra.priv node5.ledger.low stable then
      n'.scert = stable.get!.2.1 ∧ n'.sstate = stable.get!.2.2 ∧
      n'.fetched = node5.fetched.filter (fun n => decide (n ≥ stable.get!.1))
    else
      { n' with snaps := node5.snaps, answered := node5.answered, awake := node5.awake } =
        node5) ∧
    n'.answered = lmAnswered pcall crypto st tr node ∧
    n'.awake = true := by
  intro tr n' node5 stable
  have hS := lm_step pcall crypto codec st tr node h1
  simp only [tr] at hS
  have hF := snapshot_frame st.extra.params st.extra.params.issuers node.ledger node5 tr
  generalize hns : AbstractLogManager.snapshot st.extra.params st.extra.params.issuers
    node.ledger node5 tr = ns at hF
  have hl : node5.ledger = ns.ledger := by rw [← hF]
  have hSh := stabilize_shape pcall st.extra.priv ns stable
  have hn' : n' = { AbstractLogManager.stabilize pcall st.extra.priv ns stable with
      answered := lmAnswered pcall crypto st tr node, awake := true } := by
    rw [← hns]; exact hS
  refine ⟨?_, rfl, ?_, by rw [hn'], by rw [hn']⟩
  · rw [hn', hl]
    dsimp only at hSh
    unfold ledgerAfter
    by_cases hc : Stabilizes pcall st.extra.priv ns.ledger.low stable
    · rw [ite_eq_left hc] at hSh ⊢; exact hSh.1
    · rw [ite_eq_right hc] at hSh ⊢; rw [hSh]
  · rw [hl]
    dsimp only at hSh
    by_cases hc : Stabilizes pcall st.extra.priv ns.ledger.low stable
    · rw [ite_eq_left hc] at hSh ⊢
      obtain ⟨-, a2, a3, a4, -⟩ := hSh
      refine ⟨by rw [hn']; exact a2, by rw [hn']; exact a3, ?_⟩
      rw [hn', show node5.fetched = ns.fetched by rw [← hF]]; exact a4
    · rw [ite_eq_right hc] at hSh ⊢
      rw [hn', hSh, ← hF]

theorem lm_ledger (pcall : AbstractLogManager.PrivateCall P2)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes AbstractLogManager.Message)
    (st : AbstractLogManager.State P2) (dest : NodeID)
    (ctx : LogManagerAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractLogManager.ExtraTransition P2) (node : AbstractLogManager.Node) :
    (AbstractLogManager.nextNodeLocal pcall crypto codec st ⟨.local_ dest ctx l, abs⟩
        node).ledger =
      (if (match l with | .timeout _ => True | _ => False) then node.ledger
       else ledgerAfter pcall st.extra.priv
         (ExecutionLedger.step ctx.wellformed st.extra.params.issuers
             st.extra.params.period
           node.ledger (ctx.record) (ctx.run)).1 (ctx.stable)) := by
  cases l with
  | timeout t =>
    rw [ite_eq_left trivial]
    simp only [AbstractLogManager.nextNodeLocal]
    split <;> rfl
  | interrupt =>
    rw [ite_eq_right (fun h => h)]
    exact (lm_post pcall crypto codec st dest ctx .interrupt abs node (fun h => h)).1
  | message created src msg presigs =>
    rw [ite_eq_right (fun h => h)]
    exact (lm_post pcall crypto codec st dest ctx (.message created src msg presigs)
      abs node (fun h => h)).1

theorem installedOver_eq (pcall : AbstractLogManager.PrivateCall P2) (priv : P2)
    (l : ExecutionLedger.Ledger)
    (stable : Option (SeqNum × Runtime.Message × Runtime.Message)) :
    AbstractLogManager.installedOver pcall priv l stable =
      if Stabilizes pcall priv l.low stable then
        some (stable.get!.1, fun src => ExecutionLedger.expected
          (ExecutionLedger.install l stable.get!.1
            (CheckpointCodec.decodeState stable.get!.2.2).cnts) src)
      else none := by
  rcases stable with _ | ⟨num, cert, state⟩
  · simp [AbstractLogManager.installedOver, Stabilizes]
  · by_cases hc : num > l.low ∧ pcall.ckcheck priv num cert = some state
    · have hs : Stabilizes pcall priv l.low (some (num, cert, state)) := ⟨rfl, hc.1, hc.2⟩
      simp only [AbstractLogManager.installedOver, ite_eq_left hc, ite_eq_left hs, Option.get!_some]
    · have hn : ¬ Stabilizes pcall priv l.low (some (num, cert, state)) :=
        fun h => hc ⟨h.2.1, h.2.2⟩
      simp only [AbstractLogManager.installedOver, ite_eq_right hc, ite_eq_right hn]

theorem ledgerAfter_stab (pcall : AbstractLogManager.PrivateCall P2) (priv : P2)
    (l : ExecutionLedger.Ledger) (stable : Option
        (SeqNum × Runtime.Message × Runtime.Message))
    (hs : Stabilizes pcall priv l.low stable) :
    (ledgerAfter pcall priv l stable).low = stable.get!.1 := by
  have hgt := hs.2.1
  simp only [ledgerAfter, hs, ↓reduceIte, ExecutionLedger.install]
  split
  · simp only [ExecutionLedger.compact]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by simpa using hgt))]
  · simp only [ExecutionLedger.compact]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hgt)]

def SnapsCover (node : AbstractLogManager.Node) (p : SeqNum) : Prop :=
  ∀ c : SeqNum, node.ledger.low < c ∧
    c ≤ node.ledger.exec ∧ p > 0 ∧ c % p = 0 → c ∈ node.snaps

noncomputable def DeliversStableL {P2 Nonce : Type}
    (pcall : AbstractLogManager.PrivateCall P2)
    (crypto : Cryptosystem Nonce) (mst : AbstractLogManager.State P2)
    (mtr : AbstractLogManager.Transition P2 Nonce)
    (k : NodeID × SeqNum) : Prop :=
  match mtr.base with
  | .local_ dest _ _ =>
    let evt := EnumeratedNetwork.transitionEvent crypto mtr.base
    let s := match evt with
      | .message msg _ => pcall.stablemsg msg
      | _ => none
    dest = k.1 ∧ s.isSome = true ∧ s.get!.1 ≥ k.2 ∧
      AbstractLogManager.StableDelivered pcall mst.extra.priv mst.nodes[k.1]!.get! s.get!
  | .global _ => False

theorem lm_ck_kept {P2 Nonce : Type} (pcall : AbstractLogManager.PrivateCall P2)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LogManagerAPI.Message)
    (mst : AbstractLogManager.State P2)
    (mtr : AbstractLogManager.Transition P2 Nonce)
    (k : NodeID × NodeID × SeqNum)
    (h1 : match mtr.base with
      | .local_ dest _ _ => dest < mst.nodes.length ∧
          mst.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : k.2.1 < mst.nodes.length ∧ mst.nodes[k.2.1]!.isSome = true)
    (h3 : ¬ AbstractLogManager.DeliversVote pcall crypto mst mtr k) :
    let m := mst.extra.ckreach
    let m' := AbstractLogManager.nextCkreach pcall crypto codec mst mtr
    (Dafny.IMap.Mem m k → Dafny.IMap.Mem m' k ∧ (m' k).get! ≤ (m k).get!) ∧
    (Dafny.IMap.Mem m' k ∧ ¬ Dafny.IMap.Mem m k →
        (m' k).get! = mst.time + mst.delay) ∧
    (mst.stable = true ∧ AbstractLogManager.SendsVote mst mtr k →
        Dafny.IMap.Mem m' k ∧ (m' k).get! ≤ mst.time + mst.delay) := by
  intro m m'
  apply kept_core
  simp only [m', m, AbstractLogManager.nextCkreach, of_pred_get]
  simp only [AbstractLogManager.ckreachAt, honestNode_iff_guard, h2, h3,
      Dafny.IMap.dite_mem_get, not_true_eq_false, and_self, ↓reduceIte]

theorem lm_dec_kept {P2 Nonce : Type} (pcall : AbstractLogManager.PrivateCall P2)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LogManagerAPI.Message)
    (mst : AbstractLogManager.State P2)
    (mtr : AbstractLogManager.Transition P2 Nonce) (k : NodeID × SeqNum × Nat ×
        ValueCertificate)
    (h1 : match mtr.base with
      | .local_ dest _ _ => dest < mst.nodes.length ∧
          mst.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : k.1 < mst.nodes.length ∧ mst.nodes[k.1]!.isSome = true)
    (h3 : ¬ (match mtr.base, EnumeratedNetwork.transitionEvent crypto mtr.base with
      | .local_ dest _ _, .message msg _ =>
        dest = k.1 ∧ pcall.decision msg = some (k.2.1, k.2.2.1, k.2.2.2)
      | _, _ => False)) :
    let m := mst.extra.decreach
    let m' := AbstractLogManager.nextDecreach pcall crypto codec mst mtr
    (Dafny.IMap.Mem m k → Dafny.IMap.Mem m' k ∧ (m' k).get! ≤ (m k).get!) ∧
    (Dafny.IMap.Mem m' k ∧ ¬ Dafny.IMap.Mem m k →
        (m' k).get! = mst.time + mst.delay) ∧
    (mst.stable = true ∧ AbstractLogManager.SendsDecision pcall crypto mst mtr
        k → Dafny.IMap.Mem m' k ∧ (m' k).get! ≤ mst.time + mst.delay) := by
  intro m m'
  apply kept_core
  simp only [m', m, AbstractLogManager.nextDecreach, of_pred_get]
  simp only [AbstractLogManager.decreachAt, honestNode_iff_guard, h2,
      Dafny.IMap.dite_mem_get, not_true_eq_false, and_self, ↓reduceIte]
  apply ite_eq_right_iff.mpr
  intro hx; exfalso; apply h3
  revert hx
  generalize EnumeratedNetwork.transitionEvent crypto mtr.base = e
  cases mtr.base <;> cases e <;> simp_all

theorem lm_st_kept {P2 Nonce : Type} (pcall : AbstractLogManager.PrivateCall P2)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LogManagerAPI.Message)
    (mst : AbstractLogManager.State P2)
    (mtr : AbstractLogManager.Transition P2 Nonce) (k : NodeID × SeqNum)
    (h1 : match mtr.base with
      | .local_ dest _ _ => dest < mst.nodes.length ∧
          mst.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : k.1 < mst.nodes.length ∧ mst.nodes[k.1]!.isSome = true)
    (h3 : ¬ DeliversStableL pcall crypto mst mtr k) :
    let m := mst.extra.stablereach
    let m' := AbstractLogManager.nextStablereach pcall crypto codec mst mtr
    (Dafny.IMap.Mem m k → Dafny.IMap.Mem m' k ∧ (m' k).get! ≤ (m k).get!) ∧
    (Dafny.IMap.Mem m' k ∧ ¬ Dafny.IMap.Mem m k →
        (m' k).get! = mst.time + mst.delay) ∧
    (mst.stable = true ∧ AbstractLogManager.SendsStable pcall crypto mst mtr
        k → Dafny.IMap.Mem m' k ∧ (m' k).get! ≤ mst.time + mst.delay) := by
  intro m m'
  apply kept_core
  simp only [m', m, AbstractLogManager.nextStablereach, of_pred_get]
  simp only [AbstractLogManager.stablereachAt, honestNode_iff_guard, h2,
      Dafny.IMap.dite_mem_get, not_true_eq_false, and_self, ↓reduceIte]
  apply ite_eq_right_iff.mpr
  intro hx; exfalso; apply h3
  unfold DeliversStableL
  revert hx
  generalize EnumeratedNetwork.transitionEvent crypto mtr.base = e
  cases mtr.base <;> cases e <;> simp_all

theorem lm_fetch_kept
    (pcall : AbstractLogManager.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes LogManagerAPI.Message)
    (mst : AbstractLogManager.State P2)
    (mtr : AbstractLogManager.Transition P2 Nonce)
    (k : NodeID × NodeID × SeqNum)
    (_h1 : match mtr.base with
      | .local_ dest _ _ => dest < mst.nodes.length ∧
          mst.nodes[dest]!.isSome = true
      | .global _ => False)
    (h2 : k.2.1 < mst.nodes.length ∧ mst.nodes[k.2.1]!.isSome = true)
    (h3 : ¬ (match mtr.base, EnumeratedNetwork.transitionEvent crypto mtr.base with
      | .local_ dest _ _, .message msg _ => dest = k.2.1 ∧
          pcall.fetch msg = some (k.1, k.2.2)
      | _, _ => False)) :
    let m := mst.extra.fetchreach
    let m' := AbstractLogManager.nextFetchreach pcall crypto codec mst mtr
    (Dafny.IMap.Mem m k → Dafny.IMap.Mem m' k ∧ (m' k).get! ≤ (m k).get!) ∧
    (Dafny.IMap.Mem m' k ∧ ¬ Dafny.IMap.Mem m k →
        (m' k).get! = mst.time + mst.delay) ∧
    (mst.stable = true ∧ AbstractLogManager.SendsFetch pcall crypto mst mtr k →
        Dafny.IMap.Mem m' k ∧ (m' k).get! ≤ mst.time + mst.delay) := by
  intro m m'
  apply kept_core
  simp only [m', m, AbstractLogManager.nextFetchreach, of_pred_get]
  simp only [AbstractLogManager.fetchreachAt, honestNode_iff_guard, h2,
      Dafny.IMap.dite_mem_get, not_true_eq_false, and_self, ↓reduceIte]
  apply ite_eq_right_iff.mpr
  intro hx; exfalso; apply h3
  revert hx
  generalize EnumeratedNetwork.transitionEvent crypto mtr.base = e
  cases mtr.base <;> cases e <;> simp_all

end LM

section CR

variable {Nonce : Type}

theorem releaseKey_keeps (node : AbstractCoreReq.Node) (key : CoreAPI.Key) :
    let n := AbstractCoreReq.releaseKey node key
    n.time = node.time ∧ n.sent = node.sent ∧ n.epoch = node.epoch ∧
    n.ecert = node.ecert ∧ n.top = node.top ∧ n.slots = node.slots ∧
    n.suspected = node.suspected ∧ n.proposed = node.proposed ∧
    n.awake = node.awake := by
  unfold AbstractCoreReq.releaseKey
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem release_keeps (keys : List CoreAPI.Key) : ∀ (node : AbstractCoreReq.Node),
    let n := AbstractCoreReq.release node keys
    n.time = node.time ∧ n.sent = node.sent ∧ n.epoch = node.epoch ∧
    n.ecert = node.ecert ∧ n.top = node.top ∧ n.slots = node.slots ∧
    n.suspected = node.suspected ∧ n.proposed = node.proposed ∧
    n.awake = node.awake := by
  induction h : keys.length generalizing keys with
  | zero =>
    intro node
    rw [AbstractCoreReq.release]
    simp [h]
  | succ k ih =>
    intro node
    rw [AbstractCoreReq.release, dite_eq_right (by omega)]
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ :=
      ih (keys.drop 1) (by simp; omega) (AbstractCoreReq.releaseKey node (keys[0]'(by omega)))
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ :=
      releaseKey_keeps node (keys[0]'(by omega))
    exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5,
      a6.trans b6, a7.trans b7, a8.trans b8, a9.trans b9⟩

theorem install_shape (node : AbstractCoreReq.Node)
    (installed : Option (SeqNum × CoreAPI.ExpectedQ)) :
    let n' := AbstractCoreReq.install node installed
    (n'.time = node.time ∧ n'.sent = node.sent ∧ n'.epoch = node.epoch ∧
      n'.ecert = node.ecert ∧ n'.top = node.top ∧ n'.slots = node.slots ∧
      n'.suspected = node.suspected) ∧
    (match installed with
     | some (num, _) => n'.proposed = node.proposed.filter (fun n => n ≥ num)
     | none => n' = node) := by
  dsimp only
  rcases installed with _ | ⟨num, e⟩
  · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  · simp only [AbstractCoreReq.install]
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, -⟩ := release_keeps
      (AbstractCoreReq.staleKeys node.arrivals e)
      { node with proposed := node.proposed.filter (fun n => n ≥ num),
                  inflight := node.inflight.filter
                    (fun k => decide (node.inflight.get! k ≥ num)) }
    exact ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, a8⟩

theorem cr_post (pcall : AbstractCoreReq.PrivateCall)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes AbstractCoreReq.Message)
    (st : AbstractCoreReq.State) (dest : NodeID)
    (ctx : CoreReqAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractCoreReq.ExtraTransition) (node : AbstractCoreReq.Node)
    (h1 : ¬ (match l with | .timeout _ => True | _ => False)) :
    let tr : AbstractCoreReq.Transition Nonce := ⟨.local_ dest ctx l, abs⟩
    let n' := AbstractCoreReq.nextNodeLocal pcall crypto codec st tr node
    let node4 := crNode4 pcall crypto st tr node
    (n'.time = node4.time ∧ n'.sent = node4.sent ∧ n'.epoch = node4.epoch ∧
      n'.ecert = node4.ecert ∧ n'.top = node4.top ∧ n'.slots = node4.slots ∧
      n'.suspected = node4.suspected) ∧
    (match ctx.installed () with
     | some (num, _) => n'.proposed = node4.proposed.filter (fun n => n ≥ num)
     | none => { n' with awake := node4.awake } =
         AbstractCoreReq.raise node4 (ctx.certified)) ∧
    n'.awake = true := by
  intro tr n' node4
  have hS := cr_step pcall crypto codec st tr node h1
  simp only [tr] at hS
  have hI := install_shape (AbstractCoreReq.raise node4 (ctx.certified)) (ctx.installed ())
  have hn' : n' = { AbstractCoreReq.install (AbstractCoreReq.raise node4 (ctx.certified))
      (ctx.installed ()) with awake := true } := by
    exact hS
  dsimp only at hI
  simp only [AbstractCoreReq.raise_time, AbstractCoreReq.raise_sent,
    AbstractCoreReq.raise_epoch, AbstractCoreReq.raise_ecert, AbstractCoreReq.raise_top,
    AbstractCoreReq.raise_slots, AbstractCoreReq.raise_suspected,
    AbstractCoreReq.raise_proposed] at hI
  obtain ⟨hk, hm⟩ := hI
  refine ⟨?_, ?_, by rw [hn']⟩
  · rw [hn']; exact hk
  · rcases hi : ctx.installed () with _ | ⟨num, e⟩ <;> rw [hi] at hm hn' <;> simp only at hm ⊢
    · rw [hn', hm, ← AbstractCoreReq.raise_awake node4 (ctx.certified)]
    · rw [hn']; exact hm

def heldOf (mn : AbstractCoreReq.Node) (s : NodeID) : Finset CoreAPI.Key :=
  mn.held.keys.filter (fun k => k.1 = s)

def AllocOk (mn : AbstractCoreReq.Node) (size allotment : Nat) : Prop :=
  (∀ k, k ∈ mn.held → k.1 < size) ∧
  (∀ s : NodeID, AbstractCoreReq.allocation mn s = (heldOf mn s).card) ∧
  (∀ s : NodeID, AbstractCoreReq.allocation mn s ≤ allotment) ∧
  mn.load = mn.held.keys.card

def ArrOk (mn : AbstractCoreReq.Node) : Prop :=
  (∀ i : Nat, i < mn.arrivals.length → mn.arrivals[i]! ∈ mn.held) ∧
  (∀ k, k ∈ mn.held → k ∈ mn.arrivals) ∧
  (∀ i j : Nat, i < j ∧ j < mn.arrivals.length → mn.arrivals[i]! ≠
      mn.arrivals[j]!) ∧
  (∀ k, k ∈ mn.inflight → k ∈ mn.held)

theorem held_below_bound (mn : AbstractCoreReq.Node)
    (size allotment n : Nat) (h : AllocOk mn size allotment) :
    (mn.held.keys.filter (fun k => k.1 < n)).card ≤ n * allotment := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : mn.held.keys.filter (fun k => k.1 < n + 1) =
        mn.held.keys.filter (fun k => k.1 < n) ∪ heldOf mn n := by
      ext k
      simp only [heldOf, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hk, hlt⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h1
        · exact Or.inl ⟨hk, h1⟩
        · exact Or.inr ⟨hk, h1⟩
      · rintro (⟨hk, h1⟩ | ⟨hk, h1⟩)
        · exact ⟨hk, Nat.lt_succ_of_lt h1⟩
        · exact ⟨hk, by rw [h1]; exact Nat.lt_succ_self n⟩
    rw [hs]
    have hb : (heldOf mn n).card ≤ allotment := by
      rw [← h.2.1 n]; exact h.2.2.1 n
    calc _ ≤ (mn.held.keys.filter (fun k => k.1 < n)).card +
          (heldOf mn n).card := Finset.card_union_le _ _
      _ ≤ n * allotment + allotment := Nat.add_le_add ih hb
      _ = (n + 1) * allotment := (Nat.succ_mul n allotment).symm

theorem load_room (mn : AbstractCoreReq.Node)
    (size allotment capacity : Nat)
    (h1 : AllocOk mn size allotment) (h2 : allotment * size < capacity) :
    mn.load < capacity := by
  have hb := held_below_bound mn size allotment size h1
  have he : mn.held.keys.filter (fun k => k.1 < size) = mn.held.keys := by
    apply Finset.filter_true_of_mem
    intro k hk
    exact h1.1 k ((Dafny.Map.mem_keys _ _).mp hk)
  rw [he, ← h1.2.2.2] at hb
  rw [Nat.mul_comm] at hb
  omega

end CR

section CRStages

variable {Nonce : Type}

theorem cr_release_bounds (node : AbstractCoreReq.Node) (keys : List CoreAPI.Key) :
    let n' := AbstractCoreReq.release node keys
    n'.top = node.top ∧ n'.slots = node.slots ∧ n'.epoch = node.epoch ∧
    n'.ecert = node.ecert ∧ n'.proposed = node.proposed := by
  induction keys generalizing node with
  | nil => intro n'; simp only [n']; rw [AbstractCoreReq.release]; simp
  | cons k keys ih =>
    intro n'
    obtain ⟨a, b, c, d, e⟩ := ih (AbstractCoreReq.releaseKey node k)
    have hk : (AbstractCoreReq.releaseKey node k).top = node.top ∧
        (AbstractCoreReq.releaseKey node k).slots = node.slots ∧
        (AbstractCoreReq.releaseKey node k).epoch = node.epoch ∧
        (AbstractCoreReq.releaseKey node k).ecert = node.ecert ∧
        (AbstractCoreReq.releaseKey node k).proposed = node.proposed := by
      unfold AbstractCoreReq.releaseKey; split <;> simp
    have hc : AbstractCoreReq.release node (k :: keys) =
        AbstractCoreReq.release (AbstractCoreReq.releaseKey node k) keys := by
      rw [AbstractCoreReq.release]; simp
    simp only [n', hc]
    exact ⟨a.trans hk.1, b.trans hk.2.1, c.trans hk.2.2.1, d.trans hk.2.2.2.1,
      e.trans hk.2.2.2.2⟩

theorem cr_markCons (node : AbstractCoreReq.Node)
    (slot : SeqNum) (okey : Option CoreAPI.Key)
    (marks : List (SeqNum × Option CoreAPI.Key)) :
    AbstractCoreReq.mark node ((slot, okey) :: marks) =
      AbstractCoreReq.mark
        (match okey with
         | some k =>
           if k ∈ node.held then
             { node with
               proposed := node.proposed ∪ {slot},
               slots := if slot + 1 > node.slots then slot + 1 else node.slots,
               inflight := node.inflight.insert k slot }
           else
             { node with
               proposed := node.proposed ∪ {slot},
               slots := if slot + 1 > node.slots then slot + 1 else node.slots }
         | none =>
           { node with
             proposed := node.proposed ∪ {slot},
             slots := if slot + 1 > node.slots then slot + 1 else node.slots }) marks := by
  rw [AbstractCoreReq.mark]
  cases okey <;> simp

theorem cr_mark_bounds (node : AbstractCoreReq.Node)
    (marks : List (SeqNum × Option CoreAPI.Key)) :
    let n' := AbstractCoreReq.mark node marks
    n'.top = node.top ∧ n'.epoch = node.epoch ∧ n'.slots ≥ node.slots ∧
      n'.ecert = node.ecert := by
  induction marks generalizing node with
  | nil => intro n'; simp only [n']; rw [AbstractCoreReq.mark]; simp
  | cons m marks ih =>
    obtain ⟨slot, okey⟩ := m
    intro n'
    obtain ⟨n2, hn2, t1, t2, t3, t4⟩ : ∃ n2 : AbstractCoreReq.Node,
        AbstractCoreReq.mark node ((slot, okey) :: marks) =
          AbstractCoreReq.mark n2 marks ∧
        n2.top = node.top ∧ n2.epoch = node.epoch ∧ n2.slots ≥ node.slots ∧
        n2.ecert = node.ecert := by
      rw [cr_markCons]
      refine ⟨_, rfl, ?_⟩
      cases okey with
      | none => simp only [SeqNum] at *; simp; split <;> omega
      | some k => simp only [SeqNum] at *; split <;> simp <;> split <;> omega
    obtain ⟨a, b, c, d⟩ := ih n2
    simp only [n', hn2]
    exact ⟨a.trans t1, b.trans t2, le_trans t3 c, d.trans t4⟩

theorem cr_track_keeps (node : AbstractCoreReq.Node)
    (entered : Option (SeqNum × Nat)) (voting : Option Nat) :
    let n := AbstractCoreReq.track node entered voting
    n.epoch = node.epoch ∧ n.ecert = node.ecert ∧ n.proposed = node.proposed := by
  unfold AbstractCoreReq.track
  cases entered <;> cases voting <;> dsimp only
  all_goals first
    | exact ⟨rfl, rfl, rfl⟩
    | (split_ifs <;> exact ⟨rfl, rfl, rfl⟩)

theorem cr_admit_keeps (params : AbstractCoreReq.Parameters) (node : AbstractCoreReq.Node)
    (size : NodeID) (expected : CoreAPI.ExpectedQ)
    (wellformed : Runtime.Message → Bool) (oc : Option CoreAPI.Candidate) (now : Time) :
    let n := AbstractCoreReq.admit_ params node size expected wellformed oc now
    n.epoch = node.epoch ∧ n.ecert = node.ecert ∧ n.proposed = node.proposed := by
  unfold AbstractCoreReq.admit_
  split
  · split <;> simp
  · simp

theorem cr_adopt_epoch (node : AbstractCoreReq.Node)
    (cert : Option (Nat × ViewProof)) (now : Time) :
    (AbstractCoreReq.adopt node cert now).epoch =
      (if cert.isSome = true ∧ cert.get!.1 > node.epoch then cert.get!.1
       else node.epoch) := by
  unfold AbstractCoreReq.adopt
  cases cert with
  | none => simp
  | some c =>
    dsimp only
    by_cases hc : c.1 > node.epoch
    · simp [hc]
    · simp [hc]

theorem cr_learn_epoch (pcall : AbstractCoreReq.PrivateCall)
    (node : AbstractCoreReq.Node) (dest : NodeID)
    (ctx : CoreReqAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractCoreReq.ExtraTransition) (evt : Event) (now : Time) :
    let n := AbstractCoreReq.learn pcall node ⟨.local_ dest ctx l, abs⟩ evt now
    (n.epoch = node.epoch ∧ n.ecert = node.ecert) ∨
    (n.epoch > node.epoch ∧ ctx.checkEpoch n.epoch n.ecert () = true) := by
  unfold AbstractCoreReq.learn
  split
  next hok =>
    unfold AbstractCoreReq.LearnOk at hok
    dsimp only at hok
    cases evt with
    | message msg sigs =>
      dsimp only at hok ⊢
      obtain ⟨hs, hgt, hce⟩ := hok
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hs
      rw [hc] at hgt hce ⊢
      simp only [Option.get!_some] at hgt hce
      unfold AbstractCoreReq.adopt
      simp only [hgt, ↓reduceIte, true_and]
      exact Or.inr hce
    | _ => exact absurd hok id
  · exact Or.inl ⟨rfl, rfl⟩

theorem crNode2_epoch (st : AbstractCoreReq.State) (dest : NodeID)
    (ctx : CoreReqAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractCoreReq.ExtraTransition) (node : AbstractCoreReq.Node) :
    (crNode2 st ⟨.local_ dest ctx l, abs⟩ node).epoch =
      (if (ctx.newCertificate).isSome = true ∧
          (ctx.newCertificate).get!.1 > node.epoch
       then (ctx.newCertificate).get!.1 else node.epoch) := by
  unfold crNode2
  dsimp only
  split
  · simp only [AbstractCoreReq.unflight]
    rw [(cr_release_bounds _ _).2.2.1, cr_adopt_epoch]
  · rw [(cr_release_bounds _ _).2.2.1, cr_adopt_epoch]

theorem crNode4_epoch (pcall : AbstractCoreReq.PrivateCall)
    (crypto : Cryptosystem Nonce) (st : AbstractCoreReq.State) (dest : NodeID)
    (ctx : CoreReqAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractCoreReq.ExtraTransition) (node : AbstractCoreReq.Node) :
    let node2 := crNode2 st ⟨.local_ dest ctx l, abs⟩ node
    let node4 := crNode4 pcall crypto st ⟨.local_ dest ctx l, abs⟩ node
    (node4.epoch = node2.epoch ∧ node4.ecert = node2.ecert) ∨
    (node4.epoch > node2.epoch ∧ ctx.checkEpoch node4.epoch node4.ecert () = true) := by
  intro node2 node4
  have ht := cr_track_keeps (AbstractCoreReq.mark
    (crNode3 pcall crypto st ⟨.local_ dest ctx l, abs⟩ node) (ctx.proposed))
    (ctx.entered) (ctx.voting)
  have hm := cr_mark_bounds (crNode3 pcall crypto st ⟨.local_ dest ctx l, abs⟩ node)
    (ctx.proposed)
  have h4 : node4 = AbstractCoreReq.track (AbstractCoreReq.mark
      (crNode3 pcall crypto st ⟨.local_ dest ctx l, abs⟩ node) (ctx.proposed))
      (ctx.entered) (ctx.voting) := rfl
  rw [h4, ht.1, ht.2.1, hm.2.1, hm.2.2.2]
  unfold crNode3
  dsimp only
  cases l with
  | interrupt =>
    dsimp only
    generalize hna : AbstractCoreReq.admit_ _ _ _ _ _ _ _ = na
    have ha := hna ▸ cr_admit_keeps _ _ _ _ _ _ _
    exact Or.inl ⟨ha.1, ha.2.1⟩
  | _ =>
    dsimp only
    generalize hna : AbstractCoreReq.admit_ _ _ _ _ _ _ _ = na
    have ha := hna ▸ cr_admit_keeps _ _ _ _ _ _ _
    rw [← ha.1, ← ha.2.1]
    exact cr_learn_epoch (Nonce := Nonce) pcall na dest ctx _ abs _ _

end CRStages

section CRLive

variable {Nonce : Type}

theorem cr_alloc_same (a b : AbstractCoreReq.Node) (size allotment : Nat)
    (h1 : AllocOk a size allotment)
    (h2 : b.held = a.held ∧ b.load = a.load ∧ b.allocation = a.allocation) :
    AllocOk b size allotment := by
  have hA : ∀ s, AbstractCoreReq.allocation b s = AbstractCoreReq.allocation a s := by
    intro s; unfold AbstractCoreReq.allocation; rw [h2.2.2]
  have hH : ∀ s, heldOf b s = heldOf a s := by intro s; unfold heldOf; rw [h2.1]
  obtain ⟨a1, a2, a3, a4⟩ := h1
  exact ⟨fun k hk => a1 k (h2.1 ▸ hk), fun s => by rw [hA, hH]; exact a2 s,
    fun s => by rw [hA]; exact a3 s, by rw [h2.2.1, h2.1]; exact a4⟩

theorem cr_allocationEq (n : AbstractCoreReq.Node) (s : NodeID) :
    AbstractCoreReq.allocation n s = (n.allocation.get? s).getD 0 := by
  unfold AbstractCoreReq.allocation
  split
  · rename_i h; rw [Dafny.Map.get_eq_get? _ _ h]; rfl
  · rename_i h; rw [(Dafny.Map.get?_eq_none_iff _ _).2 h]; rfl

theorem cr_releaseKey_live (node : AbstractCoreReq.Node) (key : CoreAPI.Key)
    (size allotment : Nat) (h : AllocOk node size allotment) :
    let n' := AbstractCoreReq.releaseKey node key
    AllocOk n' size allotment ∧ n'.held.keys = node.held.keys \ {key} ∧
    (∀ k, k ∈ n'.held → n'.held.get! k = node.held.get! k) := by
  intro n'
  by_cases hk : key ∈ node.held
  · have hn' : n' = { node with
        held := node.held.erase key,
        arrivals := CoreAPI.remove node.arrivals key,
        inflight := node.inflight.erase key,
        since := node.since.erase key,
        load := if node.load > 0 then node.load - 1 else 0,
        allocation := node.allocation.insert key.1
          (if AbstractCoreReq.allocation node key.1 > 0 then
            AbstractCoreReq.allocation node key.1 - 1 else 0) } := by
      simp only [n', AbstractCoreReq.releaseKey, hk, ↓reduceIte]
    rw [hn']
    obtain ⟨a1, a2, a3, a4⟩ := h
    have hkeys : (node.held.erase key).keys = node.held.keys.erase key :=
      Dafny.Map.keys_erase _ _
    have hkin : key ∈ node.held.keys := by simpa using hk
    have hkin2 :
        key ∈ node.held.keys.filter (fun k => k.1 = key.1) := by simp [hkin]
    unfold heldOf at a2
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro k hk'
      simp only [Dafny.Map.mem_erase] at hk'
      exact a1 k hk'.2
    · intro s
      rw [cr_allocationEq, Dafny.Map.get?_insert_eq]
      show _ = ((node.held.erase key).keys.filter (fun k => k.1 = s)).card
      rw [hkeys, Finset.filter_erase]
      split
      · rename_i hs; subst hs
        rw [Finset.card_erase_of_mem hkin2, ← a2 key.1]
        simp only [Option.getD_some]; split_ifs <;> omega
      next hs =>
        rw [← cr_allocationEq, a2 s]
        congr 1
        rw [Finset.erase_eq_of_notMem]
        simp; intro _ h'; exact hs h'.symm
    · intro s
      rw [cr_allocationEq, Dafny.Map.get?_insert_eq]
      split
      · simp; have := a3 key.1; split_ifs <;> omega
      · rw [← cr_allocationEq]; exact a3 s
    · have hcard : (node.held.keys.erase key).card + 1 = node.held.keys.card :=
        Finset.card_erase_add_one hkin
      simp only [hkeys]; split_ifs <;> omega
    · simp only [hkeys]; ext x; simp [Finset.mem_sdiff, and_comm]
    · intro k hk'
      simp only [Dafny.Map.mem_erase] at hk'
      exact Dafny.Map.get!_erase_of_ne _ _ _ hk'.1
  · have hn' : n' = node := by
      simp only [n', AbstractCoreReq.releaseKey, hk, ↓reduceIte]
    rw [hn']
    refine ⟨h, ?_, fun _ _ => rfl⟩
    ext x; simp only [Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · intro hx; refine ⟨hx, fun e => ?_⟩; subst e; simp at hx; exact hk hx
    · exact fun h => h.1

theorem cr_release_live (node : AbstractCoreReq.Node) (keys : List CoreAPI.Key)
    (size allotment : Nat) (h : AllocOk node size allotment) :
    let n' := AbstractCoreReq.release node keys
    AllocOk n' size allotment ∧
    (∀ k, k ∈ n'.held → k ∈ node.held ∧ k ∉ keys ∧ n'.held.get! k =
        node.held.get! k) ∧
    (∀ k, k ∈ node.held ∧ k ∉ keys → k ∈ n'.held) := by
  induction keys generalizing node with
  | nil =>
    intro n'
    have hn : n' = node := by simp only [n']; rw [AbstractCoreReq.release]; simp
    rw [hn]
    exact ⟨h, fun k hk => ⟨hk, by simp, rfl⟩, fun k hk => hk.1⟩
  | cons key keys ih =>
    obtain ⟨k1, k2, k3⟩ := cr_releaseKey_live node key size allotment h
    obtain ⟨r1, r2, r3⟩ := ih (AbstractCoreReq.releaseKey node key) k1
    have hc : AbstractCoreReq.release node (key :: keys) =
        AbstractCoreReq.release (AbstractCoreReq.releaseKey node key) keys := by
      rw [AbstractCoreReq.release]; simp
    simp only [hc]
    have memk : ∀ k, k ∈ (AbstractCoreReq.releaseKey node key).held ↔
        k ∈ node.held ∧ k ≠ key := by
      intro k
      rw [← Dafny.Map.mem_keys, k2, Finset.mem_sdiff, Dafny.Map.mem_keys,
          Finset.mem_singleton]
    refine ⟨r1, fun k hk => ?_, fun k hk => ?_⟩
    · obtain ⟨a, b, c⟩ := r2 k hk
      obtain ⟨a', b'⟩ := (memk k).1 a
      refine ⟨a', ?_, c.trans (k3 k a)⟩
      simp only [List.mem_cons, not_or]; exact ⟨b', b⟩
    · simp only [List.mem_cons, not_or] at hk
      exact r3 k ⟨(memk k).2 ⟨hk.1, hk.2.1⟩, hk.2.2⟩

theorem cr_admit_live (params : AbstractCoreReq.Parameters)
    (node : AbstractCoreReq.Node) (size : NodeID)
    (expected : CoreAPI.ExpectedQ) (wellformed : Runtime.Message → Bool)
    (oc : Option CoreAPI.Candidate) (now : Time)
    (h : AllocOk node size params.allotment) :
    let n' := AbstractCoreReq.admit_ params node size expected wellformed oc now
    let ok := AbstractCoreReq.AdmitOk params node size expected wellformed oc
    AllocOk n' size params.allotment ∧
    (∀ k, k ∈ n'.held → (k ∈ node.held ∧ n'.held.get! k = node.held.get! k) ∨
      (ok ∧ ∃ c, oc = some c ∧ k = c.key)) ∧
    (∀ k, k ∈ node.held → k ∈ n'.held) ∧
    (∀ c, oc = some c → ok → c.key ∈ n'.held ∧
      n'.held.get! c.key = (c.val, c.proof)) := by
  intro n' ok
  by_cases hok : ok
  all_goals have hok2 := hok; simp only [ok] at hok2
  · cases oc with
    | some c =>
      have hn' : n' = { node with
          held := node.held.insert c.key (c.val, c.proof),
          arrivals := node.arrivals ++ [c.key],
          since := node.since.insert c.key now,
          load := node.load + 1,
          allocation := node.allocation.insert c.key.1
            (AbstractCoreReq.allocation node c.key.1 + 1) } := by
        simp only [n', AbstractCoreReq.admit_, hok2, ↓reduceIte]
      rw [hn']
      have hok' := hok
      simp only [ok, AbstractCoreReq.AdmitOk] at hok'
      obtain ⟨hsz, hnot, -, -, -, hal, -⟩ := hok'
      set key := c.key with hkey
      obtain ⟨a1, a2, a3, a4⟩ := h
      unfold heldOf at a2
      have hkeys :
          (node.held.insert key (c.val, c.proof)).keys =
            insert key node.held.keys :=
        Dafny.Map.keys_insert _ _ _
      have hnk : key ∉ node.held.keys := by simpa using hnot
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · intro k hk
        simp only [Dafny.Map.mem_insert] at hk
        rcases hk with rfl | hk
        · exact hsz
        · exact a1 k hk
      · intro s
        rw [cr_allocationEq, Dafny.Map.get?_insert_eq]
        show _ = (Finset.filter (fun k => k.1 = s)
            (node.held.insert key _).keys).card
        rw [hkeys, Finset.filter_insert]
        split
        · rename_i hs; subst hs
          rw [ite_eq_left rfl, Finset.card_insert_of_notMem (by simp [hnk]),
              ← a2]
          rfl
        next hs => rw [ite_eq_right (fun e => hs e.symm), ← cr_allocationEq, a2 s]
      · intro s
        rw [cr_allocationEq, Dafny.Map.get?_insert_eq]
        split
        · rename_i hs; subst hs; simp only [Option.getD_some]; omega
        · rw [← cr_allocationEq]; exact a3 s
      · show node.load + 1 = (node.held.insert key _).keys.card
        rw [hkeys, Finset.card_insert_of_notMem hnk, a4]
      · intro k hk
        simp only [Dafny.Map.mem_insert] at hk
        by_cases hkk : k = key
        · exact Or.inr ⟨hok, c, rfl, hkk⟩
        · refine Or.inl ⟨hk.resolve_left hkk, ?_⟩
          show (node.held.insert key _).get! k = _
          rw [Dafny.Map.get!_insert, ite_eq_right hkk]
      · intro k hk
        show k ∈ node.held.insert key _
        simp [hk]
      · intro c' hc' _
        cases hc'
        refine ⟨?_, ?_⟩
        · show key ∈ node.held.insert key _
          simp
        · show (node.held.insert key _).get! key = _
          rw [Dafny.Map.get!_insert, ite_eq_left rfl]
    | none => exact absurd hok (by simp [ok, AbstractCoreReq.AdmitOk])
  · have hn' : n' = node := by simp only [n', AbstractCoreReq.admit_, hok2, ↓reduceIte]
    rw [hn']
    exact ⟨h, fun k hk => Or.inl ⟨hk, rfl⟩, fun k hk => hk, fun _ _ h' => absurd h' hok⟩

def SameHLA (a b : AbstractCoreReq.Node) : Prop :=
  a.held = b.held ∧ a.load = b.load ∧ a.allocation = b.allocation

theorem cr_adopt_hla (node : AbstractCoreReq.Node) (c : Option (Nat × ViewProof))
    (now : Time) : SameHLA (AbstractCoreReq.adopt node c now) node := by
  unfold AbstractCoreReq.adopt SameHLA
  cases c with
  | none => exact ⟨rfl, rfl, rfl⟩
  | some c => dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩

theorem cr_mark_hla (node : AbstractCoreReq.Node)
    (marks : List (SeqNum × Option CoreAPI.Key)) :
    SameHLA (AbstractCoreReq.mark node marks) node := by
  induction marks generalizing node with
  | nil => rw [AbstractCoreReq.mark]; simp [SameHLA]
  | cons m marks ih =>
    obtain ⟨slot, okey⟩ := m
    rw [cr_markCons]
    obtain ⟨a, b, c⟩ := ih (match okey with
      | some k =>
        if k ∈ node.held then
          { node with
            proposed := node.proposed ∪ {slot},
            slots := if slot + 1 > node.slots then slot + 1 else node.slots,
            inflight := node.inflight.insert k slot }
        else
          { node with
            proposed := node.proposed ∪ {slot},
            slots := if slot + 1 > node.slots then slot + 1 else node.slots }
      | none =>
        { node with
          proposed := node.proposed ∪ {slot},
          slots := if slot + 1 > node.slots then slot + 1 else node.slots })
    refine ⟨a.trans ?_, b.trans ?_, c.trans ?_⟩ <;> cases okey <;> dsimp only <;>
      (try split) <;> rfl

theorem cr_track_hla (node : AbstractCoreReq.Node)
    (entered : Option (SeqNum × Nat)) (voting : Option Nat) :
    SameHLA (AbstractCoreReq.track node entered voting) node := by
  unfold AbstractCoreReq.track SameHLA
  cases entered <;> cases voting <;> dsimp only <;> (try split_ifs) <;>
    exact ⟨rfl, rfl, rfl⟩

theorem cr_learn_hla (pcall : AbstractCoreReq.PrivateCall) (node : AbstractCoreReq.Node)
    (tr : AbstractCoreReq.Transition Nonce) (evt : Event) (now : Time) :
    SameHLA (AbstractCoreReq.learn pcall node tr evt now) node := by
  unfold AbstractCoreReq.learn
  split
  · cases evt with
    | message msg _ => exact cr_adopt_hla _ _ _
    | _ => exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem crNode2_live (st : AbstractCoreReq.State) (dest : NodeID)
    (ctx : CoreReqAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractCoreReq.ExtraTransition) (node : AbstractCoreReq.Node)
    (size allotment : Nat) (h : AllocOk node size allotment) :
    let node2 := crNode2 st ⟨.local_ dest ctx l, abs⟩ node
    AllocOk node2 size allotment ∧
    (∀ k, k ∈ node2.held →
      k ∈ node.held ∧ k ∉ ctx.executed ∧ node2.held.get! k = node.held.get! k) ∧
    (∀ k, k ∈ node.held ∧ k ∉ ctx.executed → k ∈ node2.held) := by
  intro node2
  have hA := cr_adopt_hla node (ctx.newCertificate)
    (crNow st ⟨.local_ dest ctx l, abs⟩ node)
  obtain ⟨r1, r2, r3⟩ := cr_release_live _ (ctx.executed) size allotment
    (cr_alloc_same _ _ _ _ h hA)
  have e2 : SameHLA node2 (AbstractCoreReq.release
      (AbstractCoreReq.adopt node (ctx.newCertificate)
        (crNow st ⟨.local_ dest ctx l, abs⟩ node)) (ctx.executed)) := by
    simp only [node2, crNode2]
    split
    · simp only [AbstractCoreReq.unflight]; exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  have e1 := e2.1
  refine ⟨cr_alloc_same _ _ _ _ r1 e2, fun k hk => ?_, fun k hk => ?_⟩
  · rw [e1] at hk ⊢
    obtain ⟨x, y, z⟩ := r2 k hk
    rw [hA.1] at x z
    exact ⟨x, y, z⟩
  · rw [e1]; exact r3 k ⟨hA.1 ▸ hk.1, hk.2⟩

theorem crNode4_live (pcall : AbstractCoreReq.PrivateCall)
    (crypto : Cryptosystem Nonce) (st : AbstractCoreReq.State) (dest : NodeID)
    (ctx : CoreReqAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractCoreReq.ExtraTransition) (node : AbstractCoreReq.Node)
    (h : AllocOk (crNode2 st ⟨.local_ dest ctx l, abs⟩ node) st.extra.params.issuers
      st.extra.params.allotment) :
    let node2 := crNode2 st ⟨.local_ dest ctx l, abs⟩ node
    let node4 := crNode4 pcall crypto st ⟨.local_ dest ctx l, abs⟩ node
    let oc := AbstractCoreReq.offered pcall ctx
      (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l))
    let ok := AbstractCoreReq.AdmitOk st.extra.params node2 st.extra.params.issuers
      ctx.expected ctx.wellformed oc
    AllocOk node4 st.extra.params.issuers st.extra.params.allotment ∧
    (∀ k, k ∈ node4.held →
      (k ∈ node2.held ∧ node4.held.get! k = node2.held.get! k) ∨
      (ok ∧ ∃ c, oc = some c ∧ k = c.key)) ∧
    (∀ k, k ∈ node2.held → k ∈ node4.held) ∧
    (∀ c, oc = some c → ok → c.key ∈ node4.held ∧
      node4.held.get! c.key = (c.val, c.proof)) := by
  intro node2 node4 oc ok
  obtain ⟨a1, a2, a3, a4⟩ := cr_admit_live st.extra.params node2 st.extra.params.issuers
    ctx.expected ctx.wellformed oc (crNow st ⟨.local_ dest ctx l, abs⟩ node) h
  have e4 : SameHLA node4 (AbstractCoreReq.admit_ st.extra.params node2
      st.extra.params.issuers ctx.expected ctx.wellformed oc
      (crNow st ⟨.local_ dest ctx l, abs⟩ node)) := by
    have ht := cr_track_hla (AbstractCoreReq.mark
      (crNode3 pcall crypto st ⟨.local_ dest ctx l, abs⟩ node) (ctx.proposed))
      (ctx.entered) (ctx.voting)
    have hm := cr_mark_hla (crNode3 pcall crypto st ⟨.local_ dest ctx l, abs⟩ node)
      (ctx.proposed)
    have h3 : SameHLA (crNode3 pcall crypto st ⟨.local_ dest ctx l, abs⟩ node)
        (AbstractCoreReq.admit_ st.extra.params node2
          st.extra.params.issuers ctx.expected ctx.wellformed oc
          (crNow st ⟨.local_ dest ctx l, abs⟩ node)) := by
      unfold crNode3
      cases l with
      | interrupt => exact ⟨rfl, rfl, rfl⟩
      | _ => exact cr_learn_hla _ _ _ _ _
    exact ⟨ht.1.trans (hm.1.trans h3.1), ht.2.1.trans (hm.2.1.trans h3.2.1),
      ht.2.2.trans (hm.2.2.trans h3.2.2)⟩
  have e1 := e4.1
  refine ⟨cr_alloc_same _ _ _ _ a1 e4, fun k hk => ?_, fun k hk => ?_, fun c hc hok => ?_⟩
  · rw [e1] at hk ⊢; exact a2 k hk
  · rw [e1]; exact a3 k hk
  · rw [e1]; exact a4 c hc hok

theorem cr_install_live (node : AbstractCoreReq.Node)
    (installed : Option (SeqNum × CoreAPI.ExpectedQ)) (size allotment : Nat)
    (h : AllocOk node size allotment) :
    let n' := AbstractCoreReq.install node installed
    AllocOk n' size allotment ∧
    (∀ k, k ∈ n'.held → k ∈ node.held ∧ n'.held.get! k = node.held.get! k) := by
  rcases installed with _ | ⟨num, e⟩
  · exact ⟨h, fun k hk => ⟨hk, rfl⟩⟩
  · simp only [AbstractCoreReq.install]
    obtain ⟨r1, r2, -⟩ := cr_release_live
      { node with proposed := node.proposed.filter (fun n => n ≥ num),
                  inflight := node.inflight.filter
                    (fun k => decide (node.inflight.get! k ≥ num)) }
      (AbstractCoreReq.staleKeys node.arrivals e) size allotment
      (cr_alloc_same _ _ _ _ h ⟨rfl, rfl, rfl⟩)
    exact ⟨r1, fun k hk => ⟨(r2 k hk).1, (r2 k hk).2.2⟩⟩

theorem cr_live_held (pcall : AbstractCoreReq.PrivateCall)
    (crypto : Cryptosystem Nonce) (codec : Codec.Bytes AbstractCoreReq.Message)
    (st : AbstractCoreReq.State) (d : NodeID) (ctx : CoreReqAPI.Context)
    (ml : EnumeratedNetwork.LocalTransition Nonce)
    (ab : AbstractCoreReq.ExtraTransition) (mn : AbstractCoreReq.Node)
    (h2 : AllocOk mn st.extra.params.issuers st.extra.params.allotment) :
    let n' := AbstractCoreReq.nextNodeLocal pcall crypto codec st
      ⟨.local_ d ctx ml, ab⟩ mn
    (∀ k, k ∈ n'.held → (k ∈ mn.held ∧ n'.held.get! k = mn.held.get! k) ∨
      (∃ c, AbstractCoreReq.offered pcall ctx (EnumeratedNetwork.transitionEvent crypto
          (EnumeratedNetwork.Transition.local_ d ctx ml)) = some c ∧
        c.ok () = true ∧ k = c.key ∧ n'.held.get! k = (c.val, c.proof) ∧
        c.key.1 < st.extra.params.issuers ∧
        ctx.wellformed (ClientValueCodec.decode c.val).pay = true)) := by
  intro n'
  by_cases ht : (match ml with | .timeout _ => True | _ => False)
  · cases ml with
    | timeout t =>
      have hh : n'.held = mn.held := by
        simp only [n', AbstractCoreReq.nextNodeLocal]
        split_ifs <;> first | rfl | (simp only [AbstractCoreReq.suspect]; split_ifs <;> rfl)
      intro k hk
      rw [hh] at hk ⊢
      exact Or.inl ⟨hk, rfl⟩
    | _ => exact ht.elim
  · have hS := cr_step pcall crypto codec st ⟨.local_ d ctx ml, ab⟩ mn ht
    simp only at hS
    have hn' : n'.held = (AbstractCoreReq.install (AbstractCoreReq.raise
        (crNode4 pcall crypto st ⟨.local_ d ctx ml, ab⟩ mn) (ctx.certified))
        (ctx.installed ())).held := by
      simp only [n', hS]
    obtain ⟨a2, b2, -⟩ := crNode2_live st d ctx ml ab mn _ _ h2
    obtain ⟨a4, b4, -, d4⟩ := crNode4_live pcall crypto st d ctx ml ab mn a2
    obtain ⟨-, bi⟩ := cr_install_live (AbstractCoreReq.raise
      (crNode4 pcall crypto st ⟨.local_ d ctx ml, ab⟩ mn) (ctx.certified))
      (ctx.installed ()) _ _ (cr_alloc_same _ _ _ _ a4 ⟨AbstractCoreReq.raise_held _ _,
        AbstractCoreReq.raise_load _ _, AbstractCoreReq.raise_allocation _ _⟩)
    intro k hk
    rw [hn'] at hk ⊢
    obtain ⟨hk4, he4⟩ := bi k hk
    rw [AbstractCoreReq.raise_held] at hk4 he4
    rw [he4]
    rcases b4 k hk4 with ⟨hk2, he2⟩ | ⟨hok, c, hoc, rfl⟩
    · obtain ⟨hkm, -, he⟩ := b2 k hk2
      exact Or.inl ⟨hkm, he2.trans he⟩
    · right
      have hg := (d4 c hoc hok).2
      simp only [hoc, AbstractCoreReq.AdmitOk] at hok
      obtain ⟨hsz, -, -, hwf, -, -, hck⟩ := hok
      exact ⟨c, hoc, hck, rfl, hg, hsz, hwf⟩

end CRLive

end LeafStep
