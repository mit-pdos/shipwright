import Lib4.Core.Window.StepParts
import Lib4.Core.Window.SH
import Lib4.Core.Window.Kept
import Lib4.Core.Guards
import Framework.Std.Lemmas

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum ViewValue ViewProof ValueCertificate Counter)
open EnumeratedNetwork (Cryptosystem)
open Classical
open CoreWindow
open CoreKept

namespace CoreStep

theorem admit_keeps_aux
    (params : AbstractCore.Parameters) (node : AbstractCore.Node)
    (size : NodeID) (expected : CoreAPI.ExpectedQ)
    (wellformed : Runtime.Message → Bool) (oc : Option CoreAPI.Candidate)
    (now : Time) :
    let n := AbstractCore.admit_ params node size expected
      wellformed oc now
    n.epoch = node.epoch ∧ n.ecert = node.ecert ∧
      n.proposed = node.proposed := by
  unfold AbstractCore.admit_
  split
  · split <;> simp
  · simp

theorem gd_admit_keeps
    (params : AbstractCore.Parameters)
    (node : AbstractCore.Node) (size : NodeID)
    (expected : CoreAPI.ExpectedQ) (wellformed : Runtime.Message → Bool)
    (oc : Option CoreAPI.Candidate) (now : Time) :
    (AbstractCore.admit_ params node size expected wellformed oc now).time =
      node.time ∧
    (AbstractCore.admit_ params node size expected wellformed oc now).sent =
      node.sent ∧
    (AbstractCore.admit_ params node size expected wellformed oc now).suspected =
      node.suspected ∧
    (AbstractCore.admit_ params node size expected wellformed oc now).epoch =
      node.epoch := by
  simp only [AbstractCore.admit_]
  split
  · split <;> simp
  · simp

def heldOf (mn : AbstractCore.Node) (s : NodeID) :
    Finset CoreAPI.Key :=
  mn.held.keys.filter (fun k => k.1 = s)

def AllocOk (mn : AbstractCore.Node) (size allotment : Nat) : Prop :=
  (∀ k, k ∈ mn.held → k.1 < size) ∧
  (∀ s : NodeID, AbstractCore.allocation mn s = (heldOf mn s).card) ∧
  (∀ s : NodeID, AbstractCore.allocation mn s ≤ allotment) ∧
  mn.load = mn.held.keys.card

def ArrOk (mn : AbstractCore.Node) : Prop :=
  (∀ i : Nat, i < mn.arrivals.length → mn.arrivals[i]! ∈ mn.held) ∧
  (∀ k, k ∈ mn.held → k ∈ mn.arrivals) ∧
  (∀ i j : Nat, i < j ∧ j < mn.arrivals.length → mn.arrivals[i]! ≠
      mn.arrivals[j]!) ∧
  (∀ k, k ∈ mn.inflight → k ∈ mn.held)

def SnapsCover (node : AbstractCore.Node) (p : SeqNum) : Prop :=
  ∀ c : SeqNum, node.ledger.low < c ∧
    c ≤ node.ledger.exec ∧ p > 0 ∧ c % p = 0 → c ∈ node.snaps

theorem releaseNil (node : AbstractCore.Node) :
    AbstractCore.release node [] = node := by
  rw [AbstractCore.release]; simp

theorem releaseCons (node : AbstractCore.Node) (k : CoreAPI.Key)
    (keys : List CoreAPI.Key) :
    AbstractCore.release node (k :: keys) =
      AbstractCore.release (AbstractCore.releaseKey node k)
        keys := by
  rw [AbstractCore.release]; simp

theorem markNil (node : AbstractCore.Node) :
    AbstractCore.mark node [] = node := by
  rw [AbstractCore.mark]; simp

theorem markCons (node : AbstractCore.Node)
    (slot : SeqNum) (okey : Option CoreAPI.Key)
    (marks : List (SeqNum × Option CoreAPI.Key)) :
    AbstractCore.mark node ((slot, okey) :: marks) =
      AbstractCore.mark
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
             slots :=
                 if slot +
                 1 > node.slots then slot + 1 else node.slots }) marks := by
  rw [AbstractCore.mark]
  cases okey <;> simp

theorem release_bounds (node : AbstractCore.Node)
    (keys : List CoreAPI.Key) :
    let n' := AbstractCore.release node keys
    n'.top = node.top ∧ n'.slots = node.slots ∧ n'.epoch = node.epoch ∧
    n'.ecert = node.ecert ∧ n'.proposed = node.proposed := by
  induction keys generalizing node with
  | nil => simp [releaseNil]
  | cons k keys ih =>
    intro n'
    obtain ⟨a, b, c, d, e⟩ := ih (AbstractCore.releaseKey node k)
    have hk : (AbstractCore.releaseKey node k).top = node.top ∧
        (AbstractCore.releaseKey node k).slots = node.slots ∧
        (AbstractCore.releaseKey node k).epoch = node.epoch ∧
        (AbstractCore.releaseKey node k).ecert = node.ecert ∧
        (AbstractCore.releaseKey node k).proposed = node.proposed := by
      unfold AbstractCore.releaseKey; split <;> simp
    simp only [n', releaseCons]
    exact ⟨a.trans hk.1, b.trans hk.2.1, c.trans hk.2.2.1, d.trans hk.2.2.2.1,
      e.trans hk.2.2.2.2⟩

theorem mark_bounds (node : AbstractCore.Node)
    (marks : List (SeqNum × Option CoreAPI.Key)) :
    let n' := AbstractCore.mark node marks
    n'.top = node.top ∧ n'.epoch = node.epoch ∧ n'.slots ≥ node.slots ∧
      n'.ecert = node.ecert ∧
    (∀ k : Nat, k < marks.length → (marks[k]!).1 < n'.slots) := by
  induction marks generalizing node with
  | nil => simp [markNil]
  | cons m marks ih =>
    obtain ⟨slot, okey⟩ := m
    intro n'
    obtain ⟨n2, hn2, t1, t2, t3, t4, t5⟩ : ∃ n2 : AbstractCore.Node,
        AbstractCore.mark node ((slot, okey) :: marks) =
          AbstractCore.mark n2 marks ∧
        n2.top = node.top ∧ n2.epoch = node.epoch ∧ n2.slots ≥ node.slots ∧
        n2.ecert = node.ecert ∧ slot < n2.slots := by
      rw [markCons]
      refine ⟨_, rfl, ?_⟩
      cases okey with
      | none =>
        simp only [SeqNum] at *
        simp; split <;> omega
      | some k =>
        simp only [SeqNum] at *
        split <;> simp <;> split <;> omega
    obtain ⟨a, b, c, d, e⟩ := ih n2
    simp only [n', hn2]
    refine ⟨a.trans t1, b.trans t2, le_trans t3 c, d.trans t4, fun k hk => ?_⟩
    cases k with
    | zero =>
      simp only [SeqNum] at *
      simp; omega
    | succ k => simpa using e k (by simp at hk; omega)

theorem storeFrame (n : AbstractCore.Node) (f : Option (SeqNum × Nat ×
        ValueCertificate)) :
    let n' := AbstractCore.store n f
    n'.held = n.held ∧ n'.load = n.load ∧ n'.allocation = n.allocation ∧
      n'.top = n.top ∧
    n'.epoch = n.epoch ∧
    n'.sent = n.sent ∧ n'.slots = n.slots ∧ n'.ecert = n.ecert ∧
      n'.proposed = n.proposed ∧
    n'.arrivals = n.arrivals ∧ n'.inflight = n.inflight ∧
      n'.since = n.since := by
  unfold AbstractCore.store; split <;> (try split) <;> simp

theorem adoptFrame (n : AbstractCore.Node)
    (c : Option (Nat × ViewProof)) (now : Time) :
    let n' := AbstractCore.adopt n c now
    n'.held = n.held ∧ n'.load = n.load ∧ n'.allocation = n.allocation ∧
    n'.fetched = n.fetched ∧ n'.top ≥ n.top ∧
    (n.epoch ≤ n.top → n'.epoch ≤ n'.top) ∧
    n'.sent = n.sent ∧ n'.slots = n.slots ∧ n'.arrivals = n.arrivals ∧
    ((c.isSome = true ∧ c.get!.1 > n.epoch) → n'.top ≥ c.get!.1) := by
  unfold AbstractCore.adopt
  cases c with
  | none => simp
  | some c =>
    by_cases h : c.1 > n.epoch
    · simp only [h, ↓reduceIte]
      split_ifs <;> simp <;> omega
    · simp only [h, ↓reduceIte]; simp; omega

theorem unflightFrame (n : AbstractCore.Node) (slot : SeqNum) (okey :
    List AbstractCore.Key) :
    let n' := AbstractCore.unflight n slot okey
    n'.held = n.held ∧ n'.load = n.load ∧ n'.allocation = n.allocation ∧
    n'.fetched = n.fetched ∧ n'.top = n.top ∧
    n'.epoch = n.epoch ∧
    n'.sent = n.sent ∧ n'.slots = n.slots := by
  unfold AbstractCore.unflight; simp

theorem trackFrame (n : AbstractCore.Node) (entered : Option (SeqNum ×
    Nat)) (voting : Option Nat) :
    let n' := AbstractCore.track n entered voting
    n'.held = n.held ∧ n'.load = n.load ∧ n'.allocation = n.allocation ∧
    n'.fetched = n.fetched ∧ n'.top ≥ n.top ∧
    n'.epoch = n.epoch ∧
    n'.sent = n.sent ∧ n'.slots ≥ n.slots ∧
    (entered.isSome = true → n'.top ≥ entered.get!.2 ∧
        n'.slots > entered.get!.1) ∧
    (voting.isSome = true → n'.top ≥ voting.get!) := by
  unfold AbstractCore.track
  cases entered <;> cases voting <;> dsimp only <;> (try split_ifs) <;>
    refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl, ?_, ?_, ?_⟩ <;> simp <;>
    (try simp only [SeqNum, gt_iff_lt, not_lt] at *) <;> omega

theorem keepAnswerFrame {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (n : AbstractCore.Node)
    (size : NodeID) (tr : AbstractCore.Transition P2 Nonce)
    (evt : Event) :
    let n' := AbstractCore.keepAnswer pcall n size tr evt
    n'.held = n.held ∧ n'.load = n.load ∧ n'.allocation = n.allocation ∧
      n'.top = n.top ∧
    n'.epoch = n.epoch ∧
    n'.sent = n.sent ∧ n'.slots = n.slots := by
  unfold AbstractCore.keepAnswer
  split
  · cases evt with
    | message msg sigs =>
      dsimp only
      cases pcall.fetch msg with
      | none => simp
      | some fv => dsimp only; split <;> simp
    | _ => simp
  · simp

theorem learnFrame {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (n : AbstractCore.Node)
    (tr : AbstractCore.Transition P2 Nonce) (evt : Event) (now : Time) :
    let n' := AbstractCore.learn pcall n tr evt now
    n'.held = n.held ∧ n'.load = n.load ∧ n'.allocation = n.allocation ∧
    n'.fetched = n.fetched ∧ n'.top ≥ n.top ∧
    (n.epoch ≤ n.top → n'.epoch ≤ n'.top) ∧
    n'.sent = n.sent ∧ n'.slots = n.slots := by
  unfold AbstractCore.learn
  split
  · split
    · obtain ⟨a, b, c, d, e, f, g, h, -, -⟩ :=
          adoptFrame n (pcall.epochcert _) now
      exact ⟨a, b, c, d, e, f, g, h⟩
    · simp
  · simp

theorem admitFrame (params : AbstractCore.Parameters)
    (n : AbstractCore.Node) (size : NodeID)
    (expected : CoreAPI.ExpectedQ)
    (wellformed : Runtime.Message → Bool) (oc : Option CoreAPI.Candidate)
    (now : Time) :
    let n' := AbstractCore.admit_ params n size expected wellformed oc now
    n'.fetched = n.fetched ∧ n'.top = n.top ∧
    n'.epoch = n.epoch ∧
    n'.sent = n.sent ∧ n'.slots = n.slots := by
  unfold AbstractCore.admit_; split <;> (try split) <;> simp

theorem suspectFrame (n : AbstractCore.Node)
    (params : AbstractCore.Parameters) (size : NodeID)
    (expected : CoreAPI.ExpectedQ) (time : Time) :
    let n' := AbstractCore.suspect n params size expected time
    n'.held = n.held ∧ n'.load = n.load ∧ n'.allocation = n.allocation ∧
    n'.fetched = n.fetched ∧ n'.top = n.top ∧
    n'.epoch = n.epoch ∧
    n'.slots = n.slots := by
  unfold AbstractCore.suspect; split <;> simp

theorem mcNode2BoundsAux {P2 Nonce : Type} (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node) :
    let node2 := mcNode2 mst mtr node
    node2.top ≥ node.top ∧ node2.slots = node.slots ∧
      (node.epoch ≤ node.top → node2.epoch ≤ node2.top) := by
  unfold mcNode2
  split
  next ctx _ _ =>
    dsimp only
    obtain ⟨-, -, -, -, a5, a8, -, a10, -, -⟩ :=
      adoptFrame node (ctx.newCertificate) (mcNow mst mtr node)
    obtain ⟨-, -, -, s4, s7, -, s9, -⟩ := storeFrame
      (AbstractCore.adopt node (ctx.newCertificate)
          (mcNow mst mtr node)) (ctx.fetched)
    obtain ⟨r1, r2, r3, -, -⟩ := release_bounds (AbstractCore.store
      (AbstractCore.adopt node (ctx.newCertificate)
          (mcNow mst mtr node))
      (ctx.fetched)) (ctx.executed)
    split
    · obtain ⟨-, -, -, -, u5, u8, -, u10⟩ :=
        unflightFrame (AbstractCore.release (AbstractCore.store
          (AbstractCore.adopt node (ctx.newCertificate)
              (mcNow mst mtr node))
          (ctx.fetched)) (ctx.executed)) (ctx.decided).get!.1
            (ctx.decided).get!.2
      refine
          ⟨by omega, u10.trans (r2.trans (s9.trans a10)),
               fun h => by have := a8 h; omega⟩
    · refine
          ⟨by omega, r2.trans (s9.trans a10), fun h => by have := a8 h; omega⟩
  · exact ⟨le_refl _, rfl, id⟩

theorem mcTimeoutAux {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (dest : NodeID) (ctx : CoreAPI.Context) (t : Time)
    (hb : mtr.base = .local_ dest ctx (.timeout t)) :
    let n' := AbstractCore.nextNodeLocal pcall crypto codec mst mtr node
    n'.held = node.held ∧ n'.load = node.load ∧
      n'.allocation = node.allocation ∧
    n'.fetched = node.fetched ∧ n'.top = node.top ∧
      n'.epoch = node.epoch ∧
      n'.slots = node.slots := by
  intro n'
  simp only [n']
  unfold AbstractCore.nextNodeLocal
  rw [hb]
  dsimp only
  split
  · simp
  · obtain ⟨a1, a2, a3, a4, a5, a8, a9⟩ :=
      suspectFrame node mst.extra.params
      mst.nodes.length ctx.expected (if t > node.time then t else node.time)
    exact ⟨a1, a2, a3, a4, a5, a8, a9⟩

theorem mcNode2_bounds {P2 Nonce : Type} (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with | .local_ _ _ _ => True | .global _ => False) :
    let node2 := mcNode2 mst mtr node
    node2.top ≥ node.top ∧ node2.slots = node.slots ∧
      (node.epoch ≤ node.top → node2.epoch ≤ node2.top) := by
  have _ := h1
  exact mcNode2BoundsAux mst mtr node

theorem countFrame {P2 : Type} (pcall : AbstractCore.PrivateCall P2)
    (priv : P2) (params : AbstractCore.Parameters) (size : NodeID)
    (n : AbstractCore.Node) (evt : Event) :
    let n' := AbstractCore.count pcall priv params size n evt
    n'.top = n.top ∧ n'.slots = n.slots ∧ n'.epoch = n.epoch := by
  unfold AbstractCore.count
  cases AbstractCore.countedVote pcall priv params size n evt <;> simp

theorem mcNode3_bounds {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2)
    (crypto : Cryptosystem Nonce) (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with | .local_ _ _ _ => True | .global _ => False) :
    let node2 := mcNode2 mst mtr node
    let node3 := mcNode3 pcall crypto mst mtr node
    node3.top ≥ node2.top ∧ node3.slots = node2.slots ∧
      (node2.epoch ≤ node2.top → node3.epoch ≤ node3.top) := by
  have _ := h1
  intro node2 node3
  simp only [node3, node2]
  unfold mcNode3
  split
  next dest ctx l _ =>
    dsimp only
    obtain ⟨-, a2, a5, -, a7⟩ :=
      admitFrame mst.extra.params
        (mcNode2 mst mtr node) mst.extra.params.issuers ctx.expected ctx.wellformed
        (AbstractCore.offered pcall ctx
          (EnumeratedNetwork.transitionEvent crypto mtr.base))
        (mcNow mst mtr node)
    split
    · exact ⟨by omega, a7, fun h => by omega⟩
    · obtain ⟨-, -, -, -, l5, l8, -, l10⟩ := learnFrame pcall
        (AbstractCore.admit_ mst.extra.params
          (mcNode2 mst mtr node) mst.extra.params.issuers ctx.expected ctx.wellformed
          (AbstractCore.offered pcall ctx
            (EnumeratedNetwork.transitionEvent crypto mtr.base))
          (mcNow mst mtr node))
        mtr (EnumeratedNetwork.transitionEvent crypto mtr.base) (mcNow mst mtr node)
      obtain ⟨-, -, -, k4, k7, -, k9⟩ := keepAnswerFrame pcall
        (AbstractCore.learn pcall
          (AbstractCore.admit_ mst.extra.params
            (mcNode2 mst mtr node) mst.extra.params.issuers ctx.expected ctx.wellformed
            (AbstractCore.offered pcall ctx
              (EnumeratedNetwork.transitionEvent crypto mtr.base))
            (mcNow mst mtr node))
          mtr (EnumeratedNetwork.transitionEvent crypto mtr.base) (mcNow mst mtr node))
        mst.nodes.length mtr (EnumeratedNetwork.transitionEvent crypto mtr.base)
      obtain ⟨c1, c2, c3⟩ :=
        countFrame pcall mst.extra.priv mst.extra.params mst.nodes.length
        (AbstractCore.keepAnswer pcall (AbstractCore.learn pcall
            (AbstractCore.admit_ mst.extra.params
              (mcNode2 mst mtr node) mst.extra.params.issuers ctx.expected ctx.wellformed
              (AbstractCore.offered pcall ctx
                (EnumeratedNetwork.transitionEvent crypto mtr.base))
              (mcNow mst mtr node))
            mtr (EnumeratedNetwork.transitionEvent crypto mtr.base) (mcNow mst mtr node))
          mst.nodes.length mtr (EnumeratedNetwork.transitionEvent crypto mtr.base))
        (EnumeratedNetwork.transitionEvent crypto mtr.base)
      refine ⟨by omega, c2.trans (k9.trans (l10.trans a7)), fun h => ?_⟩
      have := l8 (by omega)
      omega
  next hb =>
    unfold mcNode2; rw [hb]
    exact ⟨le_refl _, rfl, id⟩

theorem mcNode4_bounds {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2)
    (crypto : Cryptosystem Nonce) (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with | .local_ _ _ _ => True | .global _ => False) :
    let node3 := mcNode3 pcall crypto mst mtr node
    let node4 := mcNode4 pcall crypto mst mtr node
    node4.top ≥ node3.top ∧ node4.slots ≥ node3.slots ∧
      node4.epoch = node3.epoch := by
  have _ := h1
  intro node3 node4
  simp only [node3, node4]
  unfold mcNode4
  split
  next ctx _ _ =>
    obtain ⟨m1, m2, m3, -, -⟩ :=
        mark_bounds (mcNode3 pcall crypto mst mtr node) (ctx.proposed)
    obtain ⟨-, -, -, -, t5, t8, -, t10, -, -⟩ := trackFrame
      (AbstractCore.mark (mcNode3 pcall crypto mst mtr node)
          (ctx.proposed))
      (ctx.entered) (ctx.voting)
    exact ⟨by omega, le_trans m3 t10, t8.trans m2⟩
  next hb =>
    unfold mcNode3; rw [hb]
    exact ⟨le_refl _, le_refl _, rfl⟩

theorem alloc_same (a b : AbstractCore.Node) (size allotment : Nat)
    (h1 : AllocOk a size allotment)
    (h2 : b.held = a.held ∧ b.load = a.load ∧ b.allocation = a.allocation) :
    AllocOk b size allotment := by
  have hA : ∀ s, AbstractCore.allocation b s =
      AbstractCore.allocation a s := by
    intro s; unfold AbstractCore.allocation; rw [h2.2.2]
  have hH : ∀ s, heldOf b s = heldOf a s := by intro s; unfold heldOf; rw [h2.1]
  obtain ⟨a1, a2, a3, a4⟩ := h1
  refine ⟨fun k hk => a1 k (h2.1 ▸ hk), fun s => by rw [hA, hH]; exact a2 s,
    fun s => by rw [hA]; exact a3 s, by rw [h2.2.1, h2.1]; exact a4⟩

theorem allocationEq (n : AbstractCore.Node) (s : NodeID) :
    AbstractCore.allocation n s = (n.allocation.get? s).getD 0 := by
  unfold AbstractCore.allocation
  split
  · rename_i h; rw [Dafny.Map.get_eq_get? _ _ h]; rfl
  · rename_i h; rw [(Dafny.Map.get?_eq_none_iff _ _).2 h]; rfl

theorem releaseKey_live (node : AbstractCore.Node)
    (key : CoreAPI.Key)
    (size allotment : Nat) (h : AllocOk node size allotment) :
    let n' := AbstractCore.releaseKey node key
    AllocOk n' size allotment ∧
    n'.held.keys = node.held.keys \ {key} ∧
    (∀ k, k ∈ n'.held → n'.held.get! k = node.held.get! k) ∧
    n'.fetched = node.fetched ∧ n'.top = node.top ∧
      n'.epoch = node.epoch ∧ n'.sent = node.sent := by
  intro n'
  by_cases hk : key ∈ node.held
  · have hn' : n' = { node with
        held := node.held.erase key,
        arrivals := CoreAPI.remove node.arrivals key,
        inflight := node.inflight.erase key,
        since := node.since.erase key,
        load := if node.load > 0 then node.load - 1 else 0,
        allocation := node.allocation.insert key.1
          (if AbstractCore.allocation node key.1 > 0 then
            AbstractCore.allocation node key.1 - 1 else 0) } := by
      simp only [n', AbstractCore.releaseKey, hk, ↓reduceIte]
    rw [hn']
    obtain ⟨a1, a2, a3, a4⟩ := h
    have hkeys : (node.held.erase key).keys = node.held.keys.erase key :=
      Dafny.Map.keys_erase _ _
    have hkin : key ∈ node.held.keys := by simpa using hk
    have hcard : (node.held.keys.erase key).card + 1 = node.held.keys.card :=
      Finset.card_erase_add_one hkin
    have hkin2 :
        key ∈ node.held.keys.filter (fun k => k.1 = key.1) := by simp [hkin]
    unfold heldOf at a2
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, rfl, rfl, rfl, rfl⟩
    · intro k hk'
      simp only [Dafny.Map.mem_erase] at hk'
      exact a1 k hk'.2
    · intro s
      rw [allocationEq, Dafny.Map.get?_insert_eq]
      show _ = ((node.held.erase key).keys.filter (fun k => k.1 = s)).card
      rw [hkeys, Finset.filter_erase]
      split
      · rename_i hs; subst hs
        rw [Finset.card_erase_of_mem hkin2, ← a2 key.1]
        simp only [Option.getD_some]; split_ifs <;> omega
      next hs =>
        rw [← allocationEq, a2 s]
        congr 1
        rw [Finset.erase_eq_of_notMem]
        simp; intro _ h'; exact hs h'.symm
    · intro s
      rw [allocationEq]
      rw [Dafny.Map.get?_insert_eq]
      split
      · simp; have := a3 key.1; split_ifs <;> omega
      · rw [← allocationEq]; exact a3 s
    · simp only [hkeys]; split_ifs <;> omega
    · simp only [hkeys]; ext x; simp [Finset.mem_sdiff, and_comm]
    · intro k hk'
      simp only [Dafny.Map.mem_erase] at hk'
      exact Dafny.Map.get!_erase_of_ne _ _ _ hk'.1
  · have hn' : n' = node := by
      simp only [n', AbstractCore.releaseKey, hk, ↓reduceIte]
    rw [hn']
    refine ⟨h, ?_, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
    ext x; simp only [Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · intro hx; refine ⟨hx, fun e => ?_⟩; subst e; simp at hx; exact hk hx
    · exact fun h => h.1

theorem release_live (node : AbstractCore.Node)
    (keys : List CoreAPI.Key)
    (size allotment : Nat) (h : AllocOk node size allotment) :
    let n' := AbstractCore.release node keys
    AllocOk n' size allotment ∧
    (∀ k, k ∈ n'.held → k ∈ node.held ∧ k ∉ keys ∧ n'.held.get! k =
        node.held.get! k) ∧
    (∀ k, k ∈ node.held ∧ k ∉ keys → k ∈ n'.held) ∧
    n'.fetched = node.fetched ∧ n'.top = node.top ∧
      n'.epoch = node.epoch ∧ n'.sent = node.sent := by
  induction keys generalizing node with
  | nil =>
    intro n'
    have hn : n' = node := releaseNil node
    rw [hn]
    exact ⟨h, fun k hk => ⟨hk, by simp, rfl⟩, fun k hk => hk.1, rfl, rfl,
        rfl, rfl⟩
  | cons key keys ih =>
    obtain ⟨k1, k2, k3, k4, k5, k8, k9⟩ :=
        releaseKey_live node key size allotment h
    obtain ⟨r1, r2, r3, r4, r5, r8, r9⟩ :=
      ih (AbstractCore.releaseKey node key) k1
    simp only [releaseCons]
    have memk : ∀ k, k ∈ (AbstractCore.releaseKey node key).held ↔
        k ∈ node.held ∧ k ≠ key := by
      intro k
      rw [← Dafny.Map.mem_keys, k2, Finset.mem_sdiff, Dafny.Map.mem_keys,
          Finset.mem_singleton]
    refine ⟨r1, fun k hk => ?_, fun k hk => ?_, r4.trans k4,
      r5.trans k5, r8.trans k8, r9.trans k9⟩
    · obtain ⟨a, b, c⟩ := r2 k hk
      obtain ⟨a', b'⟩ := (memk k).1 a
      refine ⟨a', ?_, c.trans (k3 k a)⟩
      simp only [List.mem_cons, not_or]; exact ⟨b', b⟩
    · simp only [List.mem_cons, not_or] at hk
      exact r3 k ⟨(memk k).2 ⟨hk.1, hk.2.1⟩, hk.2.2⟩

theorem mark_live (node : AbstractCore.Node)
    (marks : List (SeqNum × Option CoreAPI.Key)) :
    let n' := AbstractCore.mark node marks
    n'.held = node.held ∧ n'.load = node.load ∧
      n'.allocation = node.allocation ∧
    n'.fetched = node.fetched ∧ n'.top = node.top ∧
      n'.epoch = node.epoch ∧ n'.sent = node.sent := by
  induction marks generalizing node with
  | nil => simp [markNil]
  | cons m marks ih =>
    obtain ⟨slot, okey⟩ := m
    simp only [markCons]
    cases okey with
    | none =>
      obtain ⟨a1, a2, a3, a4, a5, a8, a9⟩ := ih { node with
        proposed := node.proposed ∪ {slot},
        slots := if slot + 1 > node.slots then slot + 1 else node.slots }
      exact ⟨a1, a2, a3, a4, a5, a8, a9⟩
    | some k =>
      simp only
      split
      · obtain ⟨a1, a2, a3, a4, a5, a8, a9⟩ := ih { node with
          proposed := node.proposed ∪ {slot},
          slots := if slot + 1 > node.slots then slot + 1 else node.slots,
          inflight := node.inflight.insert k slot }
        exact ⟨a1, a2, a3, a4, a5, a8, a9⟩
      · obtain ⟨a1, a2, a3, a4, a5, a8, a9⟩ := ih { node with
          proposed := node.proposed ∪ {slot},
          slots := if slot + 1 > node.slots then slot + 1 else node.slots }
        exact ⟨a1, a2, a3, a4, a5, a8, a9⟩

theorem admit_live
    (params : AbstractCore.Parameters)
    (node : AbstractCore.Node) (size : NodeID)
    (expected : CoreAPI.ExpectedQ) (wellformed : Runtime.Message → Bool)
    (oc : Option CoreAPI.Candidate) (now : Time)
    (h : AllocOk node size params.allotment) :
    let n' := AbstractCore.admit_ params node size expected wellformed oc now
    let ok := AbstractCore.AdmitOk params node size expected wellformed oc
    AllocOk n' size params.allotment ∧
    (∀ k, k ∈ n'.held → (k ∈ node.held ∧ n'.held.get! k = node.held.get! k) ∨
      (ok ∧ ∃ c, oc = some c ∧ k = c.key)) ∧
    (∀ k, k ∈ node.held → k ∈ n'.held) ∧
    (∀ c, oc = some c → ok → c.key ∈ n'.held ∧
      n'.held.get! c.key = (c.val, c.proof)) ∧
    n'.fetched = node.fetched ∧ n'.top = node.top ∧
        n'.epoch = node.epoch := by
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
            (AbstractCore.allocation node c.key.1 + 1) } := by
        simp only [n', AbstractCore.admit_, hok2, ↓reduceIte]
      rw [hn']
      have hok' := hok
      simp only [ok, AbstractCore.AdmitOk] at hok'
      obtain ⟨hsz, hnot, -, -, -, hal, -⟩ := hok'
      set key := c.key with hkey
      obtain ⟨a1, a2, a3, a4⟩ := h
      unfold heldOf at a2
      have hkeys :
          (node.held.insert key (c.val, c.proof)).keys =
            insert key node.held.keys :=
        Dafny.Map.keys_insert _ _ _
      have hnk : key ∉ node.held.keys := by simpa using hnot
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, rfl, rfl, rfl⟩
      · intro k hk
        simp only [Dafny.Map.mem_insert] at hk
        rcases hk with rfl | hk
        · exact hsz
        · exact a1 k hk
      · intro s
        rw [allocationEq, Dafny.Map.get?_insert_eq]
        show _ = (Finset.filter (fun k => k.1 = s)
            (node.held.insert key _).keys).card
        rw [hkeys, Finset.filter_insert]
        split
        · rename_i hs; subst hs
          rw [ite_eq_left rfl, Finset.card_insert_of_notMem (by simp [hnk]),
              ← a2]
          rfl
        next hs => rw [ite_eq_right (fun e => hs e.symm), ← allocationEq, a2 s]
      · intro s
        rw [allocationEq, Dafny.Map.get?_insert_eq]
        split
        · rename_i hs; subst hs; simp only [Option.getD_some]; omega
        · rw [← allocationEq]; exact a3 s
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
    | none => exact absurd hok (by simp [ok, AbstractCore.AdmitOk])
  · have hn' : n' =
        node := by simp only [n', AbstractCore.admit_, hok2, ↓reduceIte]
    rw [hn']
    exact ⟨h, fun k hk => Or.inl ⟨hk, rfl⟩, fun k hk => hk,
      fun _ _ h' => absurd h' hok, rfl, rfl, rfl⟩

theorem storeFetchedOnly (a b : AbstractCore.Node) (f : Option
        (SeqNum × Nat × ValueCertificate))
    (h : a.fetched = b.fetched) (hl : a.ledger = b.ledger) :
    (AbstractCore.store a f).fetched =
      (AbstractCore.store b f).fetched := by
  unfold AbstractCore.store
  cases f with
  | none => simpa using h
  | some f => simp only; rw [h, hl]; split <;> simp [h]

theorem mcLive2Aux {P2 Nonce : Type} (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (dest : NodeID) (ctx : CoreAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : mtr.base = .local_ dest ctx l)
    (h2 : AllocOk node mst.extra.params.issuers mst.extra.params.allotment) :
    let node2 := mcNode2 mst mtr node
    AllocOk node2 mst.extra.params.issuers mst.extra.params.allotment ∧
    (∀ k, k ∈ node2.held →
      k ∈ node.held ∧ k ∉ ctx.executed ∧
        node2.held.get! k = node.held.get! k) ∧
    (∀ k, k ∈ node.held ∧ k ∉ ctx.executed → k ∈ node2.held) ∧
    node2.fetched = (AbstractCore.store node (ctx.fetched)).fetched ∧
    (ctx.executed = [] → node2.held = node.held ∧ node2.load = node.load ∧
        node2.allocation = node.allocation) ∧
    node2.top ≥ node.top ∧
    ((ctx.newCertificate).isSome = true ∧
      (ctx.newCertificate).get!.1 > node.epoch →
      node2.top ≥ (ctx.newCertificate).get!.1) ∧
    node2.sent = node.sent := by
  intro node2
  have e2 : node2 =
      (let n1 := AbstractCore.release (AbstractCore.store
          (AbstractCore.adopt node (ctx.newCertificate)
              (mcNow mst mtr node))
          (ctx.fetched)) (ctx.executed)
       if (ctx.decided).isSome then
         AbstractCore.unflight n1 (ctx.decided).get!.1
             (ctx.decided).get!.2
       else n1) := by
    simp only [node2]; unfold mcNode2; rw [hb]
  obtain ⟨a1, a2, a3, a4, a5, -, a9, -, -, a12⟩ :=
    adoptFrame node (ctx.newCertificate) (mcNow mst mtr node)
  obtain ⟨s1, s2, s3, s4, -, s8, -⟩ := storeFrame
    (AbstractCore.adopt node (ctx.newCertificate)
        (mcNow mst mtr node)) (ctx.fetched)
  have hA0 := alloc_same node (AbstractCore.store
    (AbstractCore.adopt node (ctx.newCertificate)
        (mcNow mst mtr node))
    (ctx.fetched)) _ _ h2 ⟨s1.trans a1, s2.trans a2, s3.trans a3⟩
  obtain ⟨r1, r2, r3, r4, r5, -, r9⟩ :=
    release_live (AbstractCore.store
    (AbstractCore.adopt node (ctx.newCertificate)
        (mcNow mst mtr node))
    (ctx.fetched)) (ctx.executed) _ _ hA0
  have hf : (AbstractCore.store
      (AbstractCore.adopt node (ctx.newCertificate)
          (mcNow mst mtr node))
      (ctx.fetched)).fetched =
        (AbstractCore.store node (ctx.fetched)).fetched :=
    storeFetchedOnly _ _ _ a4 (by
      unfold AbstractCore.adopt; split
      · split <;> rfl
      · rfl)
  have hheld : (AbstractCore.store
      (AbstractCore.adopt node (ctx.newCertificate)
          (mcNow mst mtr node))
      (ctx.fetched)).held = node.held := s1.trans a1
  have key : ∀ n2 : AbstractCore.Node,
      n2.held = (AbstractCore.release (AbstractCore.store
          (AbstractCore.adopt node (ctx.newCertificate)
              (mcNow mst mtr node))
          (ctx.fetched)) (ctx.executed)).held →
      n2.load = (AbstractCore.release (AbstractCore.store
          (AbstractCore.adopt node (ctx.newCertificate)
              (mcNow mst mtr node))
          (ctx.fetched)) (ctx.executed)).load →
      n2.allocation = (AbstractCore.release (AbstractCore.store
          (AbstractCore.adopt node (ctx.newCertificate)
              (mcNow mst mtr node))
          (ctx.fetched)) (ctx.executed)).allocation →
      n2.fetched = (AbstractCore.release (AbstractCore.store
          (AbstractCore.adopt node (ctx.newCertificate)
              (mcNow mst mtr node))
          (ctx.fetched)) (ctx.executed)).fetched →
      n2.top = (AbstractCore.release (AbstractCore.store
          (AbstractCore.adopt node (ctx.newCertificate)
              (mcNow mst mtr node))
          (ctx.fetched)) (ctx.executed)).top →
      n2.sent = (AbstractCore.release (AbstractCore.store
          (AbstractCore.adopt node (ctx.newCertificate)
              (mcNow mst mtr node))
          (ctx.fetched)) (ctx.executed)).sent →
      AllocOk n2 mst.extra.params.issuers mst.extra.params.allotment ∧
      (∀ k, k ∈ n2.held →
        k ∈ node.held ∧ k ∉ ctx.executed ∧
          n2.held.get! k = node.held.get! k) ∧
      (∀ k, k ∈ node.held ∧ k ∉ ctx.executed → k ∈ n2.held) ∧
      n2.fetched = (AbstractCore.store node (ctx.fetched)).fetched ∧
      (ctx.executed = [] → n2.held = node.held ∧ n2.load = node.load ∧
          n2.allocation = node.allocation) ∧
      n2.top ≥ node.top ∧
      ((ctx.newCertificate).isSome = true ∧
        (ctx.newCertificate).get!.1 > node.epoch →
        n2.top ≥ (ctx.newCertificate).get!.1) ∧
      n2.sent = node.sent := by
    intro n2 b1 b2 b3 b4 b5 b8
    refine ⟨alloc_same _ _ _ _ r1 ⟨b1, b2, b3⟩, fun k hk => ?_, fun k hk => ?_,
      ?_, fun he => ?_, ?_, fun hc => ?_, ?_⟩
    · rw [b1] at hk ⊢
      obtain ⟨x, y, z⟩ := r2 k hk
      exact ⟨hheld ▸ x, y, z.trans (by rw [hheld])⟩
    · rw [b1]; exact r3 k ⟨hheld ▸ hk.1, hk.2⟩
    · rw [b4, r4, hf]
    · have hr : AbstractCore.release (AbstractCore.store
          (AbstractCore.adopt node (ctx.newCertificate)
              (mcNow mst mtr node))
          (ctx.fetched)) (ctx.executed) = AbstractCore.store
          (AbstractCore.adopt node (ctx.newCertificate)
              (mcNow mst mtr node))
          (ctx.fetched) := by rw [he, releaseNil]
      rw [hr] at b1 b2 b3
      exact ⟨b1.trans hheld, b2.trans (s2.trans a2), b3.trans (s3.trans a3)⟩
    · rw [b5, r5, s4]; exact a5
    · rw [b5, r5, s4]; exact a12 hc
    · rw [b8, r9, s8, a9]
  rw [e2]
  dsimp only
  split
  · obtain ⟨u1, u2, u3, u4, u5, -, u9, -⟩ := unflightFrame
      (AbstractCore.release (AbstractCore.store
        (AbstractCore.adopt node (ctx.newCertificate)
            (mcNow mst mtr node))
        (ctx.fetched)) (ctx.executed)) (ctx.decided).get!.1
          (ctx.decided).get!.2
    exact key _ u1 u2 u3 u4 u5 u9
  · exact key _ rfl rfl rfl rfl rfl rfl

theorem mc_live3 {P2 Nonce : Type} (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with | .local_ _ _ _ => True | .global _ => False)
    (h2 : AllocOk node mst.extra.params.issuers mst.extra.params.allotment) :
    match mtr.base with
    | .local_ _ ctx _ =>
      let node2 := mcNode2 mst mtr node
      AllocOk node2 mst.extra.params.issuers mst.extra.params.allotment ∧
      (∀ k, k ∈ node2.held →
        k ∈ node.held ∧ k ∉ ctx.executed ∧
          node2.held.get! k = node.held.get! k) ∧
      (∀ k, k ∈ node.held ∧ k ∉ ctx.executed → k ∈ node2.held) ∧
      node2.fetched =
          (AbstractCore.store node (ctx.fetched)).fetched ∧
      (ctx.executed = [] → node2.held = node.held ∧ node2.load = node.load ∧
          node2.allocation = node.allocation) ∧
      node2.top ≥ node.top ∧
      ((ctx.newCertificate).isSome = true ∧
        (ctx.newCertificate).get!.1 > node.epoch →
        node2.top ≥ (ctx.newCertificate).get!.1) ∧
      node2.sent = node.sent
    | .global _ => True := by
  have _ := h1
  clear h1
  cases hb : mtr.base with
  | global g => trivial
  | local_ dest ctx l =>
    simp only
    exact mcLive2Aux mst mtr node dest ctx l hb h2

theorem keepAnswerFetched {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2)
    (n : AbstractCore.Node) (size : NodeID)
    (tr : AbstractCore.Transition P2 Nonce) (evt : Event)
    (dest : NodeID) (ctx : CoreAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce) (hb : tr.base = .local_ dest ctx l) :
    let n' := AbstractCore.keepAnswer pcall n size tr evt
    let f := match evt with
      | .message msg _ => pcall.fetch msg
      | _ => none
    (∀ m, m ∈ n.fetched → m ∈ n'.fetched ∧ n'.fetched.get! m =
        n.fetched.get! m) ∧
    (∀ m, m ∈ n'.fetched ∧ m ∉ n.fetched →
      f.isSome = true ∧ f.get!.1 < size ∧ m = f.get!.2 ∧
      (ctx.decisionOf m).isSome = true ∧ n'.fetched.get! m =
        (ctx.decisionOf m).get!) := by
  intro n' f
  have e : n' = (match f with
      | some fv =>
        if fv.1 < size ∧ fv.2 ≥ n.ledger.low ∧ fv.2 ∉ n.fetched ∧
            (ctx.decisionOf fv.2).isSome = true then
          { n with fetched := n.fetched.insert fv.2 (ctx.decisionOf fv.2).get! }
        else n
      | none => n) := by
    simp only [n', AbstractCore.keepAnswer, hb]; rfl
  rw [e]
  cases hf : f with
  | none => exact ⟨fun m hm => ⟨hm, rfl⟩, fun m hm => absurd hm.1 hm.2⟩
  | some fv =>
    simp only
    split
    next hc =>
      refine ⟨fun m hm => ⟨by simp [hm], ?_⟩, fun m hm => ?_⟩
      · rw [Dafny.Map.get!_insert]
        rw [ite_eq_right (fun h : m = fv.2 => hc.2.2.1 (h ▸ hm))]
      · obtain ⟨hm1, hm2⟩ := hm
        simp only [Dafny.Map.mem_insert] at hm1
        have hmm : m = fv.2 := hm1.resolve_right hm2
        subst hmm
        refine ⟨rfl, hc.1, rfl, hc.2.2.2, ?_⟩
        rw [Dafny.Map.get!_insert, ite_eq_left rfl]
    · exact ⟨fun m hm => ⟨hm, rfl⟩, fun m hm => absurd hm.1 hm.2⟩

theorem countFrame2 {P2 : Type} (pcall : AbstractCore.PrivateCall P2)
    (priv : P2) (params : AbstractCore.Parameters) (size : NodeID)
    (n : AbstractCore.Node) (evt : Event) :
    let n' := AbstractCore.count pcall priv params size n evt
    n'.held = n.held ∧ n'.load = n.load ∧ n'.allocation = n.allocation ∧
    n'.fetched = n.fetched ∧ n'.top = n.top ∧ n'.sent = n.sent := by
  unfold AbstractCore.count
  cases AbstractCore.countedVote pcall priv params size n evt <;> simp

theorem mc_live4 {P2 Nonce : Type} (pcall : AbstractCore.PrivateCall P2)
    (crypto : Cryptosystem Nonce) (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with | .local_ _ _ _ => True | .global _ => False)
    (h2 : AllocOk (mcNode2 mst mtr node) mst.extra.params.issuers
        mst.extra.params.allotment) :
    match mtr.base with
    | .local_ _ ctx l =>
      let node2 := mcNode2 mst mtr node
      let node4 := mcNode4 pcall crypto mst mtr node
      let evt := EnumeratedNetwork.transitionEvent crypto mtr.base
      let isInterrupt : Prop := match l with | .interrupt => True | _ => False
      let oc := AbstractCore.offered pcall ctx evt
      let ok := AbstractCore.AdmitOk mst.extra.params node2
          mst.extra.params.issuers ctx.expected ctx.wellformed oc
      let f := match evt with
        | .message msg _ => pcall.fetch msg
        | _ => none
      AllocOk node4 mst.extra.params.issuers mst.extra.params.allotment ∧
      (∀ k, k ∈ node4.held →
        (k ∈ node2.held ∧ node4.held.get! k = node2.held.get! k) ∨
        (ok ∧ ∃ c, oc = some c ∧ k = c.key)) ∧
      (∀ k, k ∈ node2.held → k ∈ node4.held) ∧
      (∀ c, oc = some c → ok → c.key ∈ node4.held ∧
        node4.held.get! c.key = (c.val, c.proof)) ∧
      (∀ m, m ∈ node2.fetched → m ∈ node4.fetched ∧ node4.fetched.get! m =
          node2.fetched.get! m) ∧
      (∀ m, m ∈ node4.fetched ∧ m ∉ node2.fetched →
        ¬ isInterrupt ∧ f.isSome = true ∧
          f.get!.1 < mst.nodes.length ∧ m = f.get!.2 ∧
        (ctx.decisionOf m).isSome = true ∧ node4.fetched.get! m =
          (ctx.decisionOf m).get!) ∧
      node4.top ≥ node2.top ∧
      ((ctx.entered).isSome = true → node4.top ≥ (ctx.entered).get!.2) ∧
      node4.sent = node2.sent
    | .global _ => True := by
  have _ := h1
  clear h1
  cases hb : mtr.base with
  | global g => trivial
  | local_ id ctx l =>
    simp only
    have e4 : mcNode4 pcall crypto mst mtr node = AbstractCore.track
        (AbstractCore.mark (mcNode3 pcall crypto mst mtr node)
            (ctx.proposed))
        (ctx.entered) (ctx.voting) := by
      unfold mcNode4; rw [hb]
    obtain ⟨m1, m2, m3, m4, m5, -, m9⟩ :=
      mark_live (mcNode3 pcall crypto mst mtr node) (ctx.proposed)
    obtain ⟨t1, t2, t3, t4, t5, -, t9, -, t11, -⟩ := trackFrame
      (AbstractCore.mark (mcNode3 pcall crypto mst mtr node)
          (ctx.proposed))
      (ctx.entered) (ctx.voting)
    rw [e4]
    generalize AbstractCore.track
        (AbstractCore.mark (mcNode3 pcall crypto mst mtr node)
            (ctx.proposed))
        (ctx.entered) (ctx.voting) = N4 at *
    generalize AbstractCore.mark (mcNode3 pcall crypto mst mtr node)
      (ctx.proposed) = NM at *
    have h4h : N4.held = (mcNode3 pcall crypto mst mtr node).held := t1.trans m1
    have h4l : N4.load = (mcNode3 pcall crypto mst mtr node).load := t2.trans m2
    have h4a : N4.allocation = (mcNode3 pcall crypto mst mtr node).allocation :=
        t3.trans m3
    have h4f : N4.fetched = (mcNode3 pcall crypto mst mtr node).fetched :=
        t4.trans m4
    have h4t : N4.top ≥ (mcNode3 pcall crypto mst mtr node).top := by
      rw [← m5]; exact t5
    have h4e : N4.sent = (mcNode3 pcall crypto mst mtr node).sent := t9.trans m9
    have h4n : (ctx.entered).isSome = true →
        N4.top ≥ (ctx.entered).get!.2 := fun he => (t11 he).1
    clear t1 t2 t3 t4 t5 t9 t11 m1 m2 m3 m4 m5 m9
    rw [h4h, h4f, h4e]
    obtain ⟨d1, d2, d3, d4, d5, d6, -⟩ :=
      admit_live mst.extra.params (mcNode2 mst mtr node) mst.extra.params.issuers
        ctx.expected ctx.wellformed (AbstractCore.offered pcall ctx (EnumeratedNetwork.transitionEvent crypto mtr.base))
        (mcNow mst mtr node) h2
    obtain ⟨-, -, -, a6, -⟩ := admitFrame mst.extra.params
      (mcNode2 mst mtr node) mst.extra.params.issuers ctx.expected ctx.wellformed
      (AbstractCore.offered pcall ctx (EnumeratedNetwork.transitionEvent crypto mtr.base)) (mcNow mst mtr node)
    cases l with
    | interrupt =>
      have e3 : mcNode3 pcall crypto mst mtr node = (AbstractCore.admit_ mst.extra.params (mcNode2 mst mtr node)
          mst.extra.params.issuers ctx.expected ctx.wellformed (AbstractCore.offered pcall ctx (EnumeratedNetwork.transitionEvent crypto mtr.base))
          (mcNow mst mtr node)) := by
        unfold mcNode3; rw [hb]
      rw [e3] at h4h h4l h4a h4t ⊢
      rw [hb] at d1 d2 d3 d4 d5 d6 a6 h4h h4l h4a h4t ⊢
      refine ⟨alloc_same _ _ _ _ d1 ⟨h4h, h4l, h4a⟩, d2, d3, d4,
        fun m hm => ⟨d5 ▸ hm, by rw [d5]⟩, fun m hm =>
            absurd (d5 ▸ hm.1) hm.2, by omega, h4n, a6⟩
    | _ =>
      have e3 : mcNode3 pcall crypto mst mtr node =
          AbstractCore.count pcall mst.extra.priv mst.extra.params
            mst.nodes.length (AbstractCore.keepAnswer pcall (AbstractCore.learn pcall (AbstractCore.admit_ mst.extra.params (mcNode2 mst mtr node)
          mst.extra.params.issuers ctx.expected ctx.wellformed (AbstractCore.offered pcall ctx (EnumeratedNetwork.transitionEvent crypto mtr.base))
          (mcNow mst mtr node))
          mtr (EnumeratedNetwork.transitionEvent crypto mtr.base) (mcNow mst mtr node))
          mst.nodes.length mtr (EnumeratedNetwork.transitionEvent crypto mtr.base)) (EnumeratedNetwork.transitionEvent crypto mtr.base) := by
        unfold mcNode3; rw [hb]
      obtain ⟨l1, l2, l3, l4, l5, -, l9, -⟩ := learnFrame pcall (AbstractCore.admit_ mst.extra.params (mcNode2 mst mtr node)
          mst.extra.params.issuers ctx.expected ctx.wellformed (AbstractCore.offered pcall ctx (EnumeratedNetwork.transitionEvent crypto mtr.base))
          (mcNow mst mtr node))
        mtr (EnumeratedNetwork.transitionEvent crypto mtr.base) (mcNow mst mtr node)
      obtain ⟨k1, k2, k3, k4, -, k8, -⟩ := keepAnswerFrame pcall (AbstractCore.learn pcall (AbstractCore.admit_ mst.extra.params (mcNode2 mst mtr node)
          mst.extra.params.issuers ctx.expected ctx.wellformed (AbstractCore.offered pcall ctx (EnumeratedNetwork.transitionEvent crypto mtr.base))
          (mcNow mst mtr node))
          mtr (EnumeratedNetwork.transitionEvent crypto mtr.base) (mcNow mst mtr node))
        mst.nodes.length mtr (EnumeratedNetwork.transitionEvent crypto mtr.base)
      obtain ⟨f1, f2⟩ := keepAnswerFetched pcall (AbstractCore.learn pcall (AbstractCore.admit_ mst.extra.params (mcNode2 mst mtr node)
          mst.extra.params.issuers ctx.expected ctx.wellformed (AbstractCore.offered pcall ctx (EnumeratedNetwork.transitionEvent crypto mtr.base))
          (mcNow mst mtr node))
          mtr (EnumeratedNetwork.transitionEvent crypto mtr.base) (mcNow mst mtr node))
        mst.nodes.length mtr (EnumeratedNetwork.transitionEvent crypto mtr.base) id ctx _ hb
      obtain ⟨c1, c2, c3, c4, c5, c8⟩ :=
        countFrame2 pcall mst.extra.priv mst.extra.params mst.nodes.length
        (AbstractCore.keepAnswer pcall (AbstractCore.learn pcall (AbstractCore.admit_ mst.extra.params (mcNode2 mst mtr node)
          mst.extra.params.issuers ctx.expected ctx.wellformed (AbstractCore.offered pcall ctx (EnumeratedNetwork.transitionEvent crypto mtr.base))
          (mcNow mst mtr node))
          mtr (EnumeratedNetwork.transitionEvent crypto mtr.base) (mcNow mst mtr node))
          mst.nodes.length mtr (EnumeratedNetwork.transitionEvent crypto mtr.base)) (EnumeratedNetwork.transitionEvent crypto mtr.base)
      rw [e3] at h4h h4f h4e h4l h4a h4t ⊢
      generalize AbstractCore.count pcall mst.extra.priv mst.extra.params
        mst.nodes.length (AbstractCore.keepAnswer pcall (AbstractCore.learn pcall (AbstractCore.admit_ mst.extra.params (mcNode2 mst mtr node)
          mst.extra.params.issuers ctx.expected ctx.wellformed (AbstractCore.offered pcall ctx (EnumeratedNetwork.transitionEvent crypto mtr.base))
          (mcNow mst mtr node))
          mtr (EnumeratedNetwork.transitionEvent crypto mtr.base) (mcNow mst mtr node))
          mst.nodes.length mtr (EnumeratedNetwork.transitionEvent crypto mtr.base)) (EnumeratedNetwork.transitionEvent crypto mtr.base) = C at *
      generalize hN : (AbstractCore.keepAnswer pcall (AbstractCore.learn pcall (AbstractCore.admit_ mst.extra.params (mcNode2 mst mtr node)
          mst.extra.params.issuers ctx.expected ctx.wellformed (AbstractCore.offered pcall ctx (EnumeratedNetwork.transitionEvent crypto mtr.base))
          (mcNow mst mtr node))
          mtr (EnumeratedNetwork.transitionEvent crypto mtr.base) (mcNow mst mtr node))
          mst.nodes.length mtr (EnumeratedNetwork.transitionEvent crypto mtr.base)) = N at *
      generalize hL : (AbstractCore.learn pcall (AbstractCore.admit_ mst.extra.params (mcNode2 mst mtr node)
          mst.extra.params.issuers ctx.expected ctx.wellformed (AbstractCore.offered pcall ctx (EnumeratedNetwork.transitionEvent crypto mtr.base))
          (mcNow mst mtr node))
          mtr (EnumeratedNetwork.transitionEvent crypto mtr.base) (mcNow mst mtr node)) = L at *
      generalize hA : (AbstractCore.admit_ mst.extra.params (mcNode2 mst mtr node)
          mst.extra.params.issuers ctx.expected ctx.wellformed (AbstractCore.offered pcall ctx (EnumeratedNetwork.transitionEvent crypto mtr.base))
          (mcNow mst mtr node)) = A at *
      rw [hb] at f2
      simp only at f2 ⊢
      rw [← hb] at f2 ⊢
      generalize EnumeratedNetwork.transitionEvent crypto mtr.base = evt at *
      have hh : C.held = A.held := c1.trans (k1.trans l1)
      have hfe : L.fetched = (mcNode2 mst mtr node).fetched := l4.trans d5
      refine ⟨alloc_same _ _ _ _ d1
          ⟨h4h.trans hh, h4l.trans (c2.trans (k2.trans l2)),
          h4a.trans (c3.trans (k3.trans l3))⟩, fun k hk => ?_,
        fun k hk => hh ▸ d3 k hk, fun c hc hok => by rw [hh]; exact d4 c hc hok,
        fun m hm => ?_, fun m hm => ?_, ?_, h4n, by rw [c8, k8, l9, a6]⟩
      · rw [hh] at hk ⊢
        exact d2 k hk
      · rw [← hfe] at hm; rw [c4, ← hfe]; exact f1 m hm
      · rw [c4, ← hfe] at hm; rw [c4]; exact ⟨not_false, f2 m hm⟩
      · have := l5; rw [d6] at this; rw [c5, k4] at h4t; omega

theorem mc_live_timeout {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with
      | .local_ _ _ l => (match l with | .timeout _ => True | _ => False)
      | .global _ => False) :
    let n' := AbstractCore.nextNodeLocal pcall crypto codec mst mtr node
    n'.held = node.held ∧ n'.load = node.load ∧
        n'.allocation = node.allocation ∧
    n'.fetched = node.fetched ∧ n'.top = node.top ∧
        n'.epoch = node.epoch := by
  cases hb : mtr.base with
  | global g => rw [hb] at h1; exact h1.elim
  | local_ dest ctx l =>
    rw [hb] at h1
    cases l with
    | timeout t =>
      obtain ⟨a1, a2, a3, a4, a5, a8, -⟩ :=
        mcTimeoutAux pcall crypto codec mst mtr node dest ctx t hb
      exact ⟨a1, a2, a3, a4, a5, a8⟩
    | _ => exact h1.elim

theorem rls_c_execute_shape_aux (wf : Runtime.Message → Bool) (size : Nat)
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
      have e1 : (ExecutionLedger.executeOne wf size xn).1.log = xn.log ∧
          (ExecutionLedger.executeOne wf size xn).1.hi = xn.hi ∧
          (ExecutionLedger.executeOne wf size xn).1.low = xn.low :=
        ⟨(ExecutionLedger.executeOne_fields wf size xn).1,
          (ExecutionLedger.executeOne_fields wf size xn).2.2.2.1,
          (ExecutionLedger.executeOne_fields wf size xn).2.2.2.2⟩
      exact ⟨a.trans e1.1, c.trans e1.2.1, d.trans e1.2.2⟩

theorem rls_c_step_low_aux (wf : Runtime.Message → Bool) (size : Nat)
    (period : SeqNum)
    (xn : ExecutionLedger.Ledger) (d : ExecutionLedger.Decision) (run : Bool) :
    (ExecutionLedger.step wf size period xn d run).1.low = xn.low := by
  unfold ExecutionLedger.step
  have hR : (ExecutionLedger.record xn d).low = xn.low := by
    unfold ExecutionLedger.record; split <;> rfl
  split
  · simp only [ExecutionLedger.run]
    rw [(rls_c_execute_shape_aux _ _ _ _ _).2.2, hR]
  · exact hR

theorem rls_c_release_frame_aux (node : AbstractCore.Node)
    (keys : List CoreAPI.Key) :
    let n' := AbstractCore.release node keys
    { n' with held := node.held, arrivals := node.arrivals,
               inflight := node.inflight,
              since := node.since, load := node.load, allocation :=
                node.allocation } = node := by
  induction keys generalizing node with
  | nil => rw [AbstractCore.release]; simp
  | cons k ks ih =>
    dsimp only at ih ⊢
    rw [AbstractCore.release]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero, List.drop_one, List.tail_cons]
    have hb : ({ (AbstractCore.releaseKey node k) with
        held := node.held, arrivals := node.arrivals, inflight := node.inflight,
        since := node.since, load := node.load, allocation :=
          node.allocation } : AbstractCore.Node) = node := by
      unfold AbstractCore.releaseKey; split <;> rfl
    have := congrArg (fun x : AbstractCore.Node => { x with
        held := node.held, arrivals := node.arrivals, inflight := node.inflight,
        since := node.since, load := node.load, allocation := node.allocation })
      (ih (AbstractCore.releaseKey node k))
    exact this.trans hb

theorem rls_cmc_step_aux {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False) :
    match mtr.base with
    | .local_ _ ctx _ =>
      AbstractCore.nextNodeLocal pcall crypto codec mst mtr node =
        { AbstractCore.stabilize pcall mst.extra.priv
            (AbstractCore.snapshot mst.extra.params
              mst.extra.params.issuers node.ledger
              (mcNode5 pcall crypto mst mtr node) mtr)
            (ctx.stable) with
          answered := mcAnswered pcall crypto mst mtr node }
    | .global _ => True := by
  rcases mtr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h1.elim
  simp only
  cases l with
  | timeout t => exact absurd trivial h1
  | interrupt =>
    simp only [AbstractCore.nextNodeLocal, mcNode5, mcNode4, mcNode3,
      mcNode2, mcNow, mcAnswered]
    cases ctx.decided <;> rfl
  | message created src msg presigs =>
    simp only [AbstractCore.nextNodeLocal, mcNode5, mcNode4, mcNode3,
      mcNode2, mcNow, mcAnswered]
    cases ctx.decided <;> rfl

theorem rls_c_snapshot_frame_aux {P2 Nonce : Type}
    (params : AbstractCore.Parameters) (size : Nat)
    (before : ExecutionLedger.Ledger) (node : AbstractCore.Node)
    (mtr : AbstractCore.Transition P2 Nonce)
    (h1 : match mtr.base with | .local_ _ _ _ => True | .global _ => False) :
    { AbstractCore.snapshot params size before node
        mtr with snaps := node.snaps } = node := by
  have _ := h1
  unfold AbstractCore.snapshot
  split
  · split_ifs <;> rfl
  · rfl

theorem rls_c_stabilize_shape_aux {P2 : Type}
    (pcall : AbstractCore.PrivateCall P2) (priv : P2)
    (node : AbstractCore.Node) (stable : Option
        (SeqNum × Runtime.Message × Runtime.Message)) :
    let n' := AbstractCore.stabilize pcall priv node stable
    if MCStabilizes pcall priv node.ledger.low stable then
      n'.ledger = ExecutionLedger.install node.ledger stable.get!.1
        (CheckpointCodec.decodeState stable.get!.2.2).cnts ∧
      n'.scert = stable.get!.2.1 ∧ n'.sstate = stable.get!.2.2 ∧
      n'.proposed = node.proposed.filter (fun n => n ≥ stable.get!.1) ∧
      n'.fetched = node.fetched.filter (fun n => decide (n ≥ stable.get!.1)) ∧
      { n' with
        held := node.held, arrivals := node.arrivals, inflight := node.inflight,
        since := node.since, load := node.load, allocation := node.allocation,
        ledger := node.ledger, scert := node.scert, sstate := node.sstate,
        proposed :=
            node.proposed, fetched := node.fetched,
        snaps := node.snaps, ckvotes := node.ckvotes } = node
    else
      n' = node := by
  dsimp only
  rcases stable with _ | ⟨num, cert, state⟩
  · have hn : ¬ MCStabilizes pcall priv node.ledger.low none := fun h => by
      simp [MCStabilizes] at h
    rw [LeafStep.ite_false_c hn]; rfl
  by_cases hc : num > node.ledger.low ∧ pcall.ckcheck priv num cert = some state
  · have hs :
        MCStabilizes pcall priv node.ledger.low (some (num, cert, state)) :=
      ⟨rfl, hc.1, hc.2⟩
    rw [LeafStep.ite_true_c hs]
    dsimp only [AbstractCore.stabilize, Option.get!_some]
    rw [LeafStep.ite_true_c hc]
    generalize AbstractCore.staleKeys node.arrivals _ = ks
    have hR := rls_c_release_frame_aux { node with
      ledger := ExecutionLedger.install node.ledger num
                                          (CheckpointCodec.decodeState
                                          state).cnts,
      scert := cert, sstate := state,
      proposed := node.proposed.filter (fun n => n ≥ num),
      inflight :=
          node.inflight.filter (fun k => decide (node.inflight.get! k ≥ num)),
      fetched := node.fetched.filter (fun n => decide (n ≥ num)),
      snaps := node.snaps.filter (fun n => decide (n > num)),
      ckvotes := node.ckvotes.filter (fun n => decide (n > num)) } ks
    simp only at hR
    refine ⟨congrArg AbstractCore.Node.ledger hR,
      congrArg AbstractCore.Node.scert hR,
      congrArg AbstractCore.Node.sstate hR,
      congrArg AbstractCore.Node.proposed hR,
        congrArg AbstractCore.Node.fetched hR,
      ?_⟩
    exact (congrArg (fun x : AbstractCore.Node => { x with
      held := node.held, arrivals := node.arrivals, inflight := node.inflight,
      since := node.since, load := node.load, allocation := node.allocation,
      ledger := node.ledger, scert := node.scert, sstate := node.sstate,
      proposed := node.proposed, fetched := node.fetched,
      snaps := node.snaps, ckvotes := node.ckvotes }) hR).trans rfl
  · have hn :
        ¬ MCStabilizes pcall priv node.ledger.low (some (num, cert, state)) :=
      fun h => hc ⟨h.2.1, h.2.2⟩
    rw [LeafStep.ite_false_c hn]
    simp only [AbstractCore.stabilize]
    rw [LeafStep.ite_false_c hc]

theorem rls_cmc_post_aux {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False) :
    match mtr.base with
    | .local_ _ ctx _ =>
      let n' :=
          AbstractCore.nextNodeLocal pcall crypto codec mst mtr node
      let node5 := mcNode5 pcall crypto mst mtr node
      let stable := ctx.stable
      n'.ledger = ledgerAfter pcall mst.extra.priv node5.ledger stable ∧
      node5.ledger = (ExecutionLedger.step ctx.wellformed mst.extra.params.issuers
        mst.extra.params.period node.ledger (ctx.record) (ctx.run)).1 ∧
      n'.time = node5.time ∧
      n'.sent = node5.sent ∧
      n'.epoch = node5.epoch ∧ n'.ecert = node5.ecert ∧ n'.top = node5.top ∧
      n'.slots = node5.slots ∧
      n'.suspected = node5.suspected ∧
      (if MCStabilizes pcall mst.extra.priv node5.ledger.low stable then
        n'.scert = stable.get!.2.1 ∧ n'.sstate = stable.get!.2.2 ∧
        n'.proposed = node5.proposed.filter (fun n => n ≥ stable.get!.1) ∧
        n'.fetched = node5.fetched.filter (fun n => decide (n ≥ stable.get!.1))
      else
        { n' with snaps := node5.snaps, answered := node5.answered } =
          node5) ∧
      n'.answered = mcAnswered pcall crypto mst mtr node
    | .global _ => True := by
  rcases mtr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h1.elim
  have hS :=
      rls_cmc_step_aux pcall crypto codec mst ⟨.local_ dest ctx l, abs⟩ node h1
  have h5 : (mcNode5 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node).ledger =
      (ExecutionLedger.step ctx.wellformed mst.extra.params.issuers
        mst.extra.params.period node.ledger
        (ctx.record) (ctx.run)).1 := by
    simp only [mcNode5]
  have hF :=
    rls_c_snapshot_frame_aux mst.extra.params mst.extra.params.issuers node.ledger
    (mcNode5 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node)
      ⟨.local_ dest ctx l, abs⟩ trivial
  simp only at hS ⊢
  rw [hS]
  refine ⟨?_, h5, ?_⟩
  all_goals
    generalize mcNode5 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node =
        node5 at hF ⊢
    generalize AbstractCore.snapshot mst.extra.params mst.extra.params.issuers
      node.ledger node5 ⟨.local_ dest ctx l, abs⟩ = ns at hF ⊢
    have hl : node5.ledger = ns.ledger :=
        (congrArg AbstractCore.Node.ledger hF).symm
    have hSh :=
        rls_c_stabilize_shape_aux pcall mst.extra.priv ns (ctx.stable)
    dsimp only at hSh ⊢
    rw [hl]
    by_cases hc :
        MCStabilizes pcall mst.extra.priv ns.ledger.low (ctx.stable)
    · rw [LeafStep.ite_true_c hc] at hSh
      obtain ⟨a1, a2, a3, a5, a6, a7⟩ := hSh
      first
      | (simp only [ledgerAfter]; rw [LeafStep.ite_true_c hc, a1])
      | (rw [LeafStep.ite_true_c hc]
         have e :=
           fun {α : Type} (f : AbstractCore.Node → α) => congrArg f hF
         refine ⟨(congrArg AbstractCore.Node.time a7).trans
             (e AbstractCore.Node.time),
           (congrArg AbstractCore.Node.sent a7).trans
             (e AbstractCore.Node.sent),
           (congrArg AbstractCore.Node.epoch a7).trans
             (e AbstractCore.Node.epoch),
           (congrArg AbstractCore.Node.ecert a7).trans
             (e AbstractCore.Node.ecert),
           (congrArg AbstractCore.Node.top a7).trans
             (e AbstractCore.Node.top),
           (congrArg AbstractCore.Node.slots a7).trans
             (e AbstractCore.Node.slots),
           (congrArg AbstractCore.Node.suspected a7).trans
             (e AbstractCore.Node.suspected), ⟨a2, a3, ?_, ?_⟩,
           rfl⟩
         · rw [a5]; exact congrArg (fun x => Finset.filter _ x)
            (e AbstractCore.Node.proposed)
         · rw [a6]; exact congrArg (fun x => Dafny.Map.filter x _)
            (e AbstractCore.Node.fetched))
    · rw [LeafStep.ite_false_c hc] at hSh
      first
      | (simp only [ledgerAfter]; rw [LeafStep.ite_false_c hc, hSh]; done)
      | (rw [LeafStep.ite_false_c hc, hSh]
         have e :=
           fun {α : Type} (f : AbstractCore.Node → α) => congrArg f hF
         exact ⟨e AbstractCore.Node.time, e AbstractCore.Node.sent,
           e AbstractCore.Node.epoch, e AbstractCore.Node.ecert,
           e AbstractCore.Node.top, e AbstractCore.Node.slots,
           e AbstractCore.Node.suspected,
           by rw
               [show node5.answered = ns.answered from
                 (e AbstractCore.Node.answered).symm]
              exact hF, rfl⟩)

theorem mc_decompose {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False) :
    let n' := AbstractCore.nextNodeLocal pcall crypto codec mst mtr node
    let node4 := mcNode4 pcall crypto mst mtr node
    n'.top = node4.top ∧ n'.slots = node4.slots ∧
    n'.epoch = node4.epoch ∧ n'.ecert = node4.ecert ∧
    n'.proposed ⊆ node4.proposed ∧
    (match mtr.base with
     | .local_ _ ctx _ =>
       (¬ MCStabilizes pcall mst.extra.priv node.ledger.low (ctx.stable) →
         n'.proposed = node4.proposed)
     | .global _ => True) := by
  rcases mtr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h1.elim
  have hP :=
      rls_cmc_post_aux pcall crypto codec mst ⟨.local_ dest ctx l, abs⟩ node h1
  have hL := rls_c_step_low_aux ctx.wellformed mst.extra.params.issuers
    mst.extra.params.period node.ledger (ctx.record) (ctx.run)
  dsimp only at hP ⊢
  obtain ⟨_, hl5, _, _, ep, ec, tp, sl, _, hif, _⟩ := hP
  have h54 : (mcNode5 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node).top =
        (mcNode4 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node).top ∧
      (mcNode5 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node).slots =
        (mcNode4 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node).slots ∧
      (mcNode5 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node).epoch =
        (mcNode4 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node).epoch ∧
      (mcNode5 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node).ecert =
        (mcNode4 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node).ecert ∧
      (mcNode5 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node).proposed =
        (mcNode4 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node).proposed := by
    exact ⟨AbstractCore.raise_top _ _, AbstractCore.raise_slots _ _,
      AbstractCore.raise_epoch _ _, AbstractCore.raise_ecert _ _,
      AbstractCore.raise_proposed _ _⟩
  obtain ⟨a2, a3, a4, a5, a6⟩ := h54
  rw [hl5, hL] at hif
  have hprop :
      (¬ MCStabilizes pcall mst.extra.priv node.ledger.low (ctx.stable) →
      (AbstractCore.nextNodeLocal pcall crypto codec mst
        ⟨.local_ dest ctx l, abs⟩ node).proposed =
          (mcNode5 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node).proposed) ∧
      (AbstractCore.nextNodeLocal pcall crypto codec mst
        ⟨.local_ dest ctx l, abs⟩ node).proposed ⊆
          (mcNode5 pcall crypto mst ⟨.local_ dest ctx l, abs⟩
            node).proposed := by
    by_cases hc :
        MCStabilizes pcall mst.extra.priv node.ledger.low (ctx.stable)
    · rw [LeafStep.ite_true_c hc] at hif
      refine ⟨fun h => absurd hc h, ?_⟩
      rw [hif.2.2.1]; exact Finset.filter_subset _ _
    · rw [LeafStep.ite_false_c hc] at hif
      have := congrArg AbstractCore.Node.proposed hif
      exact ⟨fun _ => this, this ▸ subset_refl _⟩
  exact ⟨tp.trans a2, sl.trans a3, ep.trans a4, ec.trans a5,
    a6 ▸ hprop.2, fun h => (hprop.1 h).trans a6⟩

theorem mc_step {P2 Nonce : Type} (pcall : AbstractCore.PrivateCall P2)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False) :
    match mtr.base with
    | .local_ _ ctx _ =>
      AbstractCore.nextNodeLocal pcall crypto codec mst mtr node =
        { AbstractCore.stabilize pcall mst.extra.priv
            (AbstractCore.snapshot mst.extra.params
              mst.extra.params.issuers node.ledger
              (mcNode5 pcall crypto mst mtr node) mtr)
            (ctx.stable) with
          answered := mcAnswered pcall crypto mst mtr node }
    | .global _ => True :=
  rls_cmc_step_aux pcall crypto codec mst mtr node h1

theorem release_frame (node : AbstractCore.Node)
    (keys : List CoreAPI.Key) :
    let n' := AbstractCore.release node keys
    { n' with held := node.held, arrivals := node.arrivals,
               inflight := node.inflight,
              since := node.since, load := node.load, allocation :=
                node.allocation } = node :=
  rls_c_release_frame_aux node keys

theorem mark_frame (node : AbstractCore.Node)
    (marks : List (SeqNum × Option CoreAPI.Key)) :
    { AbstractCore.mark node marks with
      proposed := node.proposed, slots := node.slots, inflight :=
          node.inflight } = node := by
  induction marks generalizing node with
  | nil => rw [AbstractCore.mark]; simp
  | cons k ks ih =>
    rw [AbstractCore.mark]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero, List.drop_one, List.tail_cons]
    rcases k with ⟨slot, okey⟩
    have step :=
        fun n2 => congrArg (fun x : AbstractCore.Node => { x with
        proposed := node.proposed, slots := node.slots, inflight :=
                                                                            node.inflight }) (ih n2)
    rcases okey with _ | k
    · exact (step _).trans rfl
    · simp only
      split
      · exact (step _).trans rfl
      · exact (step _).trans rfl

theorem count_frame {P2 : Type} (pcall : AbstractCore.PrivateCall P2)
    (priv : P2) (params : AbstractCore.Parameters) (size : NodeID)
    (node : AbstractCore.Node) (evt : Event) :
    { AbstractCore.count pcall priv params size node
        evt with ckvotes := node.ckvotes } = node := by
  unfold AbstractCore.count
  cases AbstractCore.countedVote pcall priv params size node evt <;> rfl

theorem admit_frame
    (params : AbstractCore.Parameters) (node : AbstractCore.Node)
    (size : NodeID)
    (expected : CoreAPI.ExpectedQ) (wellformed : Runtime.Message → Bool)
    (oc : Option CoreAPI.Candidate) (now : Time) :
    { AbstractCore.admit_ params node size expected wellformed
        oc now with
      held := node.held, arrivals := node.arrivals, since :=
          node.since, load := node.load,
      allocation := node.allocation } = node := by
  unfold AbstractCore.admit_; split
  · split <;> rfl
  · rfl

theorem learn_frame {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2)
    (node : AbstractCore.Node)
    (mtr : AbstractCore.Transition P2 Nonce) (evt : Event) (now : Time)
    (h1 : match mtr.base with | .local_ _ _ _ => True | .global _ => False) :
    { AbstractCore.learn pcall node mtr evt now with
      epoch := node.epoch, ecert := node.ecert, top :=
          node.top, proposed := node.proposed,
      inflight := node.inflight, since := node.since } = node := by
  have _ := h1
  unfold AbstractCore.learn; split
  · split
    · unfold AbstractCore.adopt; split
      · split <;> rfl
      · rfl
    · rfl
  · rfl

theorem keep_frame {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2)
    (node : AbstractCore.Node)
    (size : NodeID) (mtr : AbstractCore.Transition P2 Nonce)
    (evt : Event)
    (h1 : match mtr.base with | .local_ _ _ _ => True | .global _ => False) :
    { AbstractCore.keepAnswer pcall node size mtr
        evt with fetched := node.fetched } = node := by
  have _ := h1
  unfold AbstractCore.keepAnswer; split
  · simp only []
    split
    · split <;> rfl
    · rfl
  · rfl

theorem mcNode2_frame {P2 Nonce : Type} (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with | .local_ _ _ _ => True | .global _ => False) :
    { mcNode2 mst mtr node with
      epoch := node.epoch, ecert := node.ecert, top :=
          node.top, proposed := node.proposed,
      inflight := node.inflight, since := node.since, fetched :=
          node.fetched, held := node.held,
      arrivals := node.arrivals, load := node.load, allocation :=
          node.allocation } = node := by
  rcases mtr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h1.elim
  simp only [mcNode2]
  generalize mcNow mst _ node = now
  generalize ctx.newCertificate = c
  generalize ctx.fetched = f
  generalize ctx.executed = ks
  have fr := fun (x y : AbstractCore.Node) (h : x = y) => congrArg
    (fun z : AbstractCore.Node => { z with
      epoch := node.epoch, ecert := node.ecert, top :=
                                            node.top, proposed := node.proposed,
      inflight := node.inflight, since := node.since, fetched :=
          node.fetched, held := node.held,
      arrivals := node.arrivals, load := node.load, allocation :=
          node.allocation }) h
  have hA : ({ AbstractCore.adopt node c now with
      epoch := node.epoch, ecert := node.ecert, top :=
                node.top, proposed := node.proposed,
      inflight := node.inflight, since :=
          node.since } : AbstractCore.Node) = node := by
    unfold AbstractCore.adopt; split
    · split_ifs <;> rfl
    · rfl
  have hSt : ∀ n : AbstractCore.Node,
      ({ AbstractCore.store n f with fetched := n.fetched } :
          AbstractCore.Node) = n := by
    intro n; unfold AbstractCore.store; split
    · split_ifs <;> rfl
    · rfl
  have hR := release_frame
    (AbstractCore.store (AbstractCore.adopt node c now) f) ks
  have e := (fr _ _ hR).trans ((fr _ _ (hSt _)).trans ((fr _ _ hA).trans rfl))
  split_ifs
  · exact e
  · exact e

theorem mcNode5_frame {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2)
    (crypto : Cryptosystem Nonce) (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with | .local_ _ _ _ => True | .global _ => False) :
    let node4 := mcNode4 pcall crypto mst mtr node
    { mcNode5 pcall crypto mst mtr node with
      ledger := node4.ledger, wm := node4.wm, wmcert := node4.wmcert } = node4 := by
  rcases mtr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h1.elim
  simp only [mcNode5]
  rw [AbstractCore.raise_frame]

theorem rls_c_count_frame_chain {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2)
    (priv : P2) (params : AbstractCore.Parameters) (size isz : NodeID)
    (node2 : AbstractCore.Node) (expected : CoreAPI.ExpectedQ)
    (wellformed : Runtime.Message → Bool) (oc : Option CoreAPI.Candidate) (evt : Event)
    (now : Time) (dest : Nat) (ctx : CoreAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    {abs : AbstractCore.ExtraTransition P2} :
    let mtr : AbstractCore.Transition P2 Nonce :=
      ⟨.local_ dest ctx l, abs⟩
    { AbstractCore.count pcall priv params size
        (AbstractCore.keepAnswer pcall (AbstractCore.learn pcall
            (AbstractCore.admit_ params node2 isz expected
                wellformed oc now)
            mtr evt now)
          size mtr evt)
        evt with
      held := node2.held, arrivals := node2.arrivals, since := node2.since,
      load := node2.load, allocation := node2.allocation, epoch := node2.epoch,
      ecert := node2.ecert, top := node2.top, proposed := node2.proposed,
      inflight := node2.inflight, fetched := node2.fetched, ckvotes :=
          node2.ckvotes } = node2 := by
  intro mtr
  have fr := fun (x y : AbstractCore.Node) (h : x = y) => congrArg
    (fun z : AbstractCore.Node => { z with
      held := node2.held, arrivals := node2.arrivals, since := node2.since,
      load := node2.load, allocation := node2.allocation, epoch := node2.epoch,
      ecert := node2.ecert, top := node2.top, proposed := node2.proposed,
      inflight := node2.inflight, fetched := node2.fetched, ckvotes :=
          node2.ckvotes }) h
  have h1 :=
    count_frame pcall priv params size (AbstractCore.keepAnswer pcall
    (AbstractCore.learn pcall
      (AbstractCore.admit_ params node2 isz expected
          wellformed oc now)
      mtr evt now) size mtr evt) evt
  have h2 := keep_frame pcall (AbstractCore.learn pcall
      (AbstractCore.admit_ params node2 isz expected
          wellformed oc now)
      mtr evt now) size mtr evt trivial
  have h3 := learn_frame pcall
    (AbstractCore.admit_ params node2 isz expected
        wellformed oc now)
    mtr evt now trivial
  have h4 :=
      admit_frame params node2 isz expected wellformed oc now
  exact (fr _ _ h1).trans
      ((fr _ _ h2).trans ((fr _ _ h3).trans ((fr _ _ h4).trans rfl)))

theorem mcNode3_frame {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2)
    (crypto : Cryptosystem Nonce) (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with | .local_ _ _ _ => True | .global _ => False) :
    let node2 := mcNode2 mst mtr node
    let node3 := mcNode3 pcall crypto mst mtr node
    { node3 with
      held := node2.held, arrivals := node2.arrivals, since := node2.since,
      load := node2.load, allocation :=
          node2.allocation, epoch := node2.epoch,
      ecert := node2.ecert, top := node2.top, proposed := node2.proposed,
      inflight := node2.inflight, fetched := node2.fetched, ckvotes :=
          node2.ckvotes } = node2 := by
  rcases mtr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h1.elim
  dsimp only
  cases l with
  | interrupt =>
    simp only [mcNode3]
    generalize mcNode2 mst _ node = node2
    generalize mcNow mst _ node = now
    generalize AbstractCore.offered _ _ _ = oc
    have h4 := admit_frame mst.extra.params node2 mst.extra.params.issuers
      ctx.expected ctx.wellformed oc now
    exact (congrArg (fun z : AbstractCore.Node => { z with
      epoch := node2.epoch,
      ecert := node2.ecert, top := node2.top, proposed := node2.proposed,
      inflight := node2.inflight, fetched := node2.fetched, ckvotes :=
          node2.ckvotes }) h4).trans rfl
  | timeout t =>
    simp only [mcNode3]
    generalize mcNode2 mst _ node = node2
    exact (rls_c_count_frame_chain _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  | message a b msg d =>
    simp only [mcNode3]
    generalize mcNode2 mst _ node = node2
    exact (rls_c_count_frame_chain _ _ _ _ _ _ _ _ _ _ _ _ _ _)

theorem mcNode4_frame {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2)
    (crypto : Cryptosystem Nonce) (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with | .local_ _ _ _ => True | .global _ => False) :
    let node4 := mcNode4 pcall crypto mst mtr node
    node4.sstate = node.sstate ∧ node4.scert = node.scert ∧
    node4.ledger = node.ledger ∧ node4.snaps = node.snaps := by
  rcases mtr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h1.elim
  have h2 := mcNode2_frame mst ⟨.local_ dest ctx l, abs⟩ node trivial
  have h3 :=
      mcNode3_frame pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node trivial
  dsimp only at h3 ⊢
  have k : ∀ {α : Type} (f : AbstractCore.Node → α),
      (∀ x y : AbstractCore.Node, f { x with
          held := y.held, arrivals := y.arrivals, since := y.since,
          load := y.load, allocation := y.allocation, epoch := y.epoch,
          ecert := y.ecert, top := y.top, proposed := y.proposed,
          inflight := y.inflight, fetched := y.fetched, ckvotes :=
              y.ckvotes } = f x) →
      (∀ x y : AbstractCore.Node, f { x with
          epoch := y.epoch, ecert := y.ecert, top :=
                                              y.top, proposed := y.proposed,
          inflight := y.inflight, since := y.since, fetched :=
              y.fetched, held := y.held,
          arrivals := y.arrivals, load := y.load, allocation :=
              y.allocation } = f x) →
      f (mcNode3 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node) = f node := by
    intro α f b c
    rw [← b _ (mcNode2 mst ⟨.local_ dest ctx l, abs⟩ node), h3]
    exact (c _ node).symm.trans (congrArg f h2)
  have hT : ∀ (n : AbstractCore.Node) e v,
      (AbstractCore.track n e v).sstate = n.sstate ∧
      (AbstractCore.track n e v).scert = n.scert ∧
      (AbstractCore.track n e v).ledger = n.ledger ∧
      (AbstractCore.track n e v).snaps = n.snaps := by
    intro n e v
    unfold AbstractCore.track
    cases e <;> cases v <;> dsimp only <;> (try split_ifs) <;> simp
  have hM :=
      mark_frame (mcNode3 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node)
      (ctx.proposed)
  simp only [mcNode4]
  obtain ⟨t3, t4, t5, t6⟩ := hT (AbstractCore.mark
    (mcNode3 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node) (ctx.proposed))
    (ctx.entered) (ctx.voting)
  rw [t3, t4, t5, t6]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (congrArg AbstractCore.Node.sstate hM).trans
      (k _ (fun _ _ => rfl) (fun _ _ => rfl))
  · exact (congrArg AbstractCore.Node.scert hM).trans
      (k _ (fun _ _ => rfl) (fun _ _ => rfl))
  · exact (congrArg AbstractCore.Node.ledger hM).trans
      (k _ (fun _ _ => rfl) (fun _ _ => rfl))
  · exact (congrArg AbstractCore.Node.snaps hM).trans
      (k _ (fun _ _ => rfl) (fun _ _ => rfl))

theorem snapshot_frame {P2 Nonce : Type}
    (params : AbstractCore.Parameters) (size : Nat)
    (before : ExecutionLedger.Ledger) (node : AbstractCore.Node)
    (mtr : AbstractCore.Transition P2 Nonce)
    (h1 : match mtr.base with | .local_ _ _ _ => True | .global _ => False) :
    { AbstractCore.snapshot params size before node
        mtr with snaps := node.snaps } = node :=
  rls_c_snapshot_frame_aux params size before node mtr h1

theorem stabilize_shape {P2 : Type} (pcall : AbstractCore.PrivateCall P2)
    (priv : P2) (node : AbstractCore.Node) (stable : Option
        (SeqNum × Runtime.Message × Runtime.Message)) :
    let n' := AbstractCore.stabilize pcall priv node stable
    if MCStabilizes pcall priv node.ledger.low stable then
      n'.ledger = ExecutionLedger.install node.ledger stable.get!.1
        (CheckpointCodec.decodeState stable.get!.2.2).cnts ∧
      n'.scert = stable.get!.2.1 ∧ n'.sstate = stable.get!.2.2 ∧
      n'.proposed = node.proposed.filter (fun n => n ≥ stable.get!.1) ∧
      n'.fetched = node.fetched.filter (fun n => decide (n ≥ stable.get!.1)) ∧
      { n' with
        held := node.held, arrivals := node.arrivals, inflight := node.inflight,
        since := node.since, load := node.load, allocation := node.allocation,
        ledger := node.ledger, scert := node.scert, sstate := node.sstate,
        proposed :=
            node.proposed, fetched := node.fetched,
        snaps := node.snaps, ckvotes := node.ckvotes } = node
    else
      n' = node :=
  rls_c_stabilize_shape_aux pcall priv node stable

theorem mc_post {P2 Nonce : Type} (pcall : AbstractCore.PrivateCall P2)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False) :
    match mtr.base with
    | .local_ _ ctx _ =>
      let n' :=
          AbstractCore.nextNodeLocal pcall crypto codec mst mtr node
      let node5 := mcNode5 pcall crypto mst mtr node
      let stable := ctx.stable
      n'.ledger = ledgerAfter pcall mst.extra.priv node5.ledger stable ∧
      node5.ledger = (ExecutionLedger.step ctx.wellformed mst.extra.params.issuers
        mst.extra.params.period node.ledger (ctx.record) (ctx.run)).1 ∧
      n'.time = node5.time ∧
      n'.sent = node5.sent ∧
      n'.epoch = node5.epoch ∧ n'.ecert = node5.ecert ∧ n'.top = node5.top ∧
      n'.slots = node5.slots ∧
      n'.suspected = node5.suspected ∧
      (if MCStabilizes pcall mst.extra.priv node5.ledger.low stable then
        n'.scert = stable.get!.2.1 ∧ n'.sstate = stable.get!.2.2 ∧
        n'.proposed = node5.proposed.filter (fun n => n ≥ stable.get!.1) ∧
        n'.fetched = node5.fetched.filter (fun n => decide (n ≥ stable.get!.1))
      else
        { n' with snaps := node5.snaps, answered := node5.answered } =
          node5) ∧
      n'.answered = mcAnswered pcall crypto mst mtr node
    | .global _ => True :=
  rls_cmc_post_aux pcall crypto codec mst mtr node h1

theorem rls_cmc_timeout_keeps_ch {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with
      | .local_ _ _ l => (match l with | .timeout _ => True | _ => False)
      | .global _ => False) :
    let n' := AbstractCore.nextNodeLocal pcall crypto codec mst mtr node
    n'.epoch = node.epoch ∧ n'.ecert = node.ecert ∧
        n'.proposed = node.proposed ∧
    n'.ledger = node.ledger ∧ n'.sstate = node.sstate ∧
    n'.scert = node.scert := by
  obtain ⟨base, abs⟩ := mtr
  cases base with
  | global g => exact absurd h1 id
  | local_ dest ctx l =>
  cases l with
  | timeout t =>
    unfold AbstractCore.nextNodeLocal AbstractCore.suspect
    dsimp only
    split_ifs <;> simp
  | _ => exact absurd h1 id

theorem mc_ledger {P2 Nonce : Type} (pcall : AbstractCore.PrivateCall P2)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with | .local_ _ _ _ => True | .global _ => False) :
    match mtr.base with
    | .local_ _ ctx l =>
      (AbstractCore.nextNodeLocal pcall crypto codec mst
        mtr node).ledger =
        (if (match l with | .timeout _ => True | _ => False) then node.ledger
         else ledgerAfter pcall mst.extra.priv
           (ExecutionLedger.step ctx.wellformed mst.extra.params.issuers
               mst.extra.params.period
             node.ledger (ctx.record) (ctx.run)).1 (ctx.stable))
    | .global _ => True := by
  rcases mtr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h1.elim
  cases l with
  | timeout t =>
    simp only []
    rw [LeafStep.ite_true_c trivial]
    exact (rls_cmc_timeout_keeps_ch pcall crypto codec mst
      ⟨.local_ dest ctx (.timeout t), abs⟩ node trivial).2.2.2.1
  | interrupt =>
    simp only []
    rw [LeafStep.ite_false_c (fun h => h)]
    have hP := mc_post pcall crypto codec mst ⟨.local_ dest ctx .interrupt, abs⟩
        node (fun h => h)
    dsimp only at hP
    rw [hP.1, hP.2.1]
  | message created src msg presigs =>
    simp only []
    rw [LeafStep.ite_false_c (fun h => h)]
    have hP := mc_post pcall crypto codec mst
      ⟨.local_ dest ctx (.message created src msg presigs),
      abs⟩ node (fun h => h)
    dsimp only at hP
    rw [hP.1, hP.2.1]

theorem rls_cmc_ledger_at {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2) (dest : Nat)
    (c : CoreAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractCore.ExtraTransition P2)
    (node : AbstractCore.Node) :
    (AbstractCore.nextNodeLocal pcall crypto codec mst
      ⟨.local_ dest c l, abs⟩ node).ledger =
      (if (match l with | .timeout _ => True | _ => False) then node.ledger
       else ledgerAfter pcall mst.extra.priv
         (ExecutionLedger.step c.wellformed mst.extra.params.issuers
             mst.extra.params.period
           node.ledger (c.record) (c.run)).1 (c.stable)) :=
  mc_ledger pcall crypto codec mst ⟨.local_ dest c l, abs⟩ node trivial

theorem mcNode4_wm {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2)
    (crypto : Cryptosystem Nonce) (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with | .local_ _ _ _ => True | .global _ => False) :
    (mcNode4 pcall crypto mst mtr node).wm = node.wm ∧
    (mcNode4 pcall crypto mst mtr node).wmcert = node.wmcert := by
  rcases mtr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h1.elim
  have h2 := mcNode2_frame mst ⟨.local_ dest ctx l, abs⟩ node trivial
  have h3 :=
      mcNode3_frame pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node trivial
  dsimp only at h3 ⊢
  have k : ∀ {α : Type} (f : AbstractCore.Node → α),
      (∀ x y : AbstractCore.Node, f { x with
          held := y.held, arrivals := y.arrivals, since := y.since,
          load := y.load, allocation := y.allocation, epoch := y.epoch,
          ecert := y.ecert, top := y.top, proposed := y.proposed,
          inflight := y.inflight, fetched := y.fetched, ckvotes :=
              y.ckvotes } = f x) →
      (∀ x y : AbstractCore.Node, f { x with
          epoch := y.epoch, ecert := y.ecert, top :=
                                              y.top, proposed := y.proposed,
          inflight := y.inflight, since := y.since, fetched :=
              y.fetched, held := y.held,
          arrivals := y.arrivals, load := y.load, allocation :=
              y.allocation } = f x) →
      f (mcNode3 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node) = f node := by
    intro α f b c
    rw [← b _ (mcNode2 mst ⟨.local_ dest ctx l, abs⟩ node), h3]
    exact (c _ node).symm.trans (congrArg f h2)
  have hT : ∀ (n : AbstractCore.Node) e v,
      (AbstractCore.track n e v).wm = n.wm ∧
      (AbstractCore.track n e v).wmcert = n.wmcert := by
    intro n e v
    unfold AbstractCore.track
    cases e <;> cases v <;> dsimp only <;> (try split_ifs) <;> simp
  have hM :=
      mark_frame (mcNode3 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node)
      (ctx.proposed)
  simp only [mcNode4]
  obtain ⟨t1, t2⟩ := hT (AbstractCore.mark
    (mcNode3 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node) (ctx.proposed))
    (ctx.entered) (ctx.voting)
  rw [t1, t2]
  exact ⟨(congrArg AbstractCore.Node.wm hM).trans
      (k _ (fun _ _ => rfl) (fun _ _ => rfl)),
    (congrArg AbstractCore.Node.wmcert hM).trans
      (k _ (fun _ _ => rfl) (fun _ _ => rfl))⟩

theorem mc_wm {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2) (dest : Nat)
    (c : CoreAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractCore.ExtraTransition P2)
    (node : AbstractCore.Node) :
    let n' := AbstractCore.nextNodeLocal pcall crypto codec mst
      ⟨.local_ dest c l, abs⟩ node
    n'.wm = (if (match l with | .timeout _ => True | _ => False) then node.wm
       else (AbstractCore.raise node (c.certified)).wm) ∧
    n'.wmcert = (if (match l with | .timeout _ => True | _ => False) then node.wmcert
       else (AbstractCore.raise node (c.certified)).wmcert) := by
  intro n'
  by_cases hto : (match l with | .timeout _ => True | _ => False)
  · cases l with
    | timeout t =>
      simp only [n', ↓reduceIte]
      unfold AbstractCore.nextNodeLocal AbstractCore.suspect
      dsimp only
      split_ifs <;> simp
    | _ => exact absurd hto id
  · simp only [n']
    rw [LeafStep.ite_false_c hto, LeafStep.ite_false_c hto]
    have hS := rls_cmc_step_aux pcall crypto codec mst
        ⟨.local_ dest c l, abs⟩ node hto
    dsimp only at hS
    rw [hS]
    have h4 := mcNode4_wm pcall crypto mst ⟨.local_ dest c l, abs⟩ node trivial
    have hF := rls_c_snapshot_frame_aux mst.extra.params mst.extra.params.issuers
      node.ledger (mcNode5 pcall crypto mst ⟨.local_ dest c l, abs⟩ node)
      ⟨.local_ dest c l, abs⟩ trivial
    have h5 : (mcNode5 pcall crypto mst ⟨.local_ dest c l, abs⟩ node).wm =
          (AbstractCore.raise (mcNode4 pcall crypto mst ⟨.local_ dest c l, abs⟩ node)
            (c.certified)).wm ∧
        (mcNode5 pcall crypto mst ⟨.local_ dest c l, abs⟩ node).wmcert =
          (AbstractCore.raise (mcNode4 pcall crypto mst ⟨.local_ dest c l, abs⟩ node)
            (c.certified)).wmcert := ⟨rfl, rfl⟩
    have hR : ∀ (a b : AbstractCore.Node), a.wm = b.wm → a.wmcert = b.wmcert →
        (AbstractCore.raise a (c.certified)).wm = (AbstractCore.raise b (c.certified)).wm ∧
        (AbstractCore.raise a (c.certified)).wmcert =
          (AbstractCore.raise b (c.certified)).wmcert := by
      intro a b ha hb
      have ea := AbstractCore.raise_wm_eq a (c.certified)
      have eb := AbstractCore.raise_wm_eq b (c.certified)
      rw [ha, hb] at ea
      have e := ea.trans eb.symm
      exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
    obtain ⟨r1, r2⟩ := hR _ node h4.1 h4.2
    generalize mcNode5 pcall crypto mst ⟨.local_ dest c l, abs⟩ node = node5 at hF h5
    generalize AbstractCore.snapshot mst.extra.params mst.extra.params.issuers
      node.ledger node5 ⟨.local_ dest c l, abs⟩ = ns at hF
    have e1 := congrArg AbstractCore.Node.wm hF
    have e2 := congrArg AbstractCore.Node.wmcert hF
    have hs1 : ns.wm = node5.wm := e1
    have hs2 : ns.wmcert = node5.wmcert := e2
    have hSh := rls_c_stabilize_shape_aux pcall mst.extra.priv ns (c.stable)
    dsimp only at hSh
    have hst : (AbstractCore.stabilize pcall mst.extra.priv ns (c.stable)).wm = ns.wm ∧
        (AbstractCore.stabilize pcall mst.extra.priv ns (c.stable)).wmcert = ns.wmcert := by
      by_cases hc : MCStabilizes pcall mst.extra.priv ns.ledger.low (c.stable)
      · rw [LeafStep.ite_true_c hc] at hSh
        have e1 := congrArg AbstractCore.Node.wm hSh.2.2.2.2.2
        have e2 := congrArg AbstractCore.Node.wmcert hSh.2.2.2.2.2
        exact ⟨e1, e2⟩
      · rw [LeafStep.ite_false_c hc] at hSh
        rw [hSh]; exact ⟨rfl, rfl⟩
    exact ⟨hst.1.trans (hs1.trans (h5.1.trans r1)), hst.2.trans (hs2.trans (h5.2.trans r2))⟩

theorem mc_node_bounds {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with | .local_ _ _ _ => True | .global _ => False) :
    let n' := AbstractCore.nextNodeLocal pcall crypto codec mst mtr node
    n'.top ≥ node.top ∧
    n'.slots ≥ node.slots ∧
    (node.epoch ≤ node.top → n'.epoch ≤ n'.top) ∧
    (match mtr.base with
     | .local_ _ ctx l =>
       ¬ (match l with | .timeout _ => True | _ => False) →
         ((ctx.voting).isSome = true → n'.top ≥ (ctx.voting).get!) ∧
         (∀ k : Nat, k < (ctx.proposed).length →
             ((ctx.proposed)[k]!).1 < n'.slots) ∧
         ((ctx.entered).isSome = true → (ctx.entered).get!.1 < n'.slots)
     | .global _ => True) := by
  rcases mtr with ⟨base, abs⟩
  rcases base with ⟨g⟩ | ⟨dest, ctx, l⟩
  · exact h1.elim
  intro n'
  by_cases hl : ∃ t, l = .timeout t
  · obtain ⟨t, rfl⟩ := hl
    have hT :=
      mcTimeoutAux pcall crypto codec mst ⟨.local_ dest ctx (.timeout t), abs⟩
        node dest ctx t rfl
    dsimp only at hT
    obtain ⟨-, -, -, -, a5, a8, a9⟩ := hT
    simp only [n', a5, a8, a9]
    exact ⟨le_refl _, le_refl _, id, fun h => absurd trivial h⟩
  · have hD :=
      mc_decompose pcall crypto codec mst ⟨.local_ dest ctx l, abs⟩ node
      (by cases l with | timeout t => exact absurd ⟨t, rfl⟩ hl | _ => simp)
    have b2 := mcNode2_bounds mst ⟨.local_ dest ctx l, abs⟩ node trivial
    have b3 :=
        mcNode3_bounds pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node trivial
    have b4 :=
        mcNode4_bounds pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node trivial
    have hM :=
      mark_bounds (mcNode3 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node)
      (ctx.proposed)
    have hT := trackFrame
      (AbstractCore.mark
        (mcNode3 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node)
        (ctx.proposed)) (ctx.entered) (ctx.voting)
    have e4 : mcNode4 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node =
        AbstractCore.track
          (AbstractCore.mark
            (mcNode3 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node)
            (ctx.proposed)) (ctx.entered) (ctx.voting) := rfl
    dsimp only at hD b2 b3 b4 hM hT ⊢
    obtain ⟨d2, d3, d4, -⟩ := hD
    obtain ⟨b21, b22, b23⟩ := b2
    obtain ⟨b31, b32, b33⟩ := b3
    obtain ⟨b41, b42, b43⟩ := b4
    obtain ⟨-, -, -, -, m5⟩ := hM
    obtain ⟨-, -, -, -, -, -, -, t10, t11, t12⟩ := hT
    rw [← e4] at t10 t11 t12
    simp only [n', d2, d3, d4]
    simp only [SeqNum] at *
    refine ⟨by omega, by omega, fun h => by have := b33 (b23 h); omega,
      fun _ => ⟨fun h => (t12 h), fun k hk => ?_, fun h => (t11 h).2⟩⟩
    have := m5 k hk
    omega

theorem keepAnswer_keeps_aux {P Nonce : Type}
    (pcall : AbstractCore.PrivateCall P)
    (node : AbstractCore.Node) (size : NodeID)
    (tr : AbstractCore.Transition P Nonce) (evt : Event) :
    let n := AbstractCore.keepAnswer pcall node size tr evt
    n.epoch = node.epoch ∧ n.ecert = node.ecert ∧
      n.proposed = node.proposed := by
  unfold AbstractCore.keepAnswer
  split
  · dsimp only
    split
    · split <;> simp
    · simp
  · simp

theorem learn_epoch_aux {P Nonce : Type}
    (pcall : AbstractCore.PrivateCall P)
    (node : AbstractCore.Node) (dest : NodeID)
    (ctx : CoreAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractCore.ExtraTransition P) (evt : Event) (now : Time) :
    let n :=
      AbstractCore.learn pcall node ⟨.local_ dest ctx l, abs⟩ evt now
    (n.epoch = node.epoch ∧ n.ecert = node.ecert) ∨
    (n.epoch > node.epoch ∧ ctx.checkEpoch n.epoch n.ecert () = true) := by
  unfold AbstractCore.learn
  split
  next hok =>
    unfold AbstractCore.LearnOk at hok
    dsimp only at hok
    cases evt with
    | message msg sigs =>
      dsimp only at hok ⊢
      obtain ⟨hs, hgt, hce⟩ := hok
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hs
      rw [hc] at hgt hce ⊢
      simp only [Option.get!_some] at hgt hce
      unfold AbstractCore.adopt
      simp only [hgt, ↓reduceIte, true_and]
      exact Or.inr hce
    | _ => exact absurd hok id
  · exact Or.inl ⟨rfl, rfl⟩

theorem track_keeps_aux (node : AbstractCore.Node)
    (entered : Option (SeqNum × Nat)) (voting : Option Nat) :
    let n := AbstractCore.track node entered voting
    n.epoch = node.epoch ∧ n.ecert = node.ecert ∧
      n.proposed = node.proposed := by
  unfold AbstractCore.track
  cases entered <;> cases voting <;> dsimp only
  all_goals first
    | exact ⟨rfl, rfl, rfl⟩
    | (split_ifs <;> exact ⟨rfl, rfl, rfl⟩)

theorem store_keeps_aux (node : AbstractCore.Node) (f : Option
        (SeqNum × Nat × ValueCertificate)) :
    let n := AbstractCore.store node f
    n.epoch = node.epoch ∧ n.ecert = node.ecert ∧
      n.proposed = node.proposed := by
  unfold AbstractCore.store
  cases f <;> dsimp only
  all_goals first
    | exact ⟨rfl, rfl, rfl⟩
    | (split_ifs <;> exact ⟨rfl, rfl, rfl⟩)

theorem adopt_shape_aux (node : AbstractCore.Node)
    (nc : Option (Nat × ViewProof)) (now : Time) :
    let n := AbstractCore.adopt node nc now
    (nc.isSome = true ∧ nc.get!.1 > node.epoch →
      n.epoch = nc.get!.1 ∧ n.ecert = nc.get!.2 ∧ n.proposed = ∅) ∧
    (¬ (nc.isSome = true ∧ nc.get!.1 > node.epoch) →
      n.epoch = node.epoch ∧ n.ecert = node.ecert ∧
        n.proposed = node.proposed) := by
  unfold AbstractCore.adopt
  cases nc with
  | none => simp
  | some c =>
    by_cases h : c.1 > node.epoch
    · simp [h]
    · simp [h]

theorem count_keeps_aux {P2 : Type} (pcall : AbstractCore.PrivateCall P2)
    (priv : P2) (params : AbstractCore.Parameters) (size : NodeID)
    (node : AbstractCore.Node) (evt : Event) :
    let n := AbstractCore.count pcall priv params size node evt
    n.epoch = node.epoch ∧ n.ecert = node.ecert ∧ n.proposed = node.proposed ∧
      n.inflight = node.inflight := by
  have hc := count_frame pcall priv params size node evt
  exact ⟨congrArg (·.epoch) hc, congrArg (·.ecert) hc, congrArg (·.proposed) hc,
    congrArg (·.inflight) hc⟩

theorem mcNode4_epoch_aux {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2)
    (crypto : Cryptosystem Nonce) (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with | .local_ _ _ _ => True | .global _ => False) :
    match mtr.base with
    | .local_ _ ctx _ =>
      let node2 := mcNode2 mst mtr node
      let node4 := mcNode4 pcall crypto mst mtr node
      (node4.epoch = node2.epoch ∧ node4.ecert = node2.ecert) ∨
      (node4.epoch > node2.epoch ∧ ctx.checkEpoch node4.epoch
          node4.ecert () = true)
    | .global _ => True := by
  obtain ⟨base, abs⟩ := mtr
  cases base with
  | global g => trivial
  | local_ dest ctx l =>
  dsimp only
  have ht := track_keeps_aux (AbstractCore.mark
    (mcNode3 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node) (ctx.proposed))
    (ctx.entered) (ctx.voting)
  have hm :=
      mark_bounds (mcNode3 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node)
      (ctx.proposed)
  have h4 : mcNode4 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node =
      AbstractCore.track (AbstractCore.mark
        (mcNode3 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node)
          (ctx.proposed))
        (ctx.entered) (ctx.voting) := rfl
  rw [h4, ht.1, ht.2.1, hm.2.1, hm.2.2.2.1]
  unfold mcNode3
  dsimp only
  cases l with
  | interrupt =>
    exact Or.inl ⟨(admit_keeps_aux _ _ _ _ _ _ _).1,
      (admit_keeps_aux _ _ _ _ _ _ _).2.1⟩
  | _ =>
    dsimp only
    generalize hna : AbstractCore.admit_ _ _ _ _ _ _ _ = na
    have ha := hna ▸ admit_keeps_aux _ _ _ _ _ _ _
    generalize hnl : AbstractCore.learn pcall na _ _ _ = nl
    have hl := hnl ▸ learn_epoch_aux _ _ _ _ _ _ _ _
    generalize hnk : AbstractCore.keepAnswer pcall nl _ _ _ = nk
    have hk := hnk ▸ keepAnswer_keeps_aux (Nonce := Nonce) _ _ _ _ _
    rw [(count_keeps_aux _ _ _ _ _ _).1, (count_keeps_aux _ _ _ _ _ _).2.1,
      hk.1, hk.2.1, ← ha.1, ← ha.2.1]
    exact hl

theorem mcNode2_shape_aux {P2 Nonce : Type} (mst : AbstractCore.State P2)
    (dest : NodeID) (ctx : CoreAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractCore.ExtraTransition P2)
    (node : AbstractCore.Node) :
    let mtr : AbstractCore.Transition P2 Nonce :=
      ⟨.local_ dest ctx l, abs⟩
    let n0 := AbstractCore.adopt node (ctx.newCertificate)
      (mcNow mst mtr node)
    let n2 := mcNode2 mst mtr node
    n2.epoch = n0.epoch ∧ n2.ecert = n0.ecert ∧ n2.proposed = n0.proposed := by
  intro mtr n0 n2
  have hs := store_keeps_aux n0 (ctx.fetched)
  have hr := release_bounds (AbstractCore.store n0 (ctx.fetched))
      (ctx.executed)
  simp only [n2, mcNode2, mtr]
  split
  · simp only [AbstractCore.unflight]
    exact ⟨hr.2.2.1.trans hs.1, hr.2.2.2.1.trans hs.2.1,
        hr.2.2.2.2.trans hs.2.2⟩
  · exact ⟨hr.2.2.1.trans hs.1, hr.2.2.2.1.trans hs.2.1,
        hr.2.2.2.2.trans hs.2.2⟩

theorem mc_epoch_pure_aux {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False)
    (h2 : match mtr.base with
      | .local_ _ ctx _ =>
        (ctx.newCertificate).isSome = true →
          ctx.checkEpoch (ctx.newCertificate).get!.1
            (ctx.newCertificate).get!.2 () = true
      | .global _ => False) :
    match mtr.base with
    | .local_ _ ctx _ =>
      let n' :=
          AbstractCore.nextNodeLocal pcall crypto codec mst mtr node
      (n'.epoch = node.epoch ∧ n'.ecert = node.ecert) ∨
      (n'.epoch > node.epoch ∧ ctx.checkEpoch n'.epoch n'.ecert () = true)
    | .global _ => True := by
  obtain ⟨-, -, hde, hdc, -⟩ :=
      mc_decompose pcall crypto codec mst mtr node h1
  have h4 := mcNode4_epoch_aux pcall crypto mst mtr node
  obtain ⟨base, abs⟩ := mtr
  cases base with
  | global g => trivial
  | local_ dest ctx l =>
  dsimp only at h2 h4 hde hdc ⊢
  specialize h4 trivial
  obtain ⟨h2e, h2c, -⟩ := mcNode2_shape_aux mst dest ctx l abs node
  obtain ⟨ha1, ha2⟩ := adopt_shape_aux node (ctx.newCertificate)
    (mcNow mst ⟨.local_ dest ctx l, abs⟩ node)
  rw [hde, hdc]
  rw [h2e, h2c] at h4
  by_cases hA : (ctx.newCertificate).isSome = true ∧
      (ctx.newCertificate).get!.1 > node.epoch
  · obtain ⟨e1, e2, -⟩ := ha1 hA
    rw [e1, e2] at h4
    rcases h4 with ⟨f1, f2⟩ | ⟨f1, f2⟩
    · right; rw [f1, f2]; exact ⟨hA.2, h2 hA.1⟩
    · right; exact ⟨by omega, f2⟩
  · obtain ⟨e1, e2, -⟩ := ha2 hA
    rw [e1, e2] at h4
    rcases h4 with ⟨f1, f2⟩ | ⟨f1, f2⟩
    · left; exact ⟨f1, f2⟩
    · right; exact ⟨f1, f2⟩

theorem mcNode5_low_aux {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2)
    (crypto : Cryptosystem Nonce) (mst : AbstractCore.State P2)
    (dest : NodeID) (ctx : CoreAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractCore.ExtraTransition P2)
    (node : AbstractCore.Node) :
    (mcNode5 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node).ledger.low =
      node.ledger.low := by
  unfold mcNode5
  dsimp only
  exact LeafStep.step_low _ _ _ _ _ _

theorem mcNode4_epoch {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2)
    (crypto : Cryptosystem Nonce) (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with | .local_ _ _ _ => True | .global _ => False) :
    match mtr.base with
    | .local_ _ ctx _ =>
      let node2 := mcNode2 mst mtr node
      let node4 := mcNode4 pcall crypto mst mtr node
      (node4.epoch = node2.epoch ∧ node4.ecert = node2.ecert) ∨
      (node4.epoch > node2.epoch ∧ ctx.checkEpoch node4.epoch
          node4.ecert () = true)
    | .global _ => True :=
  mcNode4_epoch_aux pcall crypto mst mtr node h1

theorem mcNode4_keeps_aux {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2)
    (crypto : Cryptosystem Nonce) (mst : AbstractCore.State P2)
    (dest : NodeID) (ctx : CoreAPI.Context)
    (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractCore.ExtraTransition P2)
    (node : AbstractCore.Node) :
    (mcNode4 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node).epoch =
      (mcNode3 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node).epoch ∧
    (mcNode4 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node).ecert =
      (mcNode3 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node).ecert := by
  have ht := track_keeps_aux (AbstractCore.mark
    (mcNode3 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node) (ctx.proposed))
    (ctx.entered) (ctx.voting)
  have hm :=
      mark_bounds (mcNode3 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node)
      (ctx.proposed)
  exact ⟨ht.1.trans hm.2.1, ht.2.1.trans hm.2.2.2.1⟩

theorem live_arrOk_iff (mn : AbstractCore.Node) :
    ArrOk mn ↔ (∀ x ∈ mn.arrivals, x ∈ mn.held) ∧
      (∀ k, k ∈ mn.held → k ∈ mn.arrivals) ∧
      mn.arrivals.Nodup ∧ (∀ k, k ∈ mn.inflight → k ∈ mn.held) := by
  unfold ArrOk
  have e1 : (∀ i : Nat, i < mn.arrivals.length → mn.arrivals[i]! ∈ mn.held) ↔
      (∀ x ∈ mn.arrivals, x ∈ mn.held) := by
    constructor
    · intro h x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have := h i hi; rwa [getElem!_pos _ i hi] at this
    · intro h i hi
      rw [getElem!_pos _ i hi]; exact h _ (List.getElem_mem hi)
  have e2 : (∀ i j : Nat, i < j ∧ j < mn.arrivals.length → mn.arrivals[i]! ≠
      mn.arrivals[j]!) ↔ mn.arrivals.Nodup := by
    rw [List.nodup_iff_injective_get]
    constructor
    · intro h ⟨i, hi⟩ ⟨j, hj⟩ hij
      simp only [List.get_eq_getElem] at hij
      rcases Nat.lt_trichotomy i j with h' | h' | h'
      · exact absurd
            (by rw [getElem!_pos _ i hi, getElem!_pos _ j hj]; exact hij)
            (h i j ⟨h', hj⟩)
      · exact Fin.ext h'
      · exact absurd
          (by rw [getElem!_pos _ i hi, getElem!_pos _ j hj]; exact hij.symm)
          (h j i ⟨h', hi⟩)
    · intro h i j ⟨hij, hj⟩ heq
      rw [getElem!_pos _ i (by omega), getElem!_pos _ j hj] at heq
      have := h (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, hj⟩) heq
      simp at this; omega
  rw [e1, e2]

theorem live_arrOk_congr {m n : AbstractCore.Node} (h : ArrOk m)
    (h1 : n.held = m.held)
    (h2 : n.arrivals = m.arrivals) (h3 : ∀ k, k ∈ n.inflight → k ∈ m.inflight) :
    ArrOk n := by
  rw [live_arrOk_iff] at h ⊢
  obtain ⟨a, b, c, d⟩ := h
  rw [h1, h2]
  exact ⟨a, b, c, fun k hk => d k (h3 k hk)⟩

theorem live_remove_filter (xs : List CoreAPI.Key)
    (key : CoreAPI.Key) :
    CoreAPI.remove xs key = xs.filter (fun x => x ≠ key) := by
  induction xs with
  | nil => simp [CoreAPI.remove]
  | cons a as ih =>
    rw [CoreAPI.remove]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero, List.drop_one, List.tail_cons]
    rw [ih]
    by_cases hk : a = key <;> simp [hk]

theorem live_arr_release (node : AbstractCore.Node)
    (keys : List CoreAPI.Key)
    (h : ArrOk node) : ArrOk (AbstractCore.release node keys) := by
  induction keys generalizing node with
  | nil => simpa [AbstractCore.release]
  | cons k ks ih =>
    rw [AbstractCore.release]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero, List.drop_one, List.tail_cons]
    apply ih
    unfold AbstractCore.releaseKey
    split
    · rw [live_arrOk_iff] at h ⊢
      obtain ⟨a, b, c, d⟩ := h
      simp only [live_remove_filter]
      refine ⟨?_, ?_, c.filter _, ?_⟩
      · intro x hx
        simp only [List.mem_filter, decide_eq_true_eq] at hx
        simp [hx.2, a x hx.1]
      · intro k hk
        simp only [Dafny.Map.mem_erase] at hk
        simp [hk.1, b k hk.2]
      · intro k hk
        simp only [Dafny.Map.mem_erase] at hk ⊢
        exact ⟨hk.1, d k hk.2⟩
    · exact h

theorem live_arr_mark (node : AbstractCore.Node)
    (marks : List (SeqNum × Option CoreAPI.Key))
    (h : ArrOk node) : ArrOk (AbstractCore.mark node marks) := by
  induction marks generalizing node with
  | nil => simpa [AbstractCore.mark]
  | cons m ms ih =>
    rw [AbstractCore.mark]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero, List.drop_one, List.tail_cons]
    obtain ⟨slot, okey⟩ := m
    dsimp only
    apply ih
    split
    · split
      next k hk =>
        rw [live_arrOk_iff] at h ⊢
        obtain ⟨a, b, c, d⟩ := h
        refine ⟨a, b, c, ?_⟩
        intro k' hk'
        simp only [Dafny.Map.mem_insert] at hk'
        rcases hk' with rfl | hk'
        · exact hk
        · exact d k' hk'
      · exact live_arrOk_congr h rfl rfl (fun k hk => hk)
    · exact live_arrOk_congr h rfl rfl (fun k hk => hk)

theorem live_arr_track (node : AbstractCore.Node)
    (entered : Option (SeqNum × Nat)) (voting : Option Nat) (h : ArrOk node) :
    ArrOk (AbstractCore.track node entered voting) := by
  unfold AbstractCore.track
  cases entered <;> cases voting <;> simp only [] <;> (try split_ifs) <;>
    exact live_arrOk_congr h rfl rfl (fun k hk => hk)

theorem live_arr_admit
    (params : AbstractCore.Parameters)
    (node : AbstractCore.Node) (size : NodeID)
    (expected : CoreAPI.ExpectedQ) (wellformed : Runtime.Message → Bool)
    (oc : Option CoreAPI.Candidate) (now : Time) (h : ArrOk node) :
    ArrOk (AbstractCore.admit_ params node size expected
        wellformed oc now) := by
  rcases oc with _ | c
  · unfold AbstractCore.admit_
    split <;> exact h
  unfold AbstractCore.admit_
  split
  next hok =>
    simp only [AbstractCore.AdmitOk] at hok
    obtain ⟨-, hnh, -⟩ := hok
    dsimp only
    rw [live_arrOk_iff] at h ⊢
    obtain ⟨a, b, c', d⟩ := h
    have hna : c.key ∉ node.arrivals := fun hm => hnh (a _ hm)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      simp only [Dafny.Map.mem_insert]
      rcases hx with hx | hx
      · exact Or.inr (a x hx)
      · exact Or.inl hx
    · intro k hk
      simp only [Dafny.Map.mem_insert] at hk
      simp only [List.mem_append, List.mem_singleton]
      rcases hk with hk | hk
      · exact Or.inr hk
      · exact Or.inl (b k hk)
    · exact c'.append (List.nodup_singleton _) (by simpa using hna)
    · intro k hk
      simp only [Dafny.Map.mem_insert]
      exact Or.inr (d k hk)
  · exact h

theorem live_arr4 {P2 Nonce : Type} (pcall : AbstractCore.PrivateCall P2)
    (crypto : Cryptosystem Nonce) (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node) (h2 : ArrOk node) :
    ArrOk (mcNode4 pcall crypto mst mtr node) := by
  have hAdopt : ∀ (n : AbstractCore.Node) c now, ArrOk n →
      ArrOk (AbstractCore.adopt n c now) := by
    intro n c now h
    unfold AbstractCore.adopt
    split
    · split
      · exact live_arrOk_congr h rfl rfl (by simp [Dafny.Map.empty])
      · exact h
    · exact h
  obtain ⟨base, ab⟩ := mtr
  cases base with
  | global g => exact h2
  | local_ dest ctx l =>
  have h2' : ArrOk (mcNode2 mst ⟨.local_ dest ctx l, ab⟩ node) := by
    have h0 : ArrOk (AbstractCore.store (AbstractCore.adopt node
        (ctx.newCertificate) (mcNow mst ⟨.local_ dest ctx l, ab⟩ node))
          (ctx.fetched)) := by
      have := hAdopt node (ctx.newCertificate)
          (mcNow mst ⟨.local_ dest ctx l, ab⟩ node) h2
      unfold AbstractCore.store
      split
      · split
        · exact live_arrOk_congr this rfl rfl (fun k hk => hk)
        · exact this
      · exact this
    have h1 := live_arr_release _ (ctx.executed) h0
    simp only [mcNode2]
    split
    · exact live_arrOk_congr h1 rfl rfl (by
        intro k hk
        simp only [AbstractCore.unflight, Dafny.Map.mem_filter] at hk
        exact hk.1)
    · exact h1
  have h3 : ArrOk (mcNode3 pcall crypto mst ⟨.local_ dest ctx l, ab⟩ node) := by
    have ha := live_arr_admit mst.extra.params _
          mst.extra.params.issuers ctx.expected ctx.wellformed
          (AbstractCore.offered pcall ctx
            (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)))
          (mcNow mst ⟨.local_ dest ctx l, ab⟩ node) h2'
    simp only [mcNode3]
    split
    · exact ha
    · refine live_arrOk_congr (m := AbstractCore.learn pcall
        (AbstractCore.admit_ mst.extra.params
          (mcNode2 mst ⟨.local_ dest ctx l, ab⟩ node) mst.extra.params.issuers
            ctx.expected ctx.wellformed
          (AbstractCore.offered pcall ctx
            (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l)))
          (mcNow mst ⟨.local_ dest ctx l, ab⟩ node))
        ⟨.local_ dest ctx l, ab⟩
          (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l))
          (mcNow mst ⟨.local_ dest ctx l, ab⟩ node)) ?_ ?_ ?_ ?_
      · unfold AbstractCore.learn
        split
        · split
          · exact hAdopt _ _ _ ha
          · exact ha
        · exact ha
      all_goals
        simp only [AbstractCore.count, AbstractCore.keepAnswer]
        repeat' split
        all_goals simp
  simp only [mcNode4]
  exact live_arr_track _ _ _ (live_arr_mark _ _ h3)

theorem live_staleKeys_has (keys : List CoreAPI.Key)
    (l : ExecutionLedger.Ledger) (k : CoreAPI.Key)
    (h : k ∈ keys ∧ k.2 < ExecutionLedger.expected l k.1) :
    k ∈ AbstractCore.staleKeys keys l := by
  induction keys with
  | nil => exact absurd h.1 (by simp)
  | cons a t ih =>
    rw [AbstractCore.staleKeys]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero,
      List.drop_succ_cons, List.drop_zero, List.mem_append]
    rcases List.mem_cons.mp h.1 with he | ht
    · subst he; left; simp [h.2]
    · right; exact ih ⟨ht, h.2⟩

theorem live_stabilize_release {P2 : Type}
    (pcall : AbstractCore.PrivateCall P2) (priv : P2) (stable : Option
        (SeqNum × Runtime.Message × Runtime.Message))
    (node node1 : AbstractCore.Node)
    (ledger : ExecutionLedger.Ledger) (size allot : Nat)
    (h : AllocOk node size allot ∧ ArrOk node)
    (hs : MCStabilizes pcall priv node.ledger.low stable)
    (e1 : node1.held = node.held) (e2 : node1.load = node.load)
    (e3 : node1.allocation = node.allocation)
    (e4 : node1.arrivals = node.arrivals)
    (e5 : ∀ k, k ∈ node1.inflight → k ∈ node.inflight)
    (e8 : node1.ledger = ledger) :
    let n' := AbstractCore.release node1
      (AbstractCore.staleKeys node.arrivals ledger)
    (AllocOk n' size allot ∧ ArrOk n') ∧
    (∀ k, k ∈ n'.held → k ∈ node.held ∧ n'.held.get! k = node.held.get! k) ∧
    (MCStabilizes pcall priv node.ledger.low stable →
      ∀ k, k ∈ n'.held → k.2 ≥ ExecutionLedger.expected n'.ledger k.1) ∧
    (¬ MCStabilizes pcall priv node.ledger.low stable → n' = node) := by
  intro n'
  have hA1 : AllocOk node1 size allot :=
      alloc_same node _ size allot h.1 ⟨e1, e2, e3⟩
  have hR1 : ArrOk node1 := live_arrOk_congr h.2 e1 e4 e5
  have hRL :=
      release_live node1 (AbstractCore.staleKeys node.arrivals ledger)
      size allot hA1
  have hRF :=
      release_frame node1 (AbstractCore.staleKeys node.arrivals ledger)
  have hAR := live_arr_release node1
      (AbstractCore.staleKeys node.arrivals ledger) hR1
  obtain ⟨r1, r2, -⟩ := hRL
  have hrl : n'.ledger = node1.ledger := by
    have := congrArg AbstractCore.Node.ledger hRF; simpa using this
  refine ⟨⟨r1, hAR⟩, fun k hk => ?_, fun _ k hk => ?_, fun hn => absurd hs hn⟩
  · obtain ⟨a, -, b⟩ := r2 k hk
    rw [e1] at a b; exact ⟨a, b⟩
  · obtain ⟨a, b, -⟩ := r2 k hk
    rw [hrl, e8]
    by_contra hlt
    rw [e1] at a
    exact b (live_staleKeys_has node.arrivals ledger k
      ⟨((live_arrOk_iff node).1 h.2).2.1 k a, Nat.lt_of_not_le hlt⟩)

theorem live_stabilize_live {P2 : Type}
    (pcall : AbstractCore.PrivateCall P2) (priv : P2)
    (node : AbstractCore.Node) (stable : Option
        (SeqNum × Runtime.Message × Runtime.Message))
    (size allot : Nat) (h : AllocOk node size allot ∧ ArrOk node) :
    let n' := AbstractCore.stabilize pcall priv node stable
    (AllocOk n' size allot ∧ ArrOk n') ∧
    (∀ k, k ∈ n'.held → k ∈ node.held ∧ n'.held.get! k = node.held.get! k) ∧
    (MCStabilizes pcall priv node.ledger.low stable →
      ∀ k, k ∈ n'.held → k.2 ≥ ExecutionLedger.expected n'.ledger k.1) ∧
    (¬ MCStabilizes pcall priv node.ledger.low stable → n' = node) := by
  intro n'
  by_cases hs : MCStabilizes pcall priv node.ledger.low stable
  · obtain ⟨hsome, hgt, hck⟩ := hs
    cases stable with
    | none => simp at hsome
    | some sv =>
    simp only [Option.get!_some] at hgt hck
    have hn' : n' = AbstractCore.release
        { node with
          ledger := ExecutionLedger.install node.ledger sv.1
            (CheckpointCodec.decodeState sv.2.2).cnts,
          scert := sv.2.1,
          sstate := sv.2.2,
          proposed := node.proposed.filter (fun n => n ≥ sv.1),
          inflight := node.inflight.filter
              (fun k => decide (node.inflight.get! k ≥ sv.1)),
          fetched := node.fetched.filter (fun n => decide (n ≥ sv.1)),
          snaps := node.snaps.filter (fun n => decide (n > sv.1)),
          ckvotes := node.ckvotes.filter (fun n => decide (n > sv.1)) }
        (AbstractCore.staleKeys node.arrivals
            (ExecutionLedger.install node.ledger sv.1
            (CheckpointCodec.decodeState sv.2.2).cnts)) := by
      simp only [n', AbstractCore.stabilize, hgt, hck,
          and_self, ↓reduceIte]
    rw [hn']
    exact live_stabilize_release pcall priv (some sv) node _ _ size allot h
      ⟨hsome, hgt, hck⟩ rfl rfl rfl rfl
        (fun k hk => by simp only [Dafny.Map.mem_filter] at hk; exact hk.1)
      rfl
  · have hn' : n' = node := by
      simp only [n', AbstractCore.stabilize]
      split
      next sv =>
        split
        · rename_i hc; exact absurd ⟨rfl, hc.1, hc.2⟩ hs
        · rfl
      · rfl
    rw [hn']
    exact ⟨h, fun k hk => ⟨hk, rfl⟩, fun h' => absurd h' hs,
        fun _ => rfl⟩

theorem held_fresh_core {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (mn : AbstractCore.Node)
    (h1 : match mtr.base with | .local_ _ _ _ => True | .global _ => False)
    (h2 : AllocOk mn mst.extra.params.issuers mst.extra.params.allotment ∧ ArrOk mn)
    (h3 : ∀ k, k ∈ mn.held → k.2 ≥ ExecutionLedger.expected mn.ledger k.1)
    (h5 : match mtr.base with
      | .local_ dest _ _ => dest < mst.nodes.length
      | .global _ => False)
    (h6 : match mtr.base with
      | .local_ _ ctx l => ¬ (match l with | .timeout _ => True | _ => False) →
        let x0 := (mcNode5 pcall crypto mst mtr mn).ledger
        let xn' := (AbstractCore.nextNodeLocal pcall crypto codec
            mst mtr mn).ledger
        (∀ s : NodeID,
          ExecutionLedger.expected x0 s ≥ ExecutionLedger.expected mn.ledger
            s) ∧
        (∀ s : NodeID, s < mst.extra.params.issuers →
          ExecutionLedger.expected xn' s ≥ ExecutionLedger.expected x0 s) ∧
        (∀ s : NodeID, ctx.expected s = ExecutionLedger.expected x0 s) ∧
        (∀ (s : NodeID) (j : Nat), ExecutionLedger.expected mn.ledger s ≤ j ∧
            j < ExecutionLedger.expected x0 s →
          (s, j) ∈ ctx.executed)
      | .global _ => False) :
    match mtr.base with
    | .local_ _ _ _ =>
      let n' := AbstractCore.nextNodeLocal pcall crypto codec mst mtr mn
      AllocOk n' mst.extra.params.issuers mst.extra.params.allotment ∧
      (∀ k, k ∈ n'.held → k.2 ≥ ExecutionLedger.expected n'.ledger k.1)
    | .global _ => True := by
  obtain ⟨base, ab⟩ := mtr
  cases base with
  | global g => trivial
  | local_ dest ctx l =>
  dsimp only at h5 h6 ⊢
  set mtr : AbstractCore.Transition P2 Nonce :=
      ⟨.local_ dest ctx l, ab⟩ with hmtr
  set n' :=
      AbstractCore.nextNodeLocal pcall crypto codec mst mtr mn with hn'
  by_cases ht : (match l with | .timeout _ => True | _ => False)
  · have hT := mc_live_timeout pcall crypto codec mst mtr mn ht
    obtain ⟨hh, hlo, hal, -⟩ := hT
    have hL : n'.ledger = mn.ledger := by
      have hL0 := mc_ledger pcall crypto codec mst mtr mn trivial
      simp only [mtr] at hL0
      rw [hL0]
      cases l with
      | timeout t => simp
      | _ => exact ht.elim
    refine ⟨alloc_same mn n' _ _ h2.1 ⟨hh, hlo, hal⟩, ?_⟩
    intro k hk
    rw [hh] at hk
    rw [hL]; exact h3 k hk
  · obtain ⟨g1, g2, g3, g4⟩ := h6 ht
    set node2 := mcNode2 mst mtr mn
    set node4 := mcNode4 pcall crypto mst mtr mn
    set node5 := mcNode5 pcall crypto mst mtr mn
    have h3' := mc_live3 mst mtr mn trivial h2.1
    obtain ⟨hA3, hk3, -⟩ := h3'
    have h4' := mc_live4 pcall crypto mst mtr mn trivial hA3
    obtain ⟨hA4, hk4, -⟩ := h4'
    have hR4 : ArrOk node4 := live_arr4 pcall crypto mst mtr mn h2.2
    have hfresh4 : ∀ k, k ∈ node4.held →
        k.2 ≥ ExecutionLedger.expected node5.ledger k.1 := by
      intro k hk
      rcases hk4 k hk with ⟨hk3', -⟩ | ⟨hok, hkeq⟩
      · obtain ⟨hkm, hkx, -⟩ := hk3 k hk3'
        by_contra hlt
        exact hkx (g4 k.1 k.2 ⟨h3 k hkm, Nat.lt_of_not_le hlt⟩)
      · obtain ⟨c, hoc, rfl⟩ := hkeq
        rw [← g3 c.key.1]
        simp only [hoc, AbstractCore.AdmitOk] at hok
        exact hok.2.2.1
    have hF5 := mcNode5_frame pcall crypto mst mtr mn trivial
    have e5h : node5.held = node4.held := by
      have := congrArg AbstractCore.Node.held hF5; simpa using this
    have e5l : node5.load = node4.load := by
      have := congrArg AbstractCore.Node.load hF5; simpa using this
    have e5a : node5.allocation = node4.allocation := by
      have := congrArg AbstractCore.Node.allocation hF5; simpa using this
    have e5r : node5.arrivals = node4.arrivals := by
      have := congrArg AbstractCore.Node.arrivals hF5; simpa using this
    have e5i : node5.inflight = node4.inflight := by
      have := congrArg AbstractCore.Node.inflight hF5; simpa using this
    set ns := AbstractCore.snapshot mst.extra.params mst.extra.params.issuers
        mn.ledger node5 mtr
    have hSF := snapshot_frame (P2 := P2) (Nonce := Nonce) mst.extra.params
      mst.extra.params.issuers mn.ledger node5 mtr trivial
    have esh : ns.held = node5.held := by
      have := congrArg AbstractCore.Node.held hSF; simpa using this
    have esl : ns.load = node5.load := by
      have := congrArg AbstractCore.Node.load hSF; simpa using this
    have esa : ns.allocation = node5.allocation := by
      have := congrArg AbstractCore.Node.allocation hSF; simpa using this
    have esr : ns.arrivals = node5.arrivals := by
      have := congrArg AbstractCore.Node.arrivals hSF; simpa using this
    have esi : ns.inflight = node5.inflight := by
      have := congrArg AbstractCore.Node.inflight hSF; simpa using this
    have esL : ns.ledger = node5.ledger := by
      have := congrArg AbstractCore.Node.ledger hSF; simpa using this
    have hAs : AllocOk ns mst.extra.params.issuers mst.extra.params.allotment :=
      alloc_same node4 ns _ _ hA4
        ⟨by rw [esh, e5h], by rw [esl, e5l], by rw [esa, e5a]⟩
    have hRs : ArrOk ns :=
      live_arrOk_congr hR4 (by rw [esh, e5h]) (by rw [esr, e5r])
      (fun k hk => by rw [esi, e5i] at hk; exact hk)
    have hstep := mc_step pcall crypto codec mst mtr mn ht
    simp only [mtr] at hstep
    rw [← hmtr, ← hn'] at hstep
    obtain ⟨⟨hAn, -⟩, hheld, hstab, hnstab⟩ :=
      live_stabilize_live pcall mst.extra.priv ns (ctx.stable)
        mst.extra.params.issuers mst.extra.params.allotment ⟨hAs, hRs⟩
    have en'h : n'.held = (AbstractCore.stabilize pcall mst.extra.priv ns
        (ctx.stable)).held := by rw [hstep]
    have en'l : n'.ledger =
        (AbstractCore.stabilize pcall mst.extra.priv ns
        (ctx.stable)).ledger := by rw [hstep]
    have hAn' : AllocOk n' mst.extra.params.issuers mst.extra.params.allotment := by
      rw [hstep]; exact alloc_same _ _ _ _ hAn ⟨rfl, rfl, rfl⟩
    refine ⟨hAn', fun k hk => ?_⟩
    rw [en'h] at hk
    rw [en'l]
    by_cases hS :
        MCStabilizes pcall mst.extra.priv ns.ledger.low (ctx.stable)
    · exact hstab hS k hk
    · rw [hnstab hS] at hk ⊢
      rw [esL]
      rw [esh, e5h] at hk
      exact hfresh4 k hk

theorem live_store_fetched2 (node : AbstractCore.Node) (f : Option
        (SeqNum × Nat × ValueCertificate)) (m : SeqNum)
    (hm : m ∈ (AbstractCore.store node f).fetched) : (m ∈ node.fetched ∧
      (AbstractCore.store node f).fetched.get! m = node.fetched.get! m) ∨
    (f.isSome = true ∧ m = f.get!.1 ∧
      (AbstractCore.store node f).fetched.get! m =
        (f.get!.2.1, f.get!.2.2)) := by
  cases f with
  | none => exact Or.inl ⟨hm, rfl⟩
  | some f =>
    unfold AbstractCore.store at hm ⊢
    dsimp only at hm ⊢
    split_ifs at hm ⊢ with hf
    · by_cases he : m = f.1
      · subst he
        refine Or.inr ⟨rfl, rfl, ?_⟩
        simp [Dafny.Map.get!]
      · have hne : m ≠ f.1 := he
        simp only [Dafny.Map.mem_insert, he, false_or] at hm
        refine Or.inl ⟨hm, ?_⟩
        simp [Dafny.Map.get!, Dafny.Map.get?_insert_of_ne _ _ _ _ hne]
    · exact Or.inl ⟨hm, rfl⟩

theorem fetched_core {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (mn : AbstractCore.Node)
    (ok : SeqNum → Nat × ValueCertificate → Prop)
    (h1 : match mtr.base with | .local_ _ _ _ => True | .global _ => False)
    (h2 : AllocOk mn mst.extra.params.issuers mst.extra.params.allotment)
    (h3 : ∀ m, m ∈ mn.fetched → ok m (mn.fetched.get! m))
    (h4 : match mtr.base with
      | .local_ _ ctx l =>
        ¬ (match l with | .timeout _ => True | _ => False) ∧
          (ctx.fetched).isSome = true → ok (ctx.fetched).get!.1
            ((ctx.fetched).get!.2.1, (ctx.fetched).get!.2.2)
      | .global _ => False)
    (h5 : match mtr.base with
      | .local_ _ ctx l =>
        ¬ (match l with | .timeout _ => True | _ => False) →
          ∀ m : SeqNum, (ctx.decisionOf m).isSome = true →
            ok m (ctx.decisionOf m).get!
      | .global _ => False) :
    let n' := AbstractCore.nextNodeLocal pcall crypto codec mst mtr mn
    ∀ m, m ∈ n'.fetched → ok m (n'.fetched.get! m) := by
  intro n'
  obtain ⟨base, ab⟩ := mtr
  cases base with
  | global g => exact h1.elim
  | local_ dest ctx l =>
  by_cases ht :
      (match (generalizing := false) l with | .timeout _ => True | _ => False)
  · have hT :=
        mc_live_timeout pcall crypto codec mst ⟨.local_ dest ctx l, ab⟩ mn ht
    obtain ⟨-, -, -, hf, -⟩ := hT
    intro m hm
    have hf' : n'.fetched = mn.fetched := hf
    rw [hf'] at hm ⊢
    exact h3 m hm
  · have h3' := mc_live3 mst ⟨.local_ dest ctx l, ab⟩ mn trivial h2
    obtain ⟨hA3, -, -, hf3, -⟩ := h3'
    have h4' :=
        mc_live4 pcall crypto mst ⟨.local_ dest ctx l, ab⟩ mn trivial hA3
    obtain ⟨-, -, -, -, hk4, hn4, -⟩ := h4'
    have hP := mc_post pcall crypto codec mst ⟨.local_ dest ctx l, ab⟩ mn ht
    have hF5 :=
        mcNode5_frame pcall crypto mst ⟨.local_ dest ctx l, ab⟩ mn trivial
    have e5f : (mcNode5 pcall crypto mst ⟨.local_ dest ctx l, ab⟩ mn).fetched =
        (mcNode4 pcall crypto mst ⟨.local_ dest ctx l, ab⟩ mn).fetched := by
      have := congrArg AbstractCore.Node.fetched hF5; simpa using this
    have hsub : ∀ m, m ∈ n'.fetched →
        m ∈ (mcNode4 pcall crypto mst ⟨.local_ dest ctx l, ab⟩ mn).fetched ∧
        n'.fetched.get! m =
          (mcNode4 pcall crypto mst ⟨.local_ dest ctx l, ab⟩ mn).fetched.get!
          m := by
      intro m hm
      obtain ⟨-, -, -, -, -, -, -, -, -, hif, -⟩ := hP
      rw [← e5f]
      split_ifs at hif with hS
      · obtain ⟨-, -, -, hff⟩ := hif
        have hff' : n'.fetched = _ := hff
        rw [hff'] at hm ⊢
        simp only [Dafny.Map.mem_filter] at hm
        exact ⟨hm.1, Dafny.Map.get!_filter_of _ _ m hm.2⟩
      · have := congrArg AbstractCore.Node.fetched hif
        simp only at this
        have hff' : n'.fetched = _ := this
        rw [hff'] at hm ⊢
        exact ⟨hm, rfl⟩
    intro m hm
    obtain ⟨hm4, he4⟩ := hsub m hm
    rw [he4]
    by_cases h3m : m ∈ (mcNode2 mst ⟨.local_ dest ctx l, ab⟩ mn).fetched
    · rw [(hk4 m h3m).2]
      rw [hf3] at h3m ⊢
      rcases live_store_fetched2 mn (ctx.fetched) m
          h3m with ⟨hm0, he⟩ | ⟨hs, hme, he⟩
      · rw [he]; exact h3 m hm0
      · rw [he, hme]; exact h4 ⟨ht, hs⟩
    · obtain ⟨-, -, -, -, hdo, he⟩ := hn4 m ⟨hm4, h3m⟩
      rw [he]
      exact h5 ht m hdo

theorem release_heldSub (node : AbstractCore.Node)
    (keys : List CoreAPI.Key) :
    (∀ k, k ∈ (AbstractCore.release node keys).held →
      k ∈ node.held ∧ (AbstractCore.release node keys).held.get! k =
        node.held.get! k) ∧
    (∀ k, k ∈ (AbstractCore.release node keys).inflight →
      k ∈ node.inflight ∧
        (AbstractCore.release node keys).inflight.get! k =
          node.inflight.get! k) := by
  induction keys generalizing node with
  | nil => simp [AbstractCore.release]
  | cons key ks ih =>
    rw [AbstractCore.release]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero, List.drop_one, List.tail_cons]
    obtain ⟨i1, i2⟩ := ih (AbstractCore.releaseKey node key)
    have hk : (∀ k, k ∈ (AbstractCore.releaseKey node key).held →
        k ∈ node.held ∧ (AbstractCore.releaseKey node key).held.get! k =
          node.held.get! k) ∧
        (∀ k, k ∈ (AbstractCore.releaseKey node key).inflight →
        k ∈ node.inflight ∧
        (AbstractCore.releaseKey node key).inflight.get! k =
          node.inflight.get! k) := by
      unfold AbstractCore.releaseKey
      split
      · refine ⟨fun k hk => ?_, fun k hk => ?_⟩
        · simp only [Dafny.Map.mem_erase] at hk
          exact ⟨hk.2, Dafny.Map.get!_erase_of_ne _ _ _ hk.1⟩
        · simp only [Dafny.Map.mem_erase] at hk
          exact ⟨hk.2, Dafny.Map.get!_erase_of_ne _ _ _ hk.1⟩
      · exact ⟨fun k hk => ⟨hk, rfl⟩, fun k hk => ⟨hk, rfl⟩⟩
    refine ⟨fun k h => ?_, fun k h => ?_⟩
    · obtain ⟨a, b⟩ := i1 k h
      obtain ⟨c, e⟩ := hk.1 k a
      exact ⟨c, b.trans e⟩
    · obtain ⟨a, b⟩ := i2 k h
      obtain ⟨c, e⟩ := hk.2 k a
      exact ⟨c, b.trans e⟩

theorem release_keeps (node : AbstractCore.Node)
    (keys : List CoreAPI.Key)
    (k : CoreAPI.Key) (h : k ∈ node.held ∧ k ∉ keys) :
    k ∈ (AbstractCore.release node keys).held ∧
      (AbstractCore.release node keys).held.get! k =
        node.held.get! k := by
  induction keys generalizing node with
  | nil => simp [AbstractCore.release, h.1]
  | cons key ks ih =>
    rw [AbstractCore.release]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero, List.drop_one, List.tail_cons]
    have hne : k ≠ key := fun e => h.2 (by simp [e])
    have hk : k ∈ (AbstractCore.releaseKey node key).held ∧
        (AbstractCore.releaseKey node key).held.get! k =
          node.held.get! k := by
      unfold AbstractCore.releaseKey
      split
      · exact
            ⟨by simp only [Dafny.Map.mem_erase]; exact ⟨hne, h.1⟩,
                 Dafny.Map.get!_erase_of_ne _ _ _ hne⟩
      · exact ⟨h.1, rfl⟩
    obtain ⟨a, b⟩ := ih (AbstractCore.releaseKey node key)
      ⟨hk.1, fun hm => h.2 (List.mem_cons_of_mem _ hm)⟩
    exact ⟨a, b.trans hk.2⟩

theorem staleKeys_only (keys : List CoreAPI.Key)
    (l : ExecutionLedger.Ledger)
    (k : CoreAPI.Key) (h : k ∈ AbstractCore.staleKeys keys l) :
    k.2 < ExecutionLedger.expected l k.1 := by
  induction keys with
  | nil => simp [AbstractCore.staleKeys] at h
  | cons a t ih =>
    rw [AbstractCore.staleKeys] at h
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero,
      List.drop_succ_cons, List.drop_zero, List.mem_append] at h
    rcases h with h | h
    · split_ifs at h with hc
      · simp at h; subst h; exact hc
      · simp at h
    · exact ih h

theorem live_stabilize_held {P2 : Type}
    (pcall : AbstractCore.PrivateCall P2) (priv : P2)
    (node : AbstractCore.Node) (stable : Option
        (SeqNum × Runtime.Message × Runtime.Message)) :
    let n' := AbstractCore.stabilize pcall priv node stable
    (∀ k, k ∈ n'.held → k ∈ node.held ∧ n'.held.get! k = node.held.get! k) ∧
    (∀ k, k ∈ n'.inflight → k ∈ node.inflight ∧ n'.inflight.get! k =
        node.inflight.get! k) ∧
    (∀ k, k ∈ node.held → k.2 ≥ ExecutionLedger.expected n'.ledger k.1 →
      k ∈ n'.held ∧ n'.held.get! k = node.held.get! k) := by
  intro n'
  by_cases hs : MCStabilizes pcall priv node.ledger.low stable
  · obtain ⟨hsome, hgt, hck⟩ := hs
    cases stable with
    | none => simp at hsome
    | some sv =>
    simp only [Option.get!_some] at hgt hck
    have hn' : n' = AbstractCore.release
        { node with
          ledger := ExecutionLedger.install node.ledger sv.1
            (CheckpointCodec.decodeState sv.2.2).cnts,
          scert := sv.2.1,
          sstate := sv.2.2,
          proposed := node.proposed.filter (fun n => n ≥ sv.1),
          inflight := node.inflight.filter
              (fun k => decide (node.inflight.get! k ≥ sv.1)),
          fetched := node.fetched.filter (fun n => decide (n ≥ sv.1)),
          snaps := node.snaps.filter (fun n => decide (n > sv.1)),
          ckvotes := node.ckvotes.filter (fun n => decide (n > sv.1)) }
        (AbstractCore.staleKeys node.arrivals
            (ExecutionLedger.install node.ledger sv.1
            (CheckpointCodec.decodeState sv.2.2).cnts)) := by
      simp only [n', AbstractCore.stabilize, hgt, hck,
          and_self, ↓reduceIte]
    rw [hn']
    generalize hkeys : AbstractCore.staleKeys _ _ = keys
    have hRS := release_heldSub
      { node with
          ledger := ExecutionLedger.install node.ledger sv.1
            (CheckpointCodec.decodeState sv.2.2).cnts,
          scert := sv.2.1,
          sstate := sv.2.2,
          proposed := node.proposed.filter (fun n => n ≥ sv.1),
          inflight := node.inflight.filter
              (fun k => decide (node.inflight.get! k ≥ sv.1)),
          fetched := node.fetched.filter (fun n => decide (n ≥ sv.1)),
          snaps := node.snaps.filter (fun n => decide (n > sv.1)),
          ckvotes := node.ckvotes.filter (fun n => decide (n > sv.1)) } keys
    have hRF := release_frame
      { node with
          ledger := ExecutionLedger.install node.ledger sv.1
            (CheckpointCodec.decodeState sv.2.2).cnts,
          scert := sv.2.1,
          sstate := sv.2.2,
          proposed := node.proposed.filter (fun n => n ≥ sv.1),
          inflight := node.inflight.filter
              (fun k => decide (node.inflight.get! k ≥ sv.1)),
          fetched := node.fetched.filter (fun n => decide (n ≥ sv.1)),
          snaps := node.snaps.filter (fun n => decide (n > sv.1)),
          ckvotes := node.ckvotes.filter (fun n => decide (n > sv.1)) } keys
    have hrl := congrArg AbstractCore.Node.ledger hRF
    simp only at hrl
    refine ⟨fun k hk => hRS.1 k hk, fun k hk => ?_, fun k hk hge => ?_⟩
    · obtain ⟨a, b⟩ := hRS.2 k hk
      simp only [Dafny.Map.mem_filter] at a
      refine ⟨a.1, b.trans ?_⟩
      exact Dafny.Map.get!_filter_of _ _ k a.2
    · refine release_keeps _ keys k ⟨hk, fun hkk => ?_⟩
      rw [← hkeys] at hkk
      have := staleKeys_only _ _ k hkk
      rw [hrl] at hge
      exact absurd hge (Nat.not_le.mpr this)
  · have hn' : n' = node := by
      simp only [n', AbstractCore.stabilize]
      split
      next sv =>
        split
        · rename_i hc; exact absurd ⟨rfl, hc.1, hc.2⟩ hs
        · rfl
      · rfl
    rw [hn']
    exact ⟨fun k hk => ⟨hk, rfl⟩, fun k hk => ⟨hk, rfl⟩,
        fun k hk _ => ⟨hk, rfl⟩⟩

theorem live_after_marks {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with
      | .local_ _ _ l => (match l with | .timeout _ => False | _ => True)
      | .global _ => False) :
    let n' := AbstractCore.nextNodeLocal pcall crypto codec mst mtr node
    let node4 := mcNode4 pcall crypto mst mtr node
    (∀ k, k ∈ n'.held → k ∈ node4.held ∧ n'.held.get! k = node4.held.get! k) ∧
    (∀ k, k ∈ n'.inflight → k ∈ node4.inflight ∧ n'.inflight.get! k =
        node4.inflight.get! k) ∧
    (∀ k, k ∈ node4.held → k.2 ≥ ExecutionLedger.expected n'.ledger k.1 →
      k ∈ n'.held ∧ n'.held.get! k = node4.held.get! k) := by
  obtain ⟨base, ab⟩ := mtr
  cases base with
  | global g => exact h1.elim
  | local_ dest ctx l =>
  have ht : ¬ (match (generalizing := false)
      l with | .timeout _ => True | _ => False) := by cases l <;> simp_all
  have hstep := mc_step pcall crypto codec mst ⟨.local_ dest ctx l, ab⟩ node ht
  simp only at hstep
  have hF5 :=
      mcNode5_frame pcall crypto mst ⟨.local_ dest ctx l, ab⟩ node trivial
  have hSF :=
    snapshot_frame (P2 := P2) (Nonce := Nonce) mst.extra.params mst.extra.params.issuers
    node.ledger (mcNode5 pcall crypto mst ⟨.local_ dest ctx l, ab⟩ node)
      ⟨.local_ dest ctx l, ab⟩
    trivial
  generalize mcNode5 pcall crypto mst ⟨.local_ dest ctx l, ab⟩ node =
      node5 at hF5 hSF hstep
  generalize AbstractCore.snapshot mst.extra.params mst.extra.params.issuers
    node.ledger node5 ⟨.local_ dest ctx l, ab⟩ = ns at hSF hstep
  have e5h : node5.held =
      (mcNode4 pcall crypto mst ⟨.local_ dest ctx l, ab⟩ node).held := by
    have := congrArg AbstractCore.Node.held hF5; simpa using this
  have e5i : node5.inflight =
      (mcNode4 pcall crypto mst ⟨.local_ dest ctx l, ab⟩ node).inflight := by
    have := congrArg AbstractCore.Node.inflight hF5; simpa using this
  have esh : ns.held = node5.held := by
    have := congrArg AbstractCore.Node.held hSF; simpa using this
  have esi : ns.inflight = node5.inflight := by
    have := congrArg AbstractCore.Node.inflight hSF; simpa using this
  rw [hstep]
  simp only
  rw [← e5h, ← e5i, ← esh, ← esi]
  exact live_stabilize_held pcall mst.extra.priv ns (ctx.stable)

theorem mc_held_keep {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node) (k : CoreAPI.Key)
    (h1 : match mtr.base with
      | .local_ _ _ l => (match l with | .timeout _ => False | _ => True)
      | .global _ => False)
    (h2 : k ∈ (mcNode4 pcall crypto mst mtr node).held)
    (h3 : k.2 ≥ ExecutionLedger.expected
      (AbstractCore.nextNodeLocal pcall crypto codec mst mtr node).ledger
        k.1) :
    let n' := AbstractCore.nextNodeLocal pcall crypto codec mst mtr node
    k ∈ n'.held ∧
        n'.held.get! k = (mcNode4 pcall crypto mst mtr node).held.get! k :=
  (live_after_marks pcall crypto codec mst mtr node h1).2.2 k h2 h3

theorem votes_eq (node : AbstractCore.Node)
    (c : SeqNum) : AbstractCore.votes node c =
      (node.ckvotes.get? c).getD Dafny.Map.empty := by
  unfold AbstractCore.votes
  split
  · rename_i hc; rw [Dafny.Map.get_eq_get? _ _ hc]; rfl
  · rename_i hc; rw [(Dafny.Map.get?_eq_none_iff _ _).2 hc]; rfl

theorem votes_congr (n n' : AbstractCore.Node) (c : SeqNum)
    (h : n'.ckvotes = n.ckvotes) : AbstractCore.votes n' c =
      AbstractCore.votes n c := by
  rw [votes_eq, votes_eq, h]

theorem install_low (l : ExecutionLedger.Ledger) (h : SeqNum)
    (cnts : List ExecutionLedger.Counter) (hl : h > l.low) :
      (ExecutionLedger.install l h cnts).low = h := by
  unfold ExecutionLedger.install ExecutionLedger.compact
  split_ifs <;> simp_all

theorem release_ckvotes (node : AbstractCore.Node)
    (keys : List CoreAPI.Key) :
    (AbstractCore.release node keys).ckvotes = node.ckvotes := by
  have := congrArg AbstractCore.Node.ckvotes (release_frame node keys)
  simpa using this

theorem stabilize_votes_aux {P2 : Type}
    (pcall : AbstractCore.PrivateCall P2) (priv : P2)
    (node : AbstractCore.Node) (stable : Option
        (SeqNum × Runtime.Message × Runtime.Message))
    (h1 : MCStabilizes pcall priv node.ledger.low stable) :
    (AbstractCore.stabilize pcall priv node stable).ckvotes =
      node.ckvotes.filter (fun n => decide (n > stable.get!.1)) := by
  obtain ⟨hs, hgt, hck⟩ := h1
  obtain ⟨sv, rfl⟩ := Option.isSome_iff_exists.mp hs
  simp only [Option.get!_some] at hgt hck ⊢
  unfold AbstractCore.stabilize
  simp only [hgt, hck, and_self, ↓reduceIte]
  rw [release_ckvotes]
  rfl

theorem mc_votes_post_aux {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node) (c : Nat)
    (h1 : match mtr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False)
    (h2 : (AbstractCore.nextNodeLocal pcall crypto codec mst mtr
        node).ledger.low < c) :
    AbstractCore.votes
        (AbstractCore.nextNodeLocal pcall crypto codec mst mtr node) c =
        AbstractCore.votes (mcNode3 pcall crypto mst mtr node) c := by
  obtain ⟨base, ab⟩ := mtr
  cases base with
  | global g => exact h1.elim
  | local_ dest ctx lt =>
  have hS := mc_step pcall crypto codec mst ⟨.local_ dest ctx lt, ab⟩ node h1
  simp only at hS
  have hF5 :=
      mcNode5_frame pcall crypto mst ⟨.local_ dest ctx lt, ab⟩ node trivial
  have hFs := snapshot_frame mst.extra.params mst.extra.params.issuers node.ledger
    (mcNode5 pcall crypto mst ⟨.local_ dest ctx lt, ab⟩ node)
      ⟨.local_ dest ctx lt, ab⟩ trivial
  have hns : (AbstractCore.snapshot mst.extra.params
      mst.extra.params.issuers node.ledger
      (mcNode5 pcall crypto mst ⟨.local_ dest ctx lt, ab⟩ node)
        ⟨.local_ dest ctx lt, ab⟩).ckvotes =
      (mcNode5 pcall crypto mst ⟨.local_ dest ctx lt, ab⟩ node).ckvotes := by
    simpa using congrArg AbstractCore.Node.ckvotes hFs
  have h5 : (mcNode5 pcall crypto mst ⟨.local_ dest ctx lt, ab⟩ node).ckvotes =
      (mcNode4 pcall crypto mst ⟨.local_ dest ctx lt, ab⟩ node).ckvotes := by
    simpa using congrArg AbstractCore.Node.ckvotes hF5
  have h4 : (mcNode4 pcall crypto mst ⟨.local_ dest ctx lt, ab⟩ node).ckvotes =
      (mcNode3 pcall crypto mst ⟨.local_ dest ctx lt, ab⟩ node).ckvotes := by
    have hM :=
        mark_frame (mcNode3 pcall crypto mst ⟨.local_ dest ctx lt, ab⟩ node)
        (ctx.proposed)
    have hm : (AbstractCore.mark
        (mcNode3 pcall crypto mst ⟨.local_ dest ctx lt, ab⟩ node)
        (ctx.proposed)).ckvotes =
          (mcNode3 pcall crypto mst ⟨.local_ dest ctx lt, ab⟩
            node).ckvotes := by
      simpa using congrArg AbstractCore.Node.ckvotes hM
    unfold mcNode4 AbstractCore.track
    simp only
    generalize ctx.entered = e
    generalize ctx.voting = v
    cases e <;> cases v <;> simp only <;> (try split_ifs) <;> exact hm
  rw [hS] at h2 ⊢
  have hck : ∀ (n : AbstractCore.Node) a,
      ({ n with answered := a }).ckvotes = n.ckvotes := fun _ _ => rfl
  rw [votes_congr _ _ c (hck _ _)]
  simp only at h2
  have hSh := stabilize_shape pcall mst.extra.priv
    (AbstractCore.snapshot mst.extra.params
    mst.extra.params.issuers node.ledger
      (mcNode5 pcall crypto mst ⟨.local_ dest ctx lt, ab⟩ node)
    ⟨.local_ dest ctx lt, ab⟩) (ctx.stable)
  simp only at hSh
  split_ifs at hSh with hst
  · rw [hSh.1] at h2
    rw [install_low _ _ _ hst.2.1] at h2
    rw [votes_eq, stabilize_votes_aux _ _ _ _ hst,
        Dafny.Map.get?_filter, votes_eq]
    simp
      only [show decide (c > (ctx.stable).get!.1) = true from decide_eq_true
             h2, ↓reduceIte,
      hns, h5, h4]
  · rw [hSh]
    exact votes_congr _ _ c (by rw [hns, h5, h4])

theorem mc_votes_post {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node) (c : Nat)
    (h1 : match mtr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False)
    (h2 : (AbstractCore.nextNodeLocal pcall crypto codec mst mtr
        node).ledger.low < c) :
    AbstractCore.votes
        (AbstractCore.nextNodeLocal pcall crypto codec mst mtr node) c =
        AbstractCore.votes (mcNode3 pcall crypto mst mtr node) c :=
  mc_votes_post_aux pcall crypto codec mst mtr node c h1 h2

theorem r11_ledgerAfter_stab {P2 : Type}
    (mpcall : AbstractCore.PrivateCall P2) (mpriv : P2)
    (l : ExecutionLedger.Ledger) (stable : Option
        (SeqNum × Runtime.Message × Runtime.Message))
    (hs : MCStabilizes mpcall mpriv l.low stable) :
    (ledgerAfter mpcall mpriv l stable).low = stable.get!.1 := by
  have hgt := hs.2.1
  simp only [ledgerAfter, hs, ↓reduceIte, ExecutionLedger.install]
  split
  · simp only [ExecutionLedger.compact]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by simpa using hgt))]
  · simp only [ExecutionLedger.compact]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hgt)]

theorem bad_adopt_epoch (node : AbstractCore.Node)
    (cert : Option (Nat × ViewProof)) (now : Time) :
    (AbstractCore.adopt node cert now).epoch =
      (if cert.isSome = true ∧
          cert.get!.1 > node.epoch then cert.get!.1 else node.epoch) := by
  unfold AbstractCore.adopt
  cases cert with
  | none => simp
  | some c =>
    dsimp only
    by_cases hc : c.1 > node.epoch
    · simp [hc]
    · simp [hc]

theorem mc4_learn_raises {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2)
    (crypto : Cryptosystem Nonce) (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with
      | .local_ _ _ l => ¬ (match l with | .interrupt => True | _ => False)
      | .global _ => False)
    (h2 : AbstractCore.LearnOk pcall (mcNode2 mst mtr node) mtr
      (EnumeratedNetwork.transitionEvent crypto mtr.base)) :
    (mcNode4 pcall crypto mst mtr node).epoch >
        (mcNode2 mst mtr node).epoch := by
  cases hb : mtr.base with
  | global g => rw [hb] at h1; exact h1.elim
  | local_ dest ctx l =>
    rw [hb] at h1
    cases l with
    | interrupt => exact (h1 trivial).elim
    | timeout t =>
      unfold AbstractCore.LearnOk at h2
      simp [hb, EnumeratedNetwork.transitionEvent] at h2
    | message a b msg d =>
      unfold mcNode4 mcNode3
      simp only [hb, EnumeratedNetwork.transitionEvent] at h2 ⊢
      rw [(bad_track_keeps _ _ _).2.2, (mark_bounds _ _).2.1,
          (bad_count_keeps _ _ _ _ _ _).2.2]
      have hA := (bad_admit_keeps mst.extra.params
        (mcNode2 mst mtr node) mst.extra.params.issuers ctx.expected ctx.wellformed
        (AbstractCore.offered pcall ctx
          (.message msg (EnumeratedNetwork.signMessages crypto d b)))
          (mcNow mst mtr node)).2.2
      generalize AbstractCore.admit_ mst.extra.params
        (mcNode2 mst mtr node) mst.extra.params.issuers ctx.expected ctx.wellformed
        (AbstractCore.offered pcall ctx
          (.message msg (EnumeratedNetwork.signMessages crypto d b)))
          (mcNow mst mtr node) =
          na at hA ⊢
      rw [(bad_keepAnswer_keeps _ _ _ _ _).2.2, ← hA]
      have hL : AbstractCore.LearnOk pcall na mtr
          (.message msg (EnumeratedNetwork.signMessages crypto d b)) := by
        unfold AbstractCore.LearnOk at h2 ⊢
        rw [hb] at h2 ⊢
        rw [hA]; exact h2
      unfold AbstractCore.learn
      rw [ite_eq_left hL]
      unfold AbstractCore.LearnOk at hL
      rw [hb] at hL
      dsimp only at hL ⊢
      rw [bad_adopt_epoch, ite_eq_left ⟨hL.1, hL.2.1⟩]
      exact hL.2.1

theorem mc4_learn_sets {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2)
    (crypto : Cryptosystem Nonce) (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with
      | .local_ _ _ l => ¬ (match l with | .interrupt => True | _ => False)
      | .global _ => False)
    (h2 : AbstractCore.LearnOk pcall (mcNode2 mst mtr node) mtr
      (EnumeratedNetwork.transitionEvent crypto mtr.base)) :
    match EnumeratedNetwork.transitionEvent crypto mtr.base with
    | .message msg _ => (mcNode4 pcall crypto mst mtr node).epoch =
        (pcall.epochcert msg).get!.1
    | _ => True := by
  cases hb : mtr.base with
  | global g => rw [hb] at h1; exact h1.elim
  | local_ dest ctx l =>
    rw [hb] at h1
    cases l with
    | interrupt => exact (h1 trivial).elim
    | timeout t =>
      unfold AbstractCore.LearnOk at h2
      simp [hb, EnumeratedNetwork.transitionEvent] at h2
    | message a b msg d =>
      unfold mcNode4 mcNode3
      simp only [hb, EnumeratedNetwork.transitionEvent] at h2 ⊢
      rw [(bad_track_keeps _ _ _).2.2, (mark_bounds _ _).2.1,
          (bad_count_keeps _ _ _ _ _ _).2.2]
      have hA := (bad_admit_keeps mst.extra.params
        (mcNode2 mst mtr node) mst.extra.params.issuers ctx.expected ctx.wellformed
        (AbstractCore.offered pcall ctx
          (.message msg (EnumeratedNetwork.signMessages crypto d b)))
          (mcNow mst mtr node)).2.2
      generalize AbstractCore.admit_ mst.extra.params
        (mcNode2 mst mtr node) mst.extra.params.issuers ctx.expected ctx.wellformed
        (AbstractCore.offered pcall ctx
          (.message msg (EnumeratedNetwork.signMessages crypto d b)))
          (mcNow mst mtr node) =
          na at hA ⊢
      rw [(bad_keepAnswer_keeps _ _ _ _ _).2.2]
      have hL : AbstractCore.LearnOk pcall na mtr
          (.message msg (EnumeratedNetwork.signMessages crypto d b)) := by
        unfold AbstractCore.LearnOk at h2 ⊢
        rw [hb] at h2 ⊢
        rw [hA]; exact h2
      unfold AbstractCore.learn
      rw [ite_eq_left hL]
      unfold AbstractCore.LearnOk at hL
      rw [hb] at hL
      dsimp only at hL ⊢
      rw [bad_adopt_epoch, ite_eq_left ⟨hL.1, hL.2.1⟩]

theorem gd_releaseKey_keeps (node : AbstractCore.Node)
    (key : CoreAPI.Key) :
    let n' := AbstractCore.releaseKey node key
    n'.time = node.time ∧ n'.sent = node.sent ∧ n'.suspected = node.suspected ∧
      n'.epoch = node.epoch := by
  simp only [AbstractCore.releaseKey]; split <;> simp

theorem good_release_keeps (node : AbstractCore.Node)
    (keys : List CoreAPI.Key) :
    let n' := AbstractCore.release node keys
    n'.time = node.time ∧ n'.sent = node.sent ∧ n'.suspected = node.suspected ∧
      n'.epoch = node.epoch := by
  induction keys generalizing node with
  | nil => simp [AbstractCore.release]
  | cons k ks ih =>
    rw [AbstractCore.release]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero, List.drop_one, List.tail_cons]
    have hh := ih (AbstractCore.releaseKey node k)
    dsimp only at hh; obtain ⟨a, b, c, d⟩ := hh
    have hh := gd_releaseKey_keeps node k
    dsimp only at hh; obtain ⟨a', b', c', d'⟩ := hh
    exact ⟨a.trans a', b.trans b', c.trans c', d.trans d'⟩

theorem good_mark_keeps (node : AbstractCore.Node)
    (marks : List (SeqNum × Option CoreAPI.Key)) :
    let n' := AbstractCore.mark node marks
    n'.time = node.time ∧ n'.sent = node.sent ∧ n'.suspected = node.suspected ∧
      n'.epoch = node.epoch := by
  induction marks generalizing node with
  | nil => simp [AbstractCore.mark]
  | cons m ms ih =>
    rw [AbstractCore.mark]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero, List.drop_one, List.tail_cons]
    obtain ⟨slot, okey⟩ := m
    dsimp only
    split
    · split
      · exact ih _
      · exact ih _
    · exact ih _

theorem gd_adopt_keeps (node : AbstractCore.Node)
    (c : Option (Nat × ViewProof)) (now : Time) :
    let n' := AbstractCore.adopt node c now
    n'.time = node.time ∧ n'.sent = node.sent ∧ n'.suspected = node.suspected ∧
      n'.epoch ≥ node.epoch := by
  simp only [AbstractCore.adopt]
  split
  · split
    · simp only [true_and]; omega
    · simp
  · simp

theorem gd_mcNode2_keeps {P2 Nonce : Type} (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node) :
    let n' := mcNode2 mst mtr node
    n'.time = node.time ∧ n'.sent = node.sent ∧ n'.suspected = node.suspected ∧
      n'.epoch ≥ node.epoch := by
  simp only [mcNode2]
  rcases hb : mtr.base with _ | ⟨dest, ctx, l⟩
  · simp
  · simp only
    have hh := gd_adopt_keeps node (ctx.newCertificate) (mcNow mst mtr node)
    dsimp only at hh; obtain ⟨a, b, c, d⟩ := hh
    have hs : ∀ (n : AbstractCore.Node) f,
        let n' := AbstractCore.store n f
        n'.time = n.time ∧ n'.sent = n.sent ∧ n'.suspected = n.suspected ∧
          n'.epoch = n.epoch := by
      intro n f; simp only [AbstractCore.store]; split
      · split <;> simp
      · simp
    have hh := hs (AbstractCore.adopt node (ctx.newCertificate)
        (mcNow mst mtr node)) (ctx.fetched)
    dsimp only at hh; obtain ⟨a1, b1, c1, d1⟩ := hh
    have hh := good_release_keeps (AbstractCore.store
        (AbstractCore.adopt node (ctx.newCertificate)
        (mcNow mst mtr node)) (ctx.fetched)) (ctx.executed)
    dsimp only at hh; obtain ⟨a2, b2, c2, d2⟩ := hh
    split
    all_goals (try simp only [AbstractCore.unflight]); all_goals
        (unfold Time at *; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)

theorem gd_track_keeps (node : AbstractCore.Node) e v :
    let n' := AbstractCore.track node e v
    n'.time = node.time ∧ n'.sent = node.sent ∧ n'.suspected = node.suspected ∧
      n'.epoch = node.epoch := by
  simp only [AbstractCore.track]
  repeat' split
  all_goals simp

theorem gd_learn_keeps {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2)
    (node : AbstractCore.Node)
    (tr : AbstractCore.Transition P2 Nonce) (evt : Event) (now : Time) :
    (AbstractCore.learn pcall node tr evt now).time = node.time ∧
    (AbstractCore.learn pcall node tr evt now).sent = node.sent ∧
    (AbstractCore.learn pcall node tr evt now).suspected =
      node.suspected ∧
    (AbstractCore.learn pcall node tr evt now).epoch ≥ node.epoch := by
  simp only [AbstractCore.learn]
  split
  · split
    · exact gd_adopt_keeps _ _ _
    · simp
  · simp

theorem gd_keepAnswer_keeps {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2)
    (node : AbstractCore.Node) (size : NodeID)
    (tr : AbstractCore.Transition P2 Nonce) (evt : Event) :
    (AbstractCore.keepAnswer pcall node size tr evt).time = node.time ∧
    (AbstractCore.keepAnswer pcall node size tr evt).sent = node.sent ∧
    (AbstractCore.keepAnswer pcall node size tr evt).suspected =
      node.suspected ∧
    (AbstractCore.keepAnswer pcall node size tr evt).epoch =
      node.epoch := by
  simp only [AbstractCore.keepAnswer]
  repeat' split
  all_goals simp

theorem gd_clamp_le (a b : Nat) :
    (if a > b then b else a) ≤ b := by split <;> omega

theorem gd_mc_times_timeout {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with
      | .local_ _ _ l => (match l with | .timeout _ => True | _ => False)
      | .global _ => False)
    (h2 : node.time ≤ mst.time ∧ node.sent ≤ mst.time ∧ node.suspected ≤
        node.epoch + 1) :
    let n' := AbstractCore.nextNodeLocal pcall crypto codec mst mtr node
    n'.time ≤ mst.time ∧ n'.sent ≤ mst.time ∧ n'.suspected ≤ n'.epoch + 1 := by
  rcases hb : mtr.base with g | ⟨dest, ctx, l⟩
  · simp [hb] at h1
  · cases l with
    | timeout t =>
      simp only [AbstractCore.nextNodeLocal, hb]
      unfold Time at *
      split
      · exact h2
      next hc =>
        simp only [not_or, not_lt] at hc
        simp only [AbstractCore.suspect]
        split_ifs <;> (try simp only) <;> omega
    | _ => simp [hb] at h1

theorem gd_mcNode4_keeps {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2)
    (crypto : Cryptosystem Nonce) (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with | .local_ _ _ _ => True | .global _ => False) :
    let node3 := mcNode2 mst mtr node
    let node4 := mcNode4 pcall crypto mst mtr node
    node4.time = node3.time ∧ node4.sent = node3.sent ∧
      node4.suspected = node3.suspected
    := by
  simp only [mcNode4]
  rcases hb : mtr.base with g | ⟨dest, ctx, l⟩
  · simp [hb] at h1
  · simp only
    have hm :=
        good_mark_keeps (mcNode3 pcall crypto mst mtr node) (ctx.proposed)
    have ht := gd_track_keeps
      (AbstractCore.mark (mcNode3 pcall crypto mst mtr node)
      (ctx.proposed)) (ctx.entered) (ctx.voting)
    dsimp only at hm ht
    rw [ht.1, ht.2.1, ht.2.2.1, hm.1, hm.2.1, hm.2.2.1]
    simp only [mcNode3, hb]
    split
    · exact ⟨(gd_admit_keeps _ _ _ _ _ _ _).1, (gd_admit_keeps _ _ _ _ _ _ _).2.1,
        (gd_admit_keeps _ _ _ _ _ _ _).2.2.1⟩
    · have hc : ∀ (n : AbstractCore.Node) evt,
          (AbstractCore.count pcall mst.extra.priv mst.extra.params
            mst.nodes.length n evt).time = n.time ∧
          (AbstractCore.count pcall mst.extra.priv mst.extra.params
            mst.nodes.length n evt).sent = n.sent ∧
          (AbstractCore.count pcall mst.extra.priv mst.extra.params
            mst.nodes.length n evt).suspected = n.suspected := by
        intro n evt; simp only [AbstractCore.count]; split <;> simp
      rw [(hc _ _).1, (hc _ _).2.1, (hc _ _).2.2,
        (gd_keepAnswer_keeps _ _ _ _ _).1, (gd_keepAnswer_keeps _ _ _ _ _).2.1,
          (gd_keepAnswer_keeps _ _ _ _ _).2.2.1,
        (gd_learn_keeps _ _ _ _ _).1, (gd_learn_keeps _ _ _ _ _).2.1,
        (gd_learn_keeps _ _ _ _ _).2.2.1,
          (gd_admit_keeps _ _ _ _ _ _ _).1,
        (gd_admit_keeps _ _ _ _ _ _ _).2.1,
          (gd_admit_keeps _ _ _ _ _ _ _).2.2.1]
      exact ⟨rfl, rfl, rfl⟩

theorem gd_mc_next_keeps {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False) :
    let node4 := mcNode4 pcall crypto mst mtr node
    let n' := AbstractCore.nextNodeLocal pcall crypto codec mst mtr node
    n'.sent = node4.sent ∧ n'.suspected = node4.suspected ∧
        n'.epoch = node4.epoch ∧
    (n'.time = node4.time ∨ n'.time ≤ mst.time) := by
  have hs := mc_step pcall crypto codec mst mtr node h1
  rcases hb : mtr.base with g | ⟨dest, ctx, l⟩
  · simp [hb] at h1
  simp only [hb] at hs
  dsimp only
  rw [hs]
  have h5 : (mcNode5 pcall crypto mst mtr node).sent =
      (mcNode4 pcall crypto mst mtr node).sent ∧
      (mcNode5 pcall crypto mst mtr node).suspected =
        (mcNode4 pcall crypto mst mtr node).suspected ∧
      (mcNode5 pcall crypto mst mtr node).epoch =
        (mcNode4 pcall crypto mst mtr node).epoch ∧
      ((mcNode5 pcall crypto mst mtr node).time =
        (mcNode4 pcall crypto mst mtr node).time ∨
        (mcNode5 pcall crypto mst mtr node).time ≤ mst.time) := by
    simp [mcNode5, hb]
  have hf :=
    snapshot_frame (P2 := P2) mst.extra.params mst.extra.params.issuers node.ledger
    (mcNode5 pcall crypto mst mtr node) mtr (by simp only [hb])
  generalize AbstractCore.snapshot mst.extra.params
    mst.extra.params.issuers node.ledger
    (mcNode5 pcall crypto mst mtr node) mtr = ns at hf
  have hn : ns.sent = (mcNode5 pcall crypto mst mtr node).sent ∧
      ns.suspected = (mcNode5 pcall crypto mst mtr node).suspected ∧
      ns.epoch = (mcNode5 pcall crypto mst mtr node).epoch ∧
      ns.time = (mcNode5 pcall crypto mst mtr node).time := by
    rw [← hf]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hst := stabilize_shape pcall mst.extra.priv ns (ctx.stable)
  dsimp only at hst
  have hk : (AbstractCore.stabilize pcall mst.extra.priv ns
      (ctx.stable)).sent = ns.sent ∧
      (AbstractCore.stabilize pcall mst.extra.priv ns
        (ctx.stable)).suspected = ns.suspected ∧
      (AbstractCore.stabilize pcall mst.extra.priv ns
          (ctx.stable)).epoch = ns.epoch ∧
      (AbstractCore.stabilize pcall mst.extra.priv ns
          (ctx.stable)).time = ns.time := by
    split_ifs at hst
    · have e := hst.2.2.2.2.2
      exact ⟨congrArg (·.sent) e, congrArg (·.suspected) e,
        congrArg (·.epoch) e, congrArg (·.time) e⟩
    · rw [hst]; exact ⟨rfl, rfl, rfl, rfl⟩
  simp only
  rw [hk.1, hk.2.1, hk.2.2.1, hk.2.2.2, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2]
  exact h5

theorem good_mc_times {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with | .local_ _ _ _ => True | .global _ => False)
    (h2 : node.time ≤ mst.time ∧ node.sent ≤ mst.time ∧ node.suspected ≤
        node.epoch + 1) :
    let n' := AbstractCore.nextNodeLocal pcall crypto codec mst mtr node
    n'.time ≤ mst.time ∧ n'.sent ≤ mst.time ∧ n'.suspected ≤ n'.epoch + 1 := by
  rcases hb : mtr.base with g | ⟨dest, ctx, l⟩
  · simp [hb] at h1
  · have hn : (∃ t, l = .timeout t) ∨ (∀ t, l ≠ .timeout t) := by
      cases l <;> simp
    rcases hn with ⟨t, rfl⟩ | hn
    · exact gd_mc_times_timeout pcall crypto codec mst mtr node
          (by simp [hb]) h2
    · have a := gd_mcNode2_keeps mst mtr node
      have b := gd_mcNode4_keeps pcall crypto mst mtr node (by simp [hb])
      have c := mcNode4_epoch pcall crypto mst mtr node (by simp [hb])
      simp only [hb] at c
      have c' : (mcNode4 pcall crypto mst mtr node).epoch ≥
          (mcNode2 mst mtr node).epoch := by
        rcases c with c | c
        · exact Nat.le_of_eq c.1.symm
        · exact Nat.le_of_lt c.1
      have d := gd_mc_next_keeps pcall crypto codec mst mtr node
        (by simp only [hb]; cases l <;> simp_all)
      dsimp only at a b d ⊢
      unfold Time at *
      omega

theorem mcNode3_keeps {P2 Nonce : Type} (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with | .local_ _ _ _ => True | .global _ => False) :
    let node3 := mcNode2 mst mtr node
    node3.time = node.time ∧ node3.sent = node.sent ∧
      node3.suspected = node.suspected ∧ node3.epoch ≥ node.epoch := by
  have _ := h1
  exact gd_mcNode2_keeps mst mtr node

theorem mcNode4_keeps {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2)
    (crypto : Cryptosystem Nonce) (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with | .local_ _ _ _ => True | .global _ => False) :
    let node3 := mcNode2 mst mtr node
    let node4 := mcNode4 pcall crypto mst mtr node
    node4.time = node3.time ∧ node4.sent = node3.sent ∧
      node4.suspected = node3.suspected
    := by
  exact gd_mcNode4_keeps pcall crypto mst mtr node h1

theorem mc_next_keeps {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False) :
    let node4 := mcNode4 pcall crypto mst mtr node
    let n' := AbstractCore.nextNodeLocal pcall crypto codec mst mtr node
    n'.sent = node4.sent ∧ n'.suspected = node4.suspected ∧
        n'.epoch = node4.epoch ∧
    (n'.time = node4.time ∨ n'.time ≤ mst.time) :=
  gd_mc_next_keeps pcall crypto codec mst mtr node h1

theorem gd_arrOk_iff (mn : AbstractCore.Node) :
    ArrOk mn ↔ (∀ x ∈ mn.arrivals, x ∈ mn.held) ∧
      (∀ k, k ∈ mn.held → k ∈ mn.arrivals) ∧
      mn.arrivals.Nodup ∧ (∀ k, k ∈ mn.inflight → k ∈ mn.held) := by
  unfold ArrOk
  have e1 : (∀ i : Nat, i < mn.arrivals.length → mn.arrivals[i]! ∈ mn.held) ↔
      (∀ x ∈ mn.arrivals, x ∈ mn.held) := by
    constructor
    · intro h x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have := h i hi; rwa [getElem!_pos _ i hi] at this
    · intro h i hi
      rw [getElem!_pos _ i hi]; exact h _ (List.getElem_mem hi)
  have e2 : (∀ i j : Nat, i < j ∧ j < mn.arrivals.length → mn.arrivals[i]! ≠
      mn.arrivals[j]!) ↔ mn.arrivals.Nodup := by
    rw [List.nodup_iff_injective_get]
    constructor
    · intro h ⟨i, hi⟩ ⟨j, hj⟩ hij
      simp only [List.get_eq_getElem] at hij
      rcases Nat.lt_trichotomy i j with h' | h' | h'
      · exact absurd
            (by rw [getElem!_pos _ i hi, getElem!_pos _ j hj]; exact hij)
            (h i j ⟨h', hj⟩)
      · exact Fin.ext h'
      · exact absurd
          (by rw [getElem!_pos _ i hi, getElem!_pos _ j hj]; exact hij.symm)
          (h j i ⟨h', hi⟩)
    · intro h i j ⟨hij, hj⟩ heq
      rw [getElem!_pos _ i (by omega), getElem!_pos _ j hj] at heq
      have := h (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, hj⟩) heq
      simp at this; omega
  rw [e1, e2]

theorem gd_arrOk_congr {m n : AbstractCore.Node} (h : ArrOk m)
    (h1 : n.held = m.held)
    (h2 : n.arrivals = m.arrivals) (h3 : ∀ k, k ∈ n.inflight → k ∈ m.inflight) :
    ArrOk n := by
  rw [gd_arrOk_iff] at h ⊢
  obtain ⟨a, b, c, d⟩ := h
  rw [h1, h2]
  exact ⟨a, b, c, fun k hk => d k (h3 k hk)⟩

theorem gd_remove_filter (xs : List CoreAPI.Key)
    (key : CoreAPI.Key) :
    CoreAPI.remove xs key = xs.filter (fun x => x ≠ key) := by
  induction xs with
  | nil => simp [CoreAPI.remove]
  | cons a as ih =>
    rw [CoreAPI.remove]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero, List.drop_one, List.tail_cons]
    rw [ih]
    by_cases hk : a = key <;> simp [hk]

theorem gd_arr_releaseKey (node : AbstractCore.Node)
    (key : CoreAPI.Key)
    (h : ArrOk node) : ArrOk (AbstractCore.releaseKey node key) := by
  unfold AbstractCore.releaseKey
  split
  · rw [gd_arrOk_iff] at h ⊢
    obtain ⟨a, b, c, d⟩ := h
    simp only [gd_remove_filter]
    refine ⟨?_, ?_, c.filter _, ?_⟩
    · intro x hx
      simp only [List.mem_filter, decide_eq_true_eq] at hx
      simp [hx.2, a x hx.1]
    · intro k hk
      simp only [Dafny.Map.mem_erase] at hk
      simp [hk.1, b k hk.2]
    · intro k hk
      simp only [Dafny.Map.mem_erase] at hk ⊢
      exact ⟨hk.1, d k hk.2⟩
  · exact h

theorem gd_arr_release (node : AbstractCore.Node)
    (keys : List CoreAPI.Key)
    (h : ArrOk node) : ArrOk (AbstractCore.release node keys) := by
  induction keys generalizing node with
  | nil => simpa [AbstractCore.release]
  | cons k ks ih =>
    rw [AbstractCore.release]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero, List.drop_one, List.tail_cons]
    exact ih _ (gd_arr_releaseKey node k h)

theorem gd_arr_mark (node : AbstractCore.Node)
    (marks : List (SeqNum × Option CoreAPI.Key))
    (h : ArrOk node) : ArrOk (AbstractCore.mark node marks) := by
  induction marks generalizing node with
  | nil => simpa [AbstractCore.mark]
  | cons m ms ih =>
    rw [AbstractCore.mark]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero, List.drop_one, List.tail_cons]
    obtain ⟨slot, okey⟩ := m
    dsimp only
    apply ih
    split
    · split
      next k hk =>
        rw [gd_arrOk_iff] at h ⊢
        obtain ⟨a, b, c, d⟩ := h
        refine ⟨a, b, c, ?_⟩
        intro k' hk'
        simp only [Dafny.Map.mem_insert] at hk'
        rcases hk' with rfl | hk'
        · exact hk
        · exact d k' hk'
      · exact gd_arrOk_congr h rfl rfl (fun k hk => hk)
    · exact gd_arrOk_congr h rfl rfl (fun k hk => hk)

theorem gd_arr_admit
    (params : AbstractCore.Parameters)
    (node : AbstractCore.Node) (size : NodeID)
    (expected : CoreAPI.ExpectedQ) (wellformed : Runtime.Message → Bool)
    (oc : Option CoreAPI.Candidate) (now : Time) (h : ArrOk node) :
    ArrOk (AbstractCore.admit_ params node size expected wellformed oc now) :=
  live_arr_admit params node size expected wellformed oc now h

theorem gd_arr_adopt (node : AbstractCore.Node) c now (h : ArrOk node) :
    ArrOk (AbstractCore.adopt node c now) := by
  unfold AbstractCore.adopt
  split
  · split
    · exact gd_arrOk_congr h rfl rfl (by simp [Dafny.Map.empty])
    · exact h
  · exact h

theorem gd_keepAnswer_arr {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2)
    (node : AbstractCore.Node) (size : NodeID)
    (tr : AbstractCore.Transition P2 Nonce) (evt : Event) :
    (AbstractCore.keepAnswer pcall node size tr evt).held = node.held ∧
    (AbstractCore.keepAnswer pcall node size tr evt).arrivals =
      node.arrivals ∧
    (AbstractCore.keepAnswer pcall node size tr evt).inflight =
      node.inflight := by
  simp only [AbstractCore.keepAnswer]
  repeat' split
  all_goals simp

theorem gd_arr_mcNode2 {P2 Nonce : Type}
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h : ArrOk node) : ArrOk (mcNode2 mst mtr node) := by
  unfold mcNode2
  split
  next ctx' _ _ =>
    have h0 : ArrOk (AbstractCore.store (AbstractCore.adopt node
        (ctx'.newCertificate) (mcNow mst mtr node)) (ctx'.fetched)) := by
      have := gd_arr_adopt node (ctx'.newCertificate) (mcNow mst mtr node) h
      unfold AbstractCore.store
      split
      · split
        · exact gd_arrOk_congr this rfl rfl (fun k hk => hk)
        · exact this
      · exact this
    have h1 := gd_arr_release _ (ctx'.executed) h0
    dsimp only
    split
    · exact gd_arrOk_congr h1 rfl rfl (by
        intro k hk; simp
            only [AbstractCore.unflight, Dafny.Map.mem_filter] at hk
        exact hk.1)
    · exact h1
  · exact h

theorem gd_arr_mcNode4 {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2)
    (crypto : Cryptosystem Nonce) (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h : ArrOk node) : ArrOk (mcNode4 pcall crypto mst mtr node) := by
  have h2 := gd_arr_mcNode2 mst mtr node h
  have h3 : ArrOk (mcNode3 pcall crypto mst mtr node) := by
    unfold mcNode3
    split
    next dest ctx l _ =>
      dsimp only
      have ha := gd_arr_admit mst.extra.params (mcNode2 mst mtr node)
        mst.extra.params.issuers ctx.expected ctx.wellformed
        (AbstractCore.offered pcall ctx
          (EnumeratedNetwork.transitionEvent crypto mtr.base))
        (mcNow mst mtr node) h2
      generalize AbstractCore.admit_ mst.extra.params (mcNode2 mst mtr node)
        mst.extra.params.issuers ctx.expected ctx.wellformed
        (AbstractCore.offered pcall ctx
          (EnumeratedNetwork.transitionEvent crypto mtr.base))
        (mcNow mst mtr node) = na at ha ⊢
      split
      · exact ha
      · have hl : ArrOk
            (AbstractCore.learn pcall na
            mtr (EnumeratedNetwork.transitionEvent crypto mtr.base)
              (mcNow mst mtr node)) := by
          unfold AbstractCore.learn
          split
          · split
            · exact gd_arr_adopt _ _ _ ha
            · exact ha
          · exact ha
        have hk := gd_keepAnswer_arr pcall (AbstractCore.learn pcall na
            mtr (EnumeratedNetwork.transitionEvent crypto mtr.base) (mcNow mst mtr node))
            mst.nodes.length mtr (EnumeratedNetwork.transitionEvent crypto mtr.base)
        have hc := gd_arrOk_congr hl hk.1 hk.2.1 (fun k h => hk.2.2 ▸ h)
        have hcount : ∀ (n : AbstractCore.Node) evt,
            (AbstractCore.count pcall mst.extra.priv mst.extra.params
              mst.nodes.length n evt).held = n.held ∧
            (AbstractCore.count pcall mst.extra.priv mst.extra.params
              mst.nodes.length n evt).arrivals = n.arrivals ∧
            (AbstractCore.count pcall mst.extra.priv mst.extra.params
              mst.nodes.length n evt).inflight = n.inflight := by
          intro n evt; simp only [AbstractCore.count]; split <;> simp
        exact gd_arrOk_congr hc (hcount _ _).1 (hcount _ _).2.1
          (fun k h => (hcount _ _).2.2 ▸ h)
    · exact h
  unfold mcNode4
  split
  next ctx _ _ =>
    have hm := gd_arr_mark _ (ctx.proposed) h3
    unfold AbstractCore.track
    dsimp only
    repeat' split
    all_goals exact gd_arrOk_congr hm rfl rfl (fun k hk => hk)
  · exact h

theorem gd_arr_stabilize {P2 : Type}
    (pcall : AbstractCore.PrivateCall P2) (priv : P2)
    (node : AbstractCore.Node) (stable : Option
        (SeqNum × Runtime.Message × Runtime.Message)) (h : ArrOk node) :
      ArrOk (AbstractCore.stabilize pcall priv node stable) := by
  unfold AbstractCore.stabilize
  split
  · split
    · dsimp only
      apply gd_arr_release
      exact gd_arrOk_congr h rfl rfl (by
        intro k hk; simp only [Dafny.Map.mem_filter] at hk; exact hk.1)
    · exact h
  · exact h

theorem gd_arr_step {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with | .local_ _ _ _ => True | .global _ => False)
    (h2 : ArrOk node) :
    ArrOk
      (AbstractCore.nextNodeLocal pcall crypto codec mst mtr node) := by
  rcases hb : mtr.base with g | ⟨dest, ctx, l⟩
  · simp [hb] at h1
  · have hn : (∃ t, l = .timeout t) ∨ (∀ t, l ≠ .timeout t) := by
      cases l <;> simp
    rcases hn with ⟨t, rfl⟩ | hn
    · simp only [AbstractCore.nextNodeLocal, hb]
      split
      · exact h2
      · refine gd_arrOk_congr h2 ?_ ?_ ?_ <;>
          simp only [AbstractCore.suspect] <;> split_ifs <;> simp
    · have hs := mc_step pcall crypto codec mst mtr node (by
        simp only [hb]; cases l with
        | timeout t => exact absurd rfl (hn t)
        | _ => simp)
      simp only [hb] at hs
      rw [hs]
      have h4 := gd_arr_mcNode4 pcall crypto mst mtr node h2
      have h5 : ArrOk (mcNode5 pcall crypto mst mtr node) := by
        simp only [mcNode5, hb]
        exact gd_arrOk_congr h4 (AbstractCore.raise_held _ _)
          (AbstractCore.raise_arrivals _ _)
          (fun k hk => by rw [AbstractCore.raise_inflight] at hk; exact hk)
      have hf :=
        snapshot_frame (P2 := P2) mst.extra.params mst.extra.params.issuers node.ledger
        (mcNode5 pcall crypto mst mtr node) mtr (by simp only [hb])
      generalize AbstractCore.snapshot mst.extra.params
        mst.extra.params.issuers node.ledger
        (mcNode5 pcall crypto mst mtr node) mtr = ns at hf
      have hns : ArrOk ns := by
        rw [← hf] at h5
        exact gd_arrOk_congr h5 rfl rfl (fun k hk => hk)
      have := gd_arr_stabilize pcall mst.extra.priv ns (ctx.stable) hns
      exact gd_arrOk_congr this rfl rfl (fun k hk => hk)

theorem execute_stop (wf : Runtime.Message → Bool) (size : Nat)
    (xn : ExecutionLedger.Ledger)
    (budget : Nat) (stop : SeqNum) (h1 : xn.exec ≤ stop) :
    let xn' := (ExecutionLedger.execute wf size xn budget stop).1
    (xn.exec ≤ xn'.exec ∧ xn'.exec ≤ stop) ∧
    xn'.low = xn.low := by
  induction budget generalizing xn with
  | zero =>
    rw [ExecutionLedger.execute]
    simp only [true_or, ↓reduceDIte]
    exact ⟨⟨Nat.le_refl _, h1⟩, by trivial⟩
  | succ b ih =>
    rw [ExecutionLedger.execute]
    split
    · exact ⟨⟨Nat.le_refl _, h1⟩, rfl⟩
    next hc =>
      simp only [Nat.add_one_ne_zero, false_or, not_or, not_not, not_le] at hc
      have he1 : (ExecutionLedger.executeOne wf size xn).1.exec = xn.exec + 1 ∧
          (ExecutionLedger.executeOne wf size xn).1.low = xn.low :=
        ⟨(ExecutionLedger.executeOne_fields wf size xn).2.2.1,
          (ExecutionLedger.executeOne_fields wf size xn).2.2.2.2⟩
      have hih := ih (ExecutionLedger.executeOne wf size xn).1 (by
        unfold SeqNum at *; omega)
      simp only [Nat.add_sub_cancel] at hih ⊢
      unfold SeqNum at *
      exact ⟨⟨by omega, hih.1.2⟩, hih.2.trans he1.2⟩

theorem step_stop (wf : Runtime.Message → Bool) (size : Nat) (period : SeqNum)
    (xn : ExecutionLedger.Ledger) (d : ExecutionLedger.Decision) (run : Bool) :
    let xn' := (ExecutionLedger.step wf size period xn d run).1
    xn'.low = xn.low ∧
    xn.exec ≤ xn'.exec ∧
    (period > 0 → xn'.exec ≤ xn.exec + period - xn.exec % period) := by
  have hr : (ExecutionLedger.record xn d).exec = xn.exec ∧
      (ExecutionLedger.record xn d).low = xn.low := by
    simp only [ExecutionLedger.record]; split <;> exact ⟨rfl, rfl⟩
  simp only [ExecutionLedger.step]
  split
  · simp only [ExecutionLedger.run]
    have hb := LeafStep.boundary_above (ExecutionLedger.record xn d).exec period
      (ExecutionLedger.record xn d).log.size
    have hx := execute_stop wf size (ExecutionLedger.record xn d)
      (ExecutionLedger.record xn d).log.size
      (ExecutionLedger.boundary (ExecutionLedger.record xn d).exec period
        (ExecutionLedger.record xn d).log.size) (Nat.le_of_lt hb)
    dsimp only at hx
    refine ⟨hx.2.trans hr.2, hr.1 ▸ hx.1.1, fun hp => ?_⟩
    have hbeq :
        ExecutionLedger.boundary (ExecutionLedger.record xn d).exec period
        (ExecutionLedger.record xn d).log.size =
          xn.exec + period - xn.exec % period := by
      simp only [ExecutionLedger.boundary, Nat.pos_iff_ne_zero.1 hp,
          ↓reduceIte, hr.1]
    have := hx.1.2
    rw [hbeq] at this ⊢
    exact this
  · refine ⟨hr.2, Nat.le_of_eq hr.1.symm, fun hp => ?_⟩
    rw [hr.1]
    have := Nat.mod_lt xn.exec hp
    unfold SeqNum at *
    omega

theorem no_boundary_between (e p c : Nat)
    (h1 : p > 0 ∧ e < c ∧ c ≤ e + p - e % p ∧ c % p = 0) :
    c = e + p - e % p := by
  obtain ⟨hp, hlt, hle, hc⟩ := h1
  have he := Nat.div_add_mod e p
  have hcc := Nat.div_add_mod c p
  rw [hc, Nat.add_zero] at hcc
  have hr := Nat.mod_lt e hp
  have hb : e + p - e % p = p * (e / p + 1) := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  rw [hb] at hle ⊢
  rw [← hcc] at hle hlt ⊢
  have h1 : e / p < c / p := by
    by_contra hh
    have := Nat.mul_le_mul_left p (Nat.le_of_not_lt hh)
    omega
  have h2 : c / p ≤ e / p + 1 := Nat.le_of_mul_le_mul_left hle hp
  have : c / p = e / p + 1 := by omega
  rw [this]

theorem gd_snaps_congr {m n : AbstractCore.Node} (p : SeqNum)
    (h : SnapsCover m p) (h1 : n.ledger = m.ledger) (h2 : n.snaps = m.snaps) :
    SnapsCover n p := by
  intro c hc; rw [h2]; rw [h1] at hc; exact h c hc

theorem gd_snaps_stabilize {P2 : Type}
    (pcall : AbstractCore.PrivateCall P2) (priv : P2)
    (node : AbstractCore.Node) (stable : Option
        (SeqNum × Runtime.Message × Runtime.Message))
    (p : SeqNum) (h : SnapsCover node p) :
    SnapsCover (AbstractCore.stabilize pcall priv node stable) p := by
  unfold AbstractCore.stabilize
  split
  next sv =>
    split
    next hc =>
      dsimp only
      generalize hr : AbstractCore.release _ _ = n7
      have hf := release_frame
        { node with
          ledger := ExecutionLedger.install node.ledger sv.1
            (CheckpointCodec.decodeState sv.2.2).cnts,
          scert := sv.2.1, sstate := sv.2.2,
          proposed := node.proposed.filter (fun n => n ≥ sv.1),
          inflight := node.inflight.filter
              (fun k => decide (node.inflight.get! k ≥ sv.1)),
          fetched := node.fetched.filter (fun n => decide (n ≥ sv.1)),
          snaps := node.snaps.filter (fun n => decide (n > sv.1)),
          ckvotes := node.ckvotes.filter (fun n => decide (n > sv.1)) }
        (AbstractCore.staleKeys node.arrivals
          (ExecutionLedger.install node.ledger sv.1
              (CheckpointCodec.decodeState sv.2.2).cnts))
      dsimp only at hf
      rw [hr] at hf
      have hl := congrArg (·.ledger) hf
      have hs := congrArg (·.snaps) hf
      dsimp only at hl hs
      intro c ⟨hc1, hc2, hp, hm⟩
      rw [hs, Dafny.Map.mem_filter]
      rw [hl] at hc1 hc2
      have hlow := hc.1
      unfold ExecutionLedger.install ExecutionLedger.compact at hc1 hc2
      split_ifs at hc1 hc2 with g1 g2 g3
      all_goals simp only at hc1 hc2
      all_goals first
        | (exfalso; unfold SeqNum at *; omega)
        | exact ⟨h c ⟨by unfold SeqNum at *; omega, hc2, hp, hm⟩,
            by simp only [decide_eq_true_eq]; unfold SeqNum at *; omega⟩
    · exact h
  · exact h

theorem mc_snaps_step {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with | .local_ _ _ _ => True | .global _ => False)
    (h2 : SnapsCover node mst.extra.params.period) :
    SnapsCover
      (AbstractCore.nextNodeLocal pcall crypto codec mst mtr node)
      mst.extra.params.period := by
  rcases hb : mtr.base with g | ⟨dest, ctx, l⟩
  · simp [hb] at h1
  have hn : (∃ t, l = .timeout t) ∨ (∀ t, l ≠ .timeout t) := by cases l <;> simp
  rcases hn with ⟨t, rfl⟩ | hn
  · simp only [AbstractCore.nextNodeLocal, hb]
    split
    · exact h2
    · refine gd_snaps_congr _ h2 ?_ ?_ <;>
        simp only [AbstractCore.suspect] <;> split_ifs <;> rfl
  have hs := mc_step pcall crypto codec mst mtr node (by
    simp only [hb]; cases l with
    | timeout t => exact absurd rfl (hn t)
    | _ => simp)
  simp only [hb] at hs
  rw [hs]
  set p := mst.extra.params.period
  have hf4 := mcNode4_frame pcall crypto mst mtr node (by simp [hb])
  dsimp only at hf4
  set l5 := (ExecutionLedger.step ctx.wellformed mst.extra.params.issuers p node.ledger
    (ctx.record) (ctx.run)).1 with hl5
  have h5 : (mcNode5 pcall crypto mst mtr node).ledger = l5 ∧
      (mcNode5 pcall crypto mst mtr node).snaps = node.snaps := by
    simp only [mcNode5, hb]
    exact ⟨rfl, (AbstractCore.raise_snaps _ _).trans hf4.2.2.2⟩
  have hss := step_stop ctx.wellformed mst.extra.params.issuers p node.ledger
      (ctx.record) (ctx.run)
  dsimp only at hss
  rw [← hl5] at hss
  have hns : SnapsCover (AbstractCore.snapshot mst.extra.params
      mst.extra.params.issuers node.ledger
      (mcNode5 pcall crypto mst mtr node) mtr) p := by
    have hcov : ∀ c : SeqNum, l5.low < c ∧ c ≤ l5.exec ∧ p > 0 ∧ c % p = 0 →
        c ∈ node.snaps ∨
          (c = l5.exec ∧ ExecutionLedger.reaches node.ledger l5 p = true ∧
          l5.exec > l5.low) := by
      intro c ⟨hc1, hc2, hp, hm⟩
      by_cases hle : c ≤ node.ledger.exec
      · left; exact h2 c ⟨by rw [← hss.1]; exact hc1, hle, hp, hm⟩
      · right
        have hb' := no_boundary_between node.ledger.exec p c
          ⟨hp, Nat.lt_of_not_le hle, le_trans hc2 (hss.2.2 hp), hm⟩
        have hbnd := hss.2.2 hp
        have hce : c = l5.exec := by unfold SeqNum at *; omega
        refine ⟨hce, ?_, by rw [← hce]; exact hc1⟩
        simp only [ExecutionLedger.reaches, Bool.and_eq_true,
            decide_eq_true_eq, beq_iff_eq]
        rw [← hce]
        exact ⟨⟨hp, Nat.lt_of_not_le hle⟩, hm⟩
    simp only [AbstractCore.snapshot, hb]
    split
    next hr =>
      intro c hc
      rw [h5.1] at hc
      simp only [Dafny.Map.mem_insert]
      rcases hcov c hc with h | ⟨h, -⟩
      · right; rw [h5.2]; exact h
      · left; rw [h5.1]; exact h
    next hr =>
      intro c hc
      rw [h5.1] at hc hr
      rcases hcov c hc with h | ⟨-, h, h'⟩
      · rw [h5.2]; exact h
      · exact absurd ⟨h, h'⟩ hr
  exact gd_snaps_congr _
      (gd_snaps_stabilize pcall mst.extra.priv _ (ctx.stable) p hns) rfl rfl

theorem gd_time_answered {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with | .local_ _ _ _ => True | .global _ => False)
    (h2 : ∀ d, d ∈ node.answered → (node.answered.get! d).2 ≤ mst.time) :
    let n' := AbstractCore.nextNodeLocal pcall crypto codec mst mtr node
    ∀ d, d ∈ n'.answered → (n'.answered.get! d).2 ≤ mst.time := by
  rcases hb : mtr.base with g | ⟨dest, ctx, l⟩
  · simp [hb] at h1
  · have hn : (∃ t, l = .timeout t) ∨ (∀ t, l ≠ .timeout t) := by
      cases l <;> simp
    rcases hn with ⟨t, rfl⟩ | hn
    · simp only [AbstractCore.nextNodeLocal, hb]
      split
      · exact h2
      · simp only [AbstractCore.suspect]
        split_ifs <;> exact h2
    · have hs := mc_step pcall crypto codec mst mtr node (by
        simp only [hb]; cases l with
        | timeout t => exact absurd rfl (hn t)
        | _ => simp)
      simp only [hb] at hs
      dsimp only
      rw [hs]
      dsimp only
      have hnow : mcNow mst mtr node ≤ mst.time := by
        simp only [mcNow]; exact gd_clamp_le _ _
      simp only [mcAnswered, hb, AbstractCore.answered]
      split
      · split
        next av _ _ =>
          intro d hd
          simp only [Dafny.Map.get!, Dafny.Map.get?_insert_eq]
          split
          · simp only [Option.get!_some]; exact hnow
          next hne =>
            have hd' : d ∈ node.answered := by
              simp only [Dafny.Map.mem_insert] at hd
              rcases hd with h | h
              · exact absurd h hne
              · exact h
            have := h2 d hd'
            simpa [Dafny.Map.get!] using this
        · exact h2
      · exact h2

def SinceStepOk (node n' : AbstractCore.Node) (now : Time) : Prop :=
  ∀ k, k ∈ n'.since → n'.since.get! k = now ∨
    (k ∈ node.since ∧ n'.since.get! k = node.since.get! k ∧
        n'.epoch = node.epoch)

theorem install_low' (l : ExecutionLedger.Ledger) (h : SeqNum)
    (cnts : List ExecutionLedger.Counter) (hh : h > l.low) :
    (ExecutionLedger.install l h cnts).low = h := by
  simp only [ExecutionLedger.install, ExecutionLedger.compact]
  split <;> simp

theorem mcl_step_no_stab {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False)
    (h2 : (AbstractCore.nextNodeLocal pcall crypto codec mst mtr
        node).ledger.low = node.ledger.low) :
    match mtr.base with
    | .local_ _ ctx _ =>
      let p := mst.extra.params.period
      let l1 :=
        (ExecutionLedger.step ctx.wellformed mst.extra.params.issuers p node.ledger
        (ctx.record) (ctx.run)).1
      let n' :=
          AbstractCore.nextNodeLocal pcall crypto codec mst mtr node
      n'.ledger = l1 ∧
      l1.low = node.ledger.low ∧
      node.ledger.exec ≤ l1.exec ∧
      (p > 0 → l1.exec ≤ node.ledger.exec + p - node.ledger.exec % p)
    | .global _ => True := by
  obtain ⟨base, ab⟩ := mtr
  cases base with
  | global g => exact h1.elim
  | local_ d ctx l =>
  have hL := mc_ledger pcall crypto codec mst ⟨.local_ d ctx l, ab⟩ node trivial
  have hS := step_stop ctx.wellformed mst.extra.params.issuers
    mst.extra.params.period node.ledger (ctx.record) (ctx.run)
  simp only at hL hS ⊢
  have hL' : (AbstractCore.nextNodeLocal pcall crypto codec mst
      ⟨.local_ d ctx l, ab⟩ node).ledger = ledgerAfter pcall mst.extra.priv
        (ExecutionLedger.step ctx.wellformed mst.extra.params.issuers
          mst.extra.params.period
          node.ledger (ctx.record) (ctx.run)).1 (ctx.stable) := by
    rw [hL]; cases l <;> simp_all
  clear hL; have hL := hL'
  set l1 := (ExecutionLedger.step ctx.wellformed mst.extra.params.issuers
    mst.extra.params.period node.ledger (ctx.record) (ctx.run)).1 with hl1
  have hns : ¬ MCStabilizes pcall mst.extra.priv l1.low (ctx.stable) := by
    intro hs
    rw [hL] at h2
    simp only [ledgerAfter, LeafStep.gd_ite_t _ _ hs] at h2
    rw [install_low' _ _ _ hs.2.1] at h2
    have := hs.2.1; rw [hS.1, ← h2] at this; exact absurd this (lt_irrefl _)
  have hle : (AbstractCore.nextNodeLocal pcall crypto codec mst
      ⟨.local_ d ctx l, ab⟩ node).ledger = l1 := by
    rw [hL]; simp only [ledgerAfter, LeafStep.gd_ite_f _ _ hns]
  exact ⟨hle, hS.1, hS.2.1, hS.2.2⟩

theorem countedVote_congr {P2 : Type}
    (pcall : AbstractCore.PrivateCall P2) (priv : P2)
    (params : AbstractCore.Parameters) (size : NodeID)
    (n n' : AbstractCore.Node)
    (evt : Event) (h1 : n'.ckvotes = n.ckvotes) (h2 : n'.ledger = n.ledger) :
    AbstractCore.countedVote pcall priv params size n' evt =
      AbstractCore.countedVote pcall priv params size n evt := by
  unfold AbstractCore.countedVote
  simp only [h2, votes_congr n n' _ h1]

theorem count_votes {P2 : Type}
    (pcall : AbstractCore.PrivateCall P2) (priv : P2)
    (params : AbstractCore.Parameters) (size : NodeID)
    (node : AbstractCore.Node) (evt : Event) (c : SeqNum) :
    let n3 := AbstractCore.count pcall priv params size node evt
    let cv := AbstractCore.countedVote pcall priv params size node evt
    (∀ v, v ∈ AbstractCore.votes node c →
        v ∈ AbstractCore.votes n3 c) ∧
    (cv.isSome = true ∧ cv.get!.2.1 = c →
        cv.get!.1 ∈ AbstractCore.votes n3 c) := by
  intro n3 cv
  have hn3 : n3 = AbstractCore.count pcall priv params size node evt :=
      rfl
  unfold AbstractCore.count at hn3
  simp only at hn3
  split at hn3
  next vv hvv =>
    have hcv : cv = some vv := hvv
    rw [hn3, hcv]
    constructor
    · intro v hv
      rw [votes_eq] at hv ⊢
      simp only
      rw [Dafny.Map.get?_insert_eq]
      split_ifs with he
      · subst he; simp only [Option.getD_some, Dafny.Map.mem_insert]
        right; rw [← votes_eq] at hv; exact hv
      · exact hv
    · rintro ⟨-, hc⟩
      simp only [Option.get!_some] at hc ⊢
      rw [votes_eq]
      simp only
      rw [hc, Dafny.Map.get?_insert]
      simp
  next hvv =>
    have hcv : cv = none := hvv
    rw [hn3, hcv]
    exact ⟨fun v hv => hv, fun h => by simp at h⟩

theorem install_exec (l : ExecutionLedger.Ledger)
    (h : SeqNum) (cnts : List ExecutionLedger.Counter) :
    (ExecutionLedger.install l h cnts).exec =
      if h > l.exec then h else l.exec := by
  unfold ExecutionLedger.install ExecutionLedger.compact
  split_ifs <;> simp_all

theorem mc_votes_count_aux {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2)
    (crypto : Cryptosystem Nonce) (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node) (c : Nat)
    (h1 : match mtr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False) :
    let node3 := mcNode3 pcall crypto mst mtr node
    let evt := EnumeratedNetwork.transitionEvent crypto mtr.base
    let cv :=
        AbstractCore.countedVote pcall mst.extra.priv mst.extra.params
        mst.nodes.length node evt
    (∀ v, v ∈ AbstractCore.votes node c →
        v ∈ AbstractCore.votes node3 c) ∧
    (match mtr.base with
     | .local_ _ _ l =>
       ¬ (match l with | .interrupt => True | _ => False) ∧ cv.isSome = true ∧
           cv.get!.2.1 = c → cv.get!.1 ∈ AbstractCore.votes node3 c
     | .global _ => True) := by
  obtain ⟨base, ab⟩ := mtr
  cases base with
  | global g => exact h1.elim
  | local_ dest ctx lt =>
  have hF2 := mcNode2_frame mst ⟨.local_ dest ctx lt, ab⟩ node trivial
  have hc2 : (mcNode2 mst ⟨.local_ dest ctx lt, ab⟩ node).ckvotes =
      node.ckvotes := by
    simpa using congrArg AbstractCore.Node.ckvotes hF2
  have hl2 : (mcNode2 mst ⟨.local_ dest ctx lt, ab⟩ node).ledger =
      node.ledger := by simpa using congrArg AbstractCore.Node.ledger hF2
  cases lt with
  | timeout t => exact (h1 trivial).elim
  | interrupt =>
    intro node3 evt cv
    have h3 : node3.ckvotes = node.ckvotes := by
      show (mcNode3 pcall crypto mst ⟨.local_ dest ctx .interrupt, ab⟩
          node).ckvotes = _
      unfold mcNode3 AbstractCore.admit_
      simp only
      split <;> (try split) <;> simp [hc2]
    exact
        ⟨fun v hv => by rw [votes_congr _ _ _ h3]; exact hv, fun h =>
                         (h.1 trivial).elim⟩
  | message cr sr msg ps =>
    intro node3 evt cv
    set n2 :=
        mcNode2 mst ⟨.local_ dest ctx (.message cr sr msg ps), ab⟩ node with hn2
    set na :=
      AbstractCore.admit_ mst.extra.params n2
      mst.extra.params.issuers ctx.expected ctx.wellformed (AbstractCore.offered pcall ctx evt)
      (mcNow mst ⟨.local_ dest ctx (.message cr sr msg ps), ab⟩ node) with hna
    set nl := AbstractCore.learn pcall na
      ⟨.local_ dest ctx (.message cr sr msg ps), ab⟩ evt
      (mcNow mst ⟨.local_ dest ctx (.message cr sr msg ps), ab⟩ node) with hnl
    set nk := AbstractCore.keepAnswer pcall nl mst.nodes.length
      ⟨.local_ dest ctx (.message cr sr msg ps), ab⟩ evt with hnk
    have hFa :=
      admit_frame mst.extra.params n2 mst.extra.params.issuers
      ctx.expected ctx.wellformed (AbstractCore.offered pcall ctx evt)
        (mcNow mst ⟨.local_ dest ctx (.message cr sr msg ps), ab⟩ node)
    have hFl :=
      learn_frame pcall na ⟨.local_ dest ctx (.message cr sr msg ps), ab⟩ evt
      (mcNow mst ⟨.local_ dest ctx (.message cr sr msg ps), ab⟩ node) trivial
    have hFk := keep_frame pcall nl mst.nodes.length
        ⟨.local_ dest ctx (.message cr sr msg ps), ab⟩ evt trivial
    have hck : nk.ckvotes = node.ckvotes := by
      have e1 : na.ckvotes = n2.ckvotes := by
        simpa using congrArg AbstractCore.Node.ckvotes hFa
      have e2 : nl.ckvotes = na.ckvotes := by
        simpa using congrArg AbstractCore.Node.ckvotes hFl
      have e3 : nk.ckvotes = nl.ckvotes := by
        simpa using congrArg AbstractCore.Node.ckvotes hFk
      rw [e3, e2, e1, hc2]
    have hlg : nk.ledger = node.ledger := by
      have e1 : na.ledger = n2.ledger := by
        simpa using congrArg AbstractCore.Node.ledger hFa
      have e2 : nl.ledger = na.ledger := by
        simpa using congrArg AbstractCore.Node.ledger hFl
      have e3 : nk.ledger = nl.ledger := by
        simpa using congrArg AbstractCore.Node.ledger hFk
      rw [e3, e2, e1, hl2]
    have h3 :
        node3 = AbstractCore.count pcall mst.extra.priv mst.extra.params
        mst.nodes.length nk evt := rfl
    have hcv :
        AbstractCore.countedVote pcall mst.extra.priv mst.extra.params
        mst.nodes.length nk evt = cv := countedVote_congr _ _ _ _ _ _ _ hck hlg
    have hC := count_votes pcall mst.extra.priv mst.extra.params
        mst.nodes.length nk evt c
    simp only [hcv] at hC
    rw [h3]
    refine ⟨fun v hv => hC.1 v (by rw [votes_congr _ _ _ hck]; exact hv),
        fun h => hC.2 h.2⟩

theorem mc_due_step {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : (match mtr.base with | .local_ _ _ _ => True | .global _ => False) ∧
        AbstractCore.Clocked node) :
    let n' := AbstractCore.nextNodeLocal pcall crypto codec mst mtr node
    let dur := mst.extra.params.duration
    AbstractCore.TicksDue mst mtr node ∨
      (match mtr.base with
       | .local_ dest _ _ =>
         dueBoundOf (AbstractCore.nextClocks mst mtr) dest n'.sent
           dur mst.delay ≤
           dueBoundOf mst.extra.clocks dest node.sent dur mst.delay
       | .global _ => True) := by
  obtain ⟨hl, hC⟩ := h1
  obtain ⟨base, ab⟩ := mtr
  cases base with
  | global g => exact hl.elim
  | local_ dest ctx lt =>
  cases lt with
  | timeout t =>
    by_cases hT : AbstractCore.TicksDue mst
        (⟨.local_ dest ctx (.timeout t), ab⟩ :
            AbstractCore.Transition P2 Nonce) node
    · exact Or.inl hT
    · have := dueBound_no_tick pcall crypto codec mst
        ⟨.local_ dest ctx (.timeout t), ab⟩ node trivial (Or.inl hC) hT
      exact Or.inr this.2
  | interrupt =>
    refine Or.inr (le_of_eq ?_)
    have k3 := mcNode3_keeps (Nonce := Nonce) mst
        ⟨.local_ dest ctx .interrupt, ab⟩ node trivial
    have k4 :=
        mcNode4_keeps pcall crypto mst ⟨.local_ dest ctx .interrupt, ab⟩ node
        trivial
    have k5 :=
        mc_next_keeps pcall crypto codec mst ⟨.local_ dest ctx .interrupt, ab⟩
        node (fun h => h)
    simp only at k3 k4 k5 ⊢
    rw [k5.1, k4.2.1, k3.2.1]
    rfl
  | message cr sr msg ps =>
    refine Or.inr (le_of_eq ?_)
    have k3 := mcNode3_keeps (Nonce := Nonce) mst
        ⟨.local_ dest ctx (.message cr sr msg ps), ab⟩ node trivial
    have k4 := mcNode4_keeps pcall crypto mst
        ⟨.local_ dest ctx (.message cr sr msg ps), ab⟩ node trivial
    have k5 := mc_next_keeps pcall crypto codec mst
      ⟨.local_ dest ctx (.message cr sr msg ps), ab⟩ node (fun h => h)
    simp only at k3 k4 k5 ⊢
    rw [k5.1, k4.2.1, k3.2.1]
    rfl

theorem mc_castAt {P2 Nonce : Type} (pcall : AbstractCore.PrivateCall P2)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node) (k : NodeID × NodeID × SeqNum) (lo : Nat)
    (h1 : match mtr.base with
      | .local_ dest _ _ => dest < mst.nodes.length ∧
          mst.nodes[dest]! = some node
      | .global _ => False)
    (h2 : mst.extra.params.period > 0 ∧ lo % mst.extra.params.period = 0 ∧
      (match mtr.base with | .local_ dest _ _ => k.1 =
                            dest | .global _ => False))
    (h3 : k.2.2 = lo + mst.extra.params.period ∧ lo ≤ node.ledger.exec ∧
        node.ledger.exec < k.2.2)
    (h4 : node.ledger.low < k.2.2)
    (h5 : (AbstractCore.nextNodeLocal pcall crypto codec mst mtr
        node).ledger.low < k.2.2)
    (h6 : (AbstractCore.nextNodeLocal pcall crypto codec mst mtr
        node).ledger.exec ≥ k.2.2) :
    AbstractCore.SendsVote mst mtr k := by
  obtain ⟨base, ab⟩ := mtr
  cases base with
  | global g => exact h1.elim
  | local_ dest ctx lt =>
  obtain ⟨hdl, hnode⟩ := h1
  obtain ⟨hp, hlo, hk1⟩ := h2
  obtain ⟨hk2, hle, hlt⟩ := h3
  have hn : mst.nodes[dest]!.get! = node := by rw [hnode]; rfl
  have hL :=
      mc_ledger pcall crypto codec mst ⟨.local_ dest ctx lt, ab⟩ node trivial
  simp only at hL hk1
  rw [hL] at h5 h6
  have hS := step_stop ctx.wellformed mst.extra.params.issuers
    mst.extra.params.period node.ledger (ctx.record) (ctx.run)
  simp only at hS
  have hMA := mod_aligned lo mst.extra.params.period node.ledger.exec
      ⟨hp, hlo, hle, by sh_omega⟩
  have hBM := LeafStep.boundary_mod lo mst.extra.params.period ⟨hp, hlo⟩
  have hex : (ledgerAfter pcall mst.extra.priv
        (ExecutionLedger.step ctx.wellformed mst.extra.params.issuers
        mst.extra.params.period node.ledger (ctx.record) (ctx.run)).1
          (ctx.stable)).low < k.2.2 →
      (ledgerAfter pcall mst.extra.priv
        (ExecutionLedger.step ctx.wellformed mst.extra.params.issuers
        mst.extra.params.period node.ledger (ctx.record) (ctx.run)).1
          (ctx.stable)).exec ≥ k.2.2 →
      (ExecutionLedger.step ctx.wellformed mst.extra.params.issuers
        mst.extra.params.period node.ledger
        (ctx.record) (ctx.run)).1.exec = k.2.2 := by
    intro h5 h6
    have hS3 := hS.2.2 hp
    unfold ledgerAfter at h5 h6
    split_ifs at h5 h6 with hst
    · rw [install_low _ _ _ hst.2.1] at h5
      rw [install_exec] at h6
      split_ifs at h6 <;> sh_omega
    · sh_omega
  unfold AbstractCore.SendsVote
  simp only [hn]
  refine ⟨hk1, Or.inl ?_⟩
  cases lt with
  | timeout t =>
    simp only [↓reduceIte] at h6
    exact absurd h6 (by sh_omega)
  | interrupt =>
    simp only [↓reduceIte] at h5 h6
    have he := hex h5 h6
    unfold AbstractCore.castAt
    simp only
    rw [ite_eq_left ⟨by simp only [ExecutionLedger.reaches, he, hk2]; simp
                         [hp, hBM]; sh_omega,
      by rw [he, hS.1]; sh_omega⟩]
    exact ⟨rfl, he⟩
  | message cr sr msg ps =>
    simp only [↓reduceIte] at h5 h6
    have he := hex h5 h6
    unfold AbstractCore.castAt
    simp only
    rw [ite_eq_left ⟨by simp only [ExecutionLedger.reaches, he, hk2]; simp
                         [hp, hBM]; sh_omega,
      by rw [he, hS.1]; sh_omega⟩]
    exact ⟨rfl, he⟩

theorem next_boundary_le_aux (e lo p : Nat)
    (h1 : p > 0 ∧ lo % p = 0 ∧ e < lo) : e + p - e % p ≤ lo := by
  obtain ⟨hp, hl, he⟩ := h1
  have h1 := Nat.div_add_mod e p
  have h2 := Nat.div_add_mod lo p
  rw [hl] at h2
  have hm := Nat.mod_lt e hp
  have hq : e / p < lo / p := by
    by_contra hc
    have := Nat.mul_le_mul_left p (Nat.le_of_not_lt hc)
    omega
  have := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hq)
  rw [Nat.mul_succ] at this
  omega

theorem mc_below_lo {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node) (lo : Nat)
    (h1 : match mtr.base with | .local_ _ _ _ => True | .global _ => False)
    (h2 : mst.extra.params.period > 0 ∧ lo % mst.extra.params.period = 0 ∧
        node.ledger.exec < lo)
    (h3 : (AbstractCore.nextNodeLocal pcall crypto codec mst mtr
        node).ledger.low ≤ lo) :
    (AbstractCore.nextNodeLocal pcall crypto codec mst mtr
        node).ledger.exec ≤ lo := by
  obtain ⟨base, ab⟩ := mtr
  cases base with
  | global g => exact h1.elim
  | local_ dest ctx lt =>
  obtain ⟨hp, hlo, he⟩ := h2
  have hL :=
      mc_ledger pcall crypto codec mst ⟨.local_ dest ctx lt, ab⟩ node trivial
  simp only at hL
  rw [hL] at h3 ⊢
  split_ifs at h3 ⊢ with ht
  · sh_omega
  · have hS := step_stop ctx.wellformed mst.extra.params.issuers
      mst.extra.params.period node.ledger (ctx.record) (ctx.run)
    simp only at hS
    have hB := next_boundary_le_aux node.ledger.exec lo
        mst.extra.params.period ⟨hp, hlo, he⟩
    have hS3 := hS.2.2 hp
    unfold ledgerAfter at h3 ⊢
    split_ifs at h3 ⊢ with hst
    · rw [install_low _ _ _ hst.2.1] at h3
      rw [install_exec]
      split_ifs <;> sh_omega
    · sh_omega

theorem answered_at {P2 : Type}
    (pcall : AbstractCore.PrivateCall P2) (priv : P2)
    (params : AbstractCore.Parameters) (size : NodeID)
    (node : AbstractCore.Node) (id : NodeID) (evt : Event) (now : Time)
    (h : NodeID) (hn :
      ¬ (AbstractCore.staleAsker pcall priv size node id evt = some h ∧
      AbstractCore.MayAnswer node params h now)) :
    (AbstractCore.answered pcall priv params size node id evt now).get?
      h = node.answered.get? h := by
  unfold AbstractCore.answered
  dsimp only
  split
  next av hav =>
    split
    next hm =>
      have hne : h ≠ av := by rintro rfl; exact hn ⟨hav, hm⟩
      exact Dafny.Map.get?_insert_of_ne _ _ _ _ hne
    · rfl
  · rfl

theorem nextNode_timeout_answered {P2 Message Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (mst : AbstractCore.State P2)
    (dest : NodeID) (ctx : CoreAPI.Context) (t : Time)
    (abs : AbstractCore.ExtraTransition P2)
    (node : AbstractCore.Node) :
    (AbstractCore.nextNodeLocal pcall crypto codec mst
      ⟨.local_ dest ctx (.timeout t), abs⟩ node).answered = node.answered := by
  simp only [AbstractCore.nextNodeLocal]
  split
  · rfl
  · unfold AbstractCore.suspect; split_ifs <;> rfl

theorem next_answered_at {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (dest : NodeID) (ctx : CoreAPI.Context)
    (ml : EnumeratedNetwork.LocalTransition Nonce)
    (abs : AbstractCore.ExtraTransition P2)
    (node : AbstractCore.Node) (h : NodeID) :
    ¬ (¬ (match ml with | .timeout _ => True | _ => False) ∧
      AbstractCore.staleAsker pcall mst.extra.priv
        mst.nodes.length node dest
        (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx ml)) = some h ∧
      AbstractCore.MayAnswer node mst.extra.params h
        (mcNow mst ⟨.local_ dest ctx ml, abs⟩ node)) →
    (AbstractCore.nextNodeLocal pcall crypto codec mst
      ⟨.local_ dest ctx ml, abs⟩ node).answered.get? h =
        node.answered.get? h := by
  have post : ∀ ml' : EnumeratedNetwork.LocalTransition Nonce,
      ¬ (match ml' with | .timeout _ => True | _ => False) →
      (AbstractCore.nextNodeLocal pcall crypto codec mst
        ⟨.local_ dest ctx ml', abs⟩ node).answered = mcAnswered pcall crypto mst
          ⟨.local_ dest ctx ml', abs⟩ node := by
    intro ml' hml'
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hans⟩ :=
      mc_post pcall crypto codec mst ⟨.local_ dest ctx ml', abs⟩ node hml'
    exact hans
  intro hA
  · cases ml with
    | timeout t => rw [nextNode_timeout_answered]
    | interrupt =>
      rw [post _ (fun h => h)]
      exact answered_at _ _ _ _ _ _ _ _ _ (fun hh => hA ⟨fun h => h, hh⟩)
    | message c s m p =>
      rw [post _ (fun h => h)]
      exact answered_at _ _ _ _ _ _ _ _ _ (fun hh => hA ⟨fun h => h, hh⟩)

theorem good_release_since (node : AbstractCore.Node)
    (keys : List CoreAPI.Key) :
    let n' := AbstractCore.release node keys
    n'.epoch = node.epoch ∧
    ∀ k, k ∈ n'.since → k ∈ node.since ∧
      n'.since.get! k = node.since.get! k := by
  induction keys generalizing node with
  | nil =>
    simp only [AbstractCore.release, List.length_nil, ↓reduceDIte]
    exact ⟨trivial, fun k hk => ⟨hk, trivial⟩⟩
  | cons k ks ih =>
    rw [AbstractCore.release]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero, List.drop_one, List.tail_cons]
    obtain ⟨e1, s1⟩ := ih (AbstractCore.releaseKey node k)
    have hrk : (AbstractCore.releaseKey node k).epoch = node.epoch ∧
        ∀ k', k' ∈ (AbstractCore.releaseKey node k).since →
          k' ∈ node.since ∧
          (AbstractCore.releaseKey node k).since.get! k' =
            node.since.get! k' := by
      simp only [AbstractCore.releaseKey]
      split
      · refine ⟨rfl, fun k' hk' => ?_⟩
        simp only [Dafny.Map.mem_erase] at hk' ⊢
        exact ⟨hk'.2, Dafny.Map.get!_erase_of_ne _ _ _ hk'.1⟩
      · exact ⟨rfl, fun k' hk' => ⟨hk', rfl⟩⟩
    refine ⟨e1.trans hrk.1, fun k' hk' => ?_⟩
    obtain ⟨a, b⟩ := s1 k' hk'
    obtain ⟨c, d⟩ := hrk.2 k' a
    exact ⟨c, b.trans d⟩

theorem good_mark_since (node : AbstractCore.Node)
    (marks : List (SeqNum × Option CoreAPI.Key)) :
    (AbstractCore.mark node marks).since = node.since ∧
    (AbstractCore.mark node marks).epoch = node.epoch := by
  induction marks generalizing node with
  | nil => simp [AbstractCore.mark]
  | cons m ms ih =>
    rw [AbstractCore.mark]
    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte,
      List.getElem_cons_zero, List.drop_one, List.tail_cons]
    obtain ⟨slot, okey⟩ := m
    dsimp only
    split
    · split
      · exact ih _
      · exact ih _
    · exact ih _

theorem r11_stabilize_since {P2 : Type}
    (pcall : AbstractCore.PrivateCall P2) (priv : P2)
    (node : AbstractCore.Node) (stable : Option
        (SeqNum × Runtime.Message × Runtime.Message)) :
    let n' := AbstractCore.stabilize pcall priv node stable
    n'.epoch = node.epoch ∧
    ∀ k, k ∈ n'.since → k ∈ node.since ∧
      n'.since.get! k = node.since.get! k := by
  simp only [AbstractCore.stabilize]
  split
  · split
    · exact good_release_since _ _
    · exact ⟨rfl, fun k hk => ⟨hk, rfl⟩⟩
  · exact ⟨rfl, fun k hk => ⟨hk, rfl⟩⟩

theorem mc_final {P2 Nonce : Type} (pcall : AbstractCore.PrivateCall P2)
    (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with
      | .local_ _ _ l => ¬ (match l with | .timeout _ => True | _ => False)
      | .global _ => False) :
    let n' := AbstractCore.nextNodeLocal pcall crypto codec mst mtr node
    let node4 := mcNode4 pcall crypto mst mtr node
    n'.epoch = node4.epoch ∧
    (∀ k, k ∈ n'.since → k ∈ node4.since ∧ n'.since.get! k =
        node4.since.get! k) := by
  have hloc :
      match mtr.base with | .local_ _ _ _ => True | .global _ => False := by
    revert h1; cases mtr.base <;> simp
  have hstep := mc_step pcall crypto codec mst mtr node h1
  have h5 := mcNode5_frame pcall crypto mst mtr node hloc
  have hsn := snapshot_frame mst.extra.params mst.extra.params.issuers node.ledger
    (mcNode5 pcall crypto mst mtr node) mtr hloc
  have e5s : (mcNode5 pcall crypto mst mtr node).since =
      (mcNode4 pcall crypto mst mtr node).since := by rw [← h5]
  have e5e : (mcNode5 pcall crypto mst mtr node).epoch =
      (mcNode4 pcall crypto mst mtr node).epoch := by rw [← h5]
  have ess := congrArg AbstractCore.Node.since hsn
  have ese := congrArg AbstractCore.Node.epoch hsn
  simp only at ess ese
  revert hstep
  rcases mtr with ⟨base, abs⟩
  cases base with
  | global _ => simp at h1
  | local_ dest ctx l =>
    intro hstep
    simp only at hstep
    simp only [hstep]
    have hS := r11_stabilize_since pcall mst.extra.priv
      (AbstractCore.snapshot mst.extra.params
        mst.extra.params.issuers node.ledger
        (mcNode5 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node)
          ⟨.local_ dest ctx l, abs⟩)
      (ctx.stable)
    refine ⟨by rw [hS.1, ese, e5e], fun k hk => ?_⟩
    obtain ⟨a, b⟩ := hS.2 k hk
    rw [ess, e5s] at a b
    exact ⟨a, b⟩

theorem since_trans_gs (a b c : AbstractCore.Node) (now : Time)
    (h1 : SinceStepOk a b now) (h2 : SinceStepOk b c now) :
      SinceStepOk a c now := by
  intro k hk
  rcases h2 k hk with h | ⟨hb, hcb, hec⟩
  · exact Or.inl h
  · rcases h1 k hb with h | ⟨ha, hba, heb⟩
    · exact Or.inl (hcb.trans h)
    · exact Or.inr ⟨ha, hcb.trans hba, hec.trans heb⟩

theorem since_sub_gs (a b : AbstractCore.Node) (now : Time)
    (h1 : ∀ k, k ∈ b.since → k ∈ a.since ∧ b.since.get! k = a.since.get! k)
    (h2 : b.epoch = a.epoch) : SinceStepOk a b now :=
  fun k hk => Or.inr ⟨(h1 k hk).1, (h1 k hk).2, h2⟩

theorem since_frame_gs (a b : AbstractCore.Node) (now : Time)
    (h1 : b.since = a.since) (h2 : b.epoch = a.epoch) : SinceStepOk a b now :=
  since_sub_gs a b now (fun k hk => ⟨h1 ▸ hk, by rw [h1]⟩) h2

theorem since_adopt_gs (node : AbstractCore.Node)
    (c : Option (Nat × ViewProof)) (now : Time) :
    SinceStepOk node (AbstractCore.adopt node c now) now := by
  simp only [AbstractCore.adopt]
  split
  · split
    · intro k hk
      left
      simp only [Dafny.Map.get!, Dafny.Map.get?_mapValues]
      simp only [Dafny.Map.mem_mapValues] at hk
      rw [Dafny.Map.mem_iff_get?_isSome] at hk
      cases h : node.since.get? k with
      | none => simp [h] at hk
      | some v => simp
    · exact since_frame_gs _ _ _ rfl rfl
  · exact since_frame_gs _ _ _ rfl rfl

theorem since_node2_gs {P2 Nonce : Type} (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node) :
    SinceStepOk node (mcNode2 mst mtr node) (mcNow mst mtr node) := by
  simp only [mcNode2]
  split
  next dest ctx l heq =>
    have hA := since_adopt_gs node (ctx.newCertificate) (mcNow mst mtr node)
    have hS : ∀ n f, SinceStepOk n (AbstractCore.store n f)
        (mcNow mst mtr node) := by
      intro n f
      apply since_frame_gs <;>
          (simp only [AbstractCore.store]; split <;> (try split) <;> rfl)
    have hR := good_release_since (AbstractCore.store
      (AbstractCore.adopt node (ctx.newCertificate)
          (mcNow mst mtr node))
      (ctx.fetched)) (ctx.executed)
    have h1 :=
      since_trans_gs _ _ _ _ (since_trans_gs _ _ _ _ hA (hS _ (ctx.fetched)))
      (since_sub_gs _ _ (mcNow mst mtr node) hR.2 hR.1)
    split
    · exact since_trans_gs _ _ _ _ h1 (since_frame_gs _ _ _ rfl rfl)
    · exact h1
  · exact since_frame_gs _ _ _ rfl rfl

theorem track_frame_gs (n : AbstractCore.Node)
    (e : Option (SeqNum × Nat)) (v : Option Nat) :
    (AbstractCore.track n e v).since = n.since ∧
      (AbstractCore.track n e v).epoch = n.epoch := by
  cases e <;> cases v <;> simp only [AbstractCore.track] <;>
      (repeat' split) <;> simp

theorem since_admit_gs
    (params : AbstractCore.Parameters)
    (node : AbstractCore.Node) (size : NodeID)
    (expected : CoreAPI.ExpectedQ) (wellformed : Runtime.Message → Bool)
    (oc : Option CoreAPI.Candidate) (now : Time) : SinceStepOk node
      (AbstractCore.admit_ params node size expected wellformed oc now) now := by
  unfold AbstractCore.admit_
  split_ifs with hok
  · cases oc with
    | none => exact since_frame_gs _ _ _ rfl rfl
    | some c =>
      dsimp only
      intro k hk
      simp only [Dafny.Map.mem_insert] at hk
      by_cases e : k = c.key
      · left; subst e; exact Dafny.Map.get!_insert_self _ _ _
      · right
        exact ⟨hk.resolve_left e, Dafny.Map.get!_insert_of_ne _ _ _ _ e, rfl⟩
  · exact since_frame_gs _ _ _ rfl rfl

theorem since_learn_gs {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2)
    (node : AbstractCore.Node)
    (tr : AbstractCore.Transition P2 Nonce) (evt : Event) (now : Time) :
    SinceStepOk node (AbstractCore.learn pcall node tr evt now) now := by
  simp only [AbstractCore.learn]
  split
  · split
    · exact since_adopt_gs _ _ _
    · exact since_frame_gs _ _ _ rfl rfl
  · exact since_frame_gs _ _ _ rfl rfl

theorem since_keep_gs {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2)
    (node : AbstractCore.Node) (size : NodeID)
    (tr : AbstractCore.Transition P2 Nonce) (evt : Event) (now : Time) :
    SinceStepOk node (AbstractCore.keepAnswer pcall node size tr evt)
      now := by
  apply since_frame_gs <;>
      (simp only [AbstractCore.keepAnswer]; repeat' split) <;> rfl

theorem r11_since_node3 {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2)
    (crypto : Cryptosystem Nonce) (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node) :
    SinceStepOk node (mcNode3 pcall crypto mst mtr node)
    (mcNow mst mtr node) := by
  have h2 := since_node2_gs mst mtr node
  rcases mtr with ⟨base, abs⟩
  cases base with
  | global _ => exact since_frame_gs _ _ _ rfl rfl
  | local_ dest ctx l =>
    by_cases hi : l = .interrupt
    · subst hi
      simp only [mcNode3]
      exact since_trans_gs _ _ _ _ h2 (since_admit_gs _ _ _ _ _ _ _)
    · let evt :=
          EnumeratedNetwork.transitionEvent crypto (EnumeratedNetwork.Transition.local_ dest ctx l)
      let now := mcNow mst ⟨.local_ dest ctx l, abs⟩ node
      let nB := AbstractCore.admit_ mst.extra.params
        (mcNode2 mst ⟨.local_ dest ctx l, abs⟩ node) mst.extra.params.issuers
          ctx.expected ctx.wellformed (AbstractCore.offered pcall ctx evt) now
      let nC :=
          AbstractCore.learn pcall nB ⟨.local_ dest ctx l, abs⟩ evt now
      let nK := AbstractCore.keepAnswer pcall nC mst.nodes.length
          ⟨.local_ dest ctx l, abs⟩ evt
      have heq : mcNode3 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node =
          AbstractCore.count pcall mst.extra.priv mst.extra.params
            mst.nodes.length nK evt := by
        cases l <;> first | exact absurd rfl hi | rfl
      rw [heq]
      have hc := count_frame pcall mst.extra.priv mst.extra.params
          mst.nodes.length nK evt
      have hcs :
          (AbstractCore.count pcall mst.extra.priv mst.extra.params
          mst.nodes.length nK evt).since = nK.since := by
        have h := congrArg AbstractCore.Node.since hc; exact h
      have hce :
          (AbstractCore.count pcall mst.extra.priv mst.extra.params
          mst.nodes.length nK evt).epoch = nK.epoch := by
        have h := congrArg AbstractCore.Node.epoch hc; exact h
      exact since_trans_gs _ _ _ _ h2
        (since_trans_gs _ _ _ _ (since_admit_gs _ _ _ _ _ _ now)
        (since_trans_gs _ _ _ _ (since_learn_gs pcall nB _ evt now)
          (since_trans_gs _ _ _ _
          (since_keep_gs pcall nC _ _ evt now)
          (since_frame_gs _ _ _ hcs hce))))

theorem r11_since_node4 {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2)
    (crypto : Cryptosystem Nonce) (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node) :
    SinceStepOk node (mcNode4 pcall crypto mst mtr node)
    (mcNow mst mtr node) := by
  have h3 := r11_since_node3 pcall crypto mst mtr node
  rcases mtr with ⟨base, abs⟩
  cases base with
  | global _ => exact since_frame_gs _ _ _ rfl rfl
  | local_ dest ctx l =>
    simp only [mcNode4]
    have hM := good_mark_since
        (mcNode3 pcall crypto mst ⟨.local_ dest ctx l, abs⟩ node)
        (ctx.proposed)
    refine since_trans_gs _ _ _ _ h3
        (since_trans_gs _ _ _ _ (since_frame_gs _ _ _ hM.1 hM.2) ?_)
    exact since_frame_gs _ _ _ (track_frame_gs _ _ _).1 (track_frame_gs _ _ _).2

theorem good_since_step {P2 Nonce : Type}
    (pcall : AbstractCore.PrivateCall P2) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes ReplicatedLogServiceAPI.SplitMessage)
    (mst : AbstractCore.State P2)
    (mtr : AbstractCore.Transition P2 Nonce)
    (node : AbstractCore.Node)
    (h1 : match mtr.base with | .local_ _ _ _ => True | .global _ => False) :
    SinceStepOk node
      (AbstractCore.nextNodeLocal pcall crypto codec mst mtr node)
      (mcNow mst mtr node) := by
  rcases mtr with ⟨base, abs⟩
  cases base with
  | global _ => simp at h1
  | local_ dest ctx l =>
    by_cases ht : ∃ t, l = .timeout t
    · obtain ⟨t, rfl⟩ := ht
      simp only [AbstractCore.nextNodeLocal]
      split
      · exact since_frame_gs _ _ _ rfl rfl
      · apply since_frame_gs
        · simp only [AbstractCore.suspect]; split_ifs <;> rfl
        · simp only [AbstractCore.suspect]; split_ifs <;> rfl
    · have hmc := mc_final pcall crypto codec mst ⟨.local_ dest ctx l, abs⟩ node
        (by cases l <;> simp_all)
      dsimp only at hmc
      exact since_trans_gs _ _ _ _ (r11_since_node4 pcall crypto mst _ node)
        (since_sub_gs _ _ _ hmc.2 hmc.1)

end CoreStep
