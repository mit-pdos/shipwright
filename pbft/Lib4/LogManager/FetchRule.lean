import Lib4.LogManager.Spec
import Lib4.Core.Window.StepLemmas

open Runtime (NodeID Time Event Signature)
open ProtocolDefinitions (SeqNum ViewProof ValueCertificate)
open EnumeratedNetwork (Cryptosystem)
open Classical
set_option linter.deprecated false

namespace AbstractLogManager

variable {Private Nonce : Type}

def Keeps {K V : Type} [DecidableEq K] (a b : Dafny.Map K V) (k : K) : Prop :=
  ∀ v, a.get? k = some v → b.get? k = some v

theorem Keeps.trans {K V : Type} [DecidableEq K] {a b c : Dafny.Map K V} {k : K}
    (h1 : Keeps a b k) (h2 : Keeps b c k) : Keeps a c k := fun v h => h2 v (h1 v h)

theorem Keeps.refl {K V : Type} [DecidableEq K] (a : Dafny.Map K V) (k : K) :
    Keeps a a k := fun _ h => h

theorem keeps_insert_absent {K V : Type} [DecidableEq K] (a : Dafny.Map K V) (k k' : K)
    (v : V) (h : k' ∉ a) : Keeps a (a.insert k' v) k := by
  intro w hw
  have hne : k ≠ k' := by
    rintro rfl
    exact h ((Dafny.Map.mem_iff_get?_isSome a k).2 (by rw [hw]; rfl))
  rw [Dafny.Map.get?_insert_of_ne _ _ _ _ hne, hw]

theorem store_keeps (node : Node) (f : Option (SeqNum × Nat × ValueCertificate))
    (num : SeqNum) :
    Keeps node.fetched (store node f).fetched num ∧ (store node f).ledger = node.ledger := by
  unfold store
  split
  · split_ifs with h
    · exact ⟨keeps_insert_absent _ _ _ _ h.2, rfl⟩
    · exact ⟨Keeps.refl _ _, rfl⟩
  · exact ⟨Keeps.refl _ _, rfl⟩

theorem keepAnswer_keeps (pcall : PrivateCall Private) (node : Node) (size : NodeID)
    (tr : Transition Private Nonce) (evt : Event) (num : SeqNum) :
    Keeps node.fetched (keepAnswer pcall node size tr evt).fetched num ∧
      (keepAnswer pcall node size tr evt).ledger = node.ledger := by
  unfold keepAnswer
  split
  · dsimp only
    split
    · split_ifs with h
      · exact ⟨keeps_insert_absent _ _ _ _ h.2.2.1, rfl⟩
      · exact ⟨Keeps.refl _ _, rfl⟩
    · exact ⟨Keeps.refl _ _, rfl⟩
  · exact ⟨Keeps.refl _ _, rfl⟩

theorem count_keeps (pcall : PrivateCall Private) (priv : Private) (params : Parameters)
    (size : NodeID) (node : Node) (evt : Event) :
    (count pcall priv params size node evt).fetched = node.fetched ∧
      (count pcall priv params size node evt).ledger = node.ledger := by
  unfold count
  dsimp only
  split <;> exact ⟨rfl, rfl⟩

theorem snapshot_keeps (params : Parameters) (size : NodeID) (before : ExecutionLedger.Ledger)
    (node : Node) (tr : Transition Private Nonce) :
    (snapshot params size before node tr).fetched = node.fetched ∧
      (snapshot params size before node tr).ledger = node.ledger := by
  unfold snapshot
  split
  · split_ifs <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem stabilize_keeps (pcall : PrivateCall Private) (priv : Private) (node : Node)
    (stable : Option (SeqNum × Runtime.Message × Runtime.Message)) (num : SeqNum) :
    node.ledger.low ≤ (stabilize pcall priv node stable).ledger.low ∧
    (num ≥ (stabilize pcall priv node stable).ledger.low →
      Keeps node.fetched (stabilize pcall priv node stable).fetched num) := by
  unfold stabilize
  split
  · next sv =>
    split_ifs with h
    · have hl := CoreStep.install_low node.ledger _
        (CheckpointCodec.decodeState sv.2.2).cnts h.1
      simp only [hl]
      refine ⟨Nat.le_of_lt h.1, fun hn v hv => ?_⟩
      rw [Dafny.Map.get?_filter]
      simp only [decide_eq_true_eq, hn, ↓reduceIte, hv]
    · exact ⟨le_refl _, fun _ => Keeps.refl _ _⟩
  · exact ⟨le_refl _, fun _ => Keeps.refl _ _⟩

theorem other_facts (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State Private) (dest : NodeID)
    (ctx : LogManagerAPI.Context) (l : EnumeratedNetwork.LocalTransition Nonce)
    (abs : ExtraTransition Private) (node : Node) (num : SeqNum)
    (hl : ¬ (match l with | .timeout _ => True | _ => False)) :
    let tr : Transition Private Nonce := { base := .local_ dest ctx l, abs := abs }
    let n' := nextNodeLocal pcall crypto codec st tr node
    node.ledger.low ≤ n'.ledger.low ∧
    (num ≥ n'.ledger.low → Keeps node.fetched n'.fetched num) ∧
    n'.answered = answered pcall st.extra.priv st.extra.params st.nodes.length node dest
      (EnumeratedNetwork.transitionEvent crypto (.local_ dest ctx l))
      (stepNow st dest node.time) := by
  intro tr n'
  have hpre : ∀ node3 : Node, Keeps node.fetched node3.fetched num →
      node3.ledger = node.ledger →
      let node5 := { node3 with ledger := (ExecutionLedger.step ctx.wellformed
        st.extra.params.issuers st.extra.params.period node.ledger (ctx.record)
        (ctx.run)).1 }
      let node6 := stabilize pcall st.extra.priv
        (snapshot st.extra.params st.extra.params.issuers node.ledger node5 tr)
        (ctx.stable)
      node.ledger.low ≤ node6.ledger.low ∧
        (num ≥ node6.ledger.low → Keeps node.fetched node6.fetched num) := by
    intro node3 hk _ node5 node6
    obtain ⟨s1, s2⟩ := snapshot_keeps st.extra.params st.extra.params.issuers node.ledger
      node5 tr
    obtain ⟨t1, t2⟩ := stabilize_keeps pcall st.extra.priv
      (snapshot st.extra.params st.extra.params.issuers node.ledger node5 tr)
      (ctx.stable) num
    have hlow : (snapshot st.extra.params st.extra.params.issuers node.ledger node5
        tr).ledger.low = node.ledger.low := by
      rw [s2]; exact LeafStep.step_low _ _ _ _ _ _
    rw [hlow] at t1
    refine ⟨t1, fun hn => ?_⟩
    have := t2 hn
    rw [s1] at this
    exact hk.trans this
  cases l with
  | timeout t => exact absurd trivial hl
  | interrupt =>
    obtain ⟨k1, k2⟩ := store_keeps node (ctx.fetched) num
    obtain ⟨a, b⟩ := hpre _ k1 k2
    exact ⟨a, b, rfl⟩
  | message created src msg presigs =>
    obtain ⟨k1, k2⟩ := store_keeps node (ctx.fetched) num
    obtain ⟨k3, k4⟩ := keepAnswer_keeps pcall (store node (ctx.fetched)) st.nodes.length tr
      (EnumeratedNetwork.transitionEvent crypto tr.base) num
    obtain ⟨k5, k6⟩ := count_keeps pcall st.extra.priv st.extra.params st.nodes.length
      (keepAnswer pcall (store node (ctx.fetched)) st.nodes.length tr
        (EnumeratedNetwork.transitionEvent crypto tr.base))
      (EnumeratedNetwork.transitionEvent crypto tr.base)
    have hk : Keeps node.fetched (count pcall st.extra.priv st.extra.params
        st.nodes.length (keepAnswer pcall (store node (ctx.fetched)) st.nodes.length tr
          (EnumeratedNetwork.transitionEvent crypto tr.base))
        (EnumeratedNetwork.transitionEvent crypto tr.base)).fetched num := by
      rw [k5]; exact k1.trans k3
    obtain ⟨a, b⟩ := hpre _ hk (by rw [k6, k4, k2])
    exact ⟨a, b, rfl⟩

theorem stages_keeps (pcall : PrivateCall Private) (st : State Private)
    (tr : Transition Private Nonce) (ctx : LogManagerAPI.Context) (node node3 : Node)
    (num : SeqNum) (h3 : node3.ledger = node.ledger) :
    let node5 := { node3 with ledger := (ExecutionLedger.step ctx.wellformed
      st.extra.params.issuers st.extra.params.period node.ledger (ctx.record)
      (ctx.run)).1 }
    let node6 := stabilize pcall st.extra.priv
      (snapshot st.extra.params st.extra.params.issuers node.ledger node5 tr)
      (ctx.stable)
    node.ledger.low ≤ node6.ledger.low ∧
      (num ≥ node6.ledger.low → Keeps node3.fetched node6.fetched num) := by
  intro node5 node6
  obtain ⟨s1, s2⟩ := snapshot_keeps st.extra.params st.extra.params.issuers node.ledger
    node5 tr
  obtain ⟨t1, t2⟩ := stabilize_keeps pcall st.extra.priv
    (snapshot st.extra.params st.extra.params.issuers node.ledger node5 tr)
    (ctx.stable) num
  have hlow : (snapshot st.extra.params st.extra.params.issuers node.ledger node5
      tr).ledger.low = node.ledger.low := by
    rw [s2]; exact LeafStep.step_low _ _ _ _ _ _
  rw [hlow] at t1
  refine ⟨t1, fun hn => ?_⟩
  have := t2 hn
  rw [s1] at this
  exact this

theorem dlv_fetched (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State Private) (dest : NodeID)
    (ctx : LogManagerAPI.Context) (created : Time) (src : NodeID) (msg : Runtime.Message)
    (presigs : List (Runtime.Message × Nonce)) (abs : ExtraTransition Private) (node : Node)
    (a : NodeID) (num : SeqNum) (v : Nat × ValueCertificate)
    (hf : pcall.fetch msg = some (a, num)) (ha : a < st.nodes.length)
    (hlow : num ≥ node.ledger.low)
    (hv : (if h : num ∈ (store node (ctx.fetched)).fetched then
        some ((store node (ctx.fetched)).fetched.get num h) else ctx.decisionOf num) =
      some v) :
    let tr : Transition Private Nonce :=
      { base := .local_ dest ctx (.message created src msg presigs), abs := abs }
    let n' := nextNodeLocal pcall crypto codec st tr node
    num ≥ n'.ledger.low → n'.fetched.get? num = some v := by
  intro tr n' hn
  obtain ⟨-, k2⟩ := store_keeps node (ctx.fetched) num
  set node0 := store node (ctx.fetched) with hnode0
  set evt := EnumeratedNetwork.transitionEvent crypto tr.base
  have hevt : evt = .message msg (EnumeratedNetwork.signMessages crypto presigs src) := rfl
  have hka : (keepAnswer pcall node0 st.nodes.length tr evt).fetched.get? num = some v := by
    by_cases hm : num ∈ node0.fetched
    · rw [dif_pos hm] at hv
      have h0 : node0.fetched.get? num = some v := by
        rw [← Option.some.inj hv, Dafny.Map.get_eq_get?]
      exact (keepAnswer_keeps pcall node0 st.nodes.length tr evt num).1 v h0
    · rw [dif_neg hm] at hv
      unfold keepAnswer
      simp only [tr, hevt, hf]
      rw [if_pos ⟨ha, by rw [k2]; exact hlow, hm, by rw [hv]; rfl⟩]
      simp [hv]
  obtain ⟨k5, k6⟩ := count_keeps pcall st.extra.priv st.extra.params st.nodes.length
    (keepAnswer pcall node0 st.nodes.length tr evt) evt
  have hl3 : (count pcall st.extra.priv st.extra.params st.nodes.length
      (keepAnswer pcall node0 st.nodes.length tr evt) evt).ledger = node.ledger := by
    rw [k6, (keepAnswer_keeps pcall node0 st.nodes.length tr evt num).2, k2]
  obtain ⟨-, b⟩ := stages_keeps pcall st tr ctx node _ num hl3
  exact b hn v (by rw [k5]; exact hka)

theorem prev_eq {K V : Type} (m : K → Option V) (k : K) :
    (if h : Dafny.IMap.Mem m k then some (Dafny.IMap.get m k h) else none) = m k := by
  by_cases h : Dafny.IMap.Mem m k
  · rw [dif_pos h]; exact Option.some_get h
  · rw [dif_neg h]; unfold Dafny.IMap.Mem at h; cases h' : m k <;> simp_all

theorem ofPred_opt {K V : Type} [Inhabited V] (g : K → Option V) (k : K) :
    Dafny.IMap.ofPred (fun k => (g k).isSome = true) (fun k => (g k).get!) k = g k := by
  unfold Dafny.IMap.ofPred
  cases h : g k <;> simp [h]

theorem rearm_le (T t : Time) : CoreAPI.rearm (some T) t ≤ T := by
  unfold CoreAPI.rearm
  split_ifs with h
  · simp
  · simp at h; omega

theorem reach_shape (hon dlv arm : Prop) [Decidable hon] [Decidable dlv] [Decidable arm]
    (prev w : Option Time) (t : Time) :
    let r := if ¬ hon then none else if dlv then w else if arm then
      some (CoreAPI.rearm prev t) else prev
    (hon → ∀ T, prev = some T → dlv ∨ ∃ T', T' ≤ T ∧ r = some T') ∧
    (hon → ¬ dlv → arm → r.isSome = true) ∧
    (hon → ¬ dlv → ¬ arm → r = prev) := by
  intro r
  refine ⟨fun hh T hp => ?_, fun hh hd ha => ?_, fun hh hd ha => ?_⟩
  · by_cases hd : dlv
    · exact Or.inl hd
    · right
      by_cases ha : arm
      · exact ⟨CoreAPI.rearm (some T) t, rearm_le T t, by simp [r, hh, hd, ha, hp]⟩
      · exact ⟨T, le_refl _, by simp [r, hh, hd, ha, hp]⟩
  · simp [r, hh, hd, ha]
  · simp [r, hh, hd, ha]

theorem fetchreach_shape (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State Private) (tr : Transition Private Nonce)
    (k : NodeID × NodeID × SeqNum) :
    let dlv := (match tr.base with | .local_ dest _ _ => dest = k.2.1 | .global _ => False) ∧
      (match EnumeratedNetwork.transitionEvent crypto tr.base with
        | .message msg _ => pcall.fetch msg = some (k.1, k.2.2)
        | _ => False)
    let r := nextFetchreach pcall crypto codec st tr k
    let hon := ∃ node, HonestNode st.nodes k.2.1 node
    (hon → ∀ T, st.extra.fetchreach k = some T → dlv ∨ ∃ T', T' ≤ T ∧ r = some T') ∧
    (hon → ¬ dlv → st.stable = true ∧ SendsFetch pcall crypto st tr k → r.isSome = true) ∧
    (hon → ¬ dlv → ¬ (st.stable = true ∧ SendsFetch pcall crypto st tr k) →
      r = st.extra.fetchreach k) := by
  intro dlv r hon
  have := reach_shape hon dlv (st.stable = true ∧ SendsFetch pcall crypto st tr k)
    (st.extra.fetchreach k) (CoreAPI.witnessed tr.abs.fetchreach k st.time st.delay)
    (st.time + st.delay)
  have hr : r = (if ¬ hon then none else if dlv then
      CoreAPI.witnessed tr.abs.fetchreach k st.time st.delay
    else if st.stable = true ∧ SendsFetch pcall crypto st tr k then
      some (CoreAPI.rearm (st.extra.fetchreach k) (st.time + st.delay))
    else st.extra.fetchreach k) := by
    simp only [r, nextFetchreach, ofPred_opt, fetchreachAt, prev_eq]; rfl
  rw [hr]; exact this

theorem decreach_shape (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State Private) (tr : Transition Private Nonce)
    (k : NodeID × SeqNum × Nat × ValueCertificate) :
    let dlv := (match tr.base with | .local_ dest _ _ => dest = k.1 | .global _ => False) ∧
      (match EnumeratedNetwork.transitionEvent crypto tr.base with
        | .message msg _ => pcall.decision msg = some (k.2.1, k.2.2.1, k.2.2.2)
        | _ => False)
    let r := nextDecreach pcall crypto codec st tr k
    let hon := ∃ node, HonestNode st.nodes k.1 node
    (hon → ∀ T, st.extra.decreach k = some T → dlv ∨ ∃ T', T' ≤ T ∧ r = some T') ∧
    (hon → ¬ dlv → st.stable = true ∧ SendsDecision pcall crypto st tr k →
      r.isSome = true) := by
  intro dlv r hon
  have := reach_shape hon dlv (st.stable = true ∧ SendsDecision pcall crypto st tr k)
    (st.extra.decreach k) (CoreAPI.witnessed tr.abs.decreach k st.time st.delay)
    (st.time + st.delay)
  have hr : r = (if ¬ hon then none else if dlv then
      CoreAPI.witnessed tr.abs.decreach k st.time st.delay
    else if st.stable = true ∧ SendsDecision pcall crypto st tr k then
      some (CoreAPI.rearm (st.extra.decreach k) (st.time + st.delay))
    else st.extra.decreach k) := by
    simp only [r, nextDecreach, ofPred_opt, decreachAt, prev_eq]; rfl
  rw [hr]; exact ⟨this.1, this.2.1⟩

theorem stablereach_shape (pcall : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (codec : Codec.Bytes Message) (st : State Private) (tr : Transition Private Nonce)
    (k : NodeID × SeqNum) :
    let s := match EnumeratedNetwork.transitionEvent crypto tr.base with
      | .message msg _ => pcall.stablemsg msg
      | _ => none
    let dlv := (match tr.base with | .local_ dest _ _ => dest = k.1 | .global _ => False) ∧
      s.isSome = true ∧ s.get!.1 ≥ k.2 ∧
      StableDelivered pcall st.extra.priv st.nodes[k.1]!.get! s.get!
    let r := nextStablereach pcall crypto codec st tr k
    let hon := ∃ node, HonestNode st.nodes k.1 node
    (hon → ∀ T, st.extra.stablereach k = some T → dlv ∨ ∃ T', T' ≤ T ∧ r = some T') ∧
    (hon → ¬ dlv → st.stable = true ∧ SendsStable pcall crypto st tr k →
      r.isSome = true) := by
  intro s dlv r hon
  have := reach_shape hon dlv (st.stable = true ∧ SendsStable pcall crypto st tr k)
    (st.extra.stablereach k) (CoreAPI.witnessed tr.abs.stablereach k st.time st.delay)
    (st.time + st.delay)
  have hr : r = (if ¬ hon then none else if dlv then
      CoreAPI.witnessed tr.abs.stablereach k st.time st.delay
    else if st.stable = true ∧ SendsStable pcall crypto st tr k then
      some (CoreAPI.rearm (st.extra.stablereach k) (st.time + st.delay))
    else st.extra.stablereach k) := by
    simp only [r, nextStablereach, ofPred_opt, stablereachAt, prev_eq]; rfl
  rw [hr]; exact ⟨this.1, this.2.1⟩

theorem lm_store_ts (node : Node) f :
    (store node f).time = node.time ∧
      (store node f).sent = node.sent := by
  unfold store; (try dsimp only); repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem lm_keepAnswer_ts (pcall : PrivateCall Private) (node : Node)
    size (tr : Transition Private Nonce) evt :
    (keepAnswer pcall node size tr evt).time = node.time ∧
      (keepAnswer pcall node size tr evt).sent = node.sent := by
  unfold keepAnswer; (try dsimp only); repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem lm_count_ts (pcall : PrivateCall Private) priv params size
    (node : Node) evt :
    (count pcall priv params size node evt).time = node.time ∧
      (count pcall priv params size node evt).sent = node.sent := by
  unfold count; (try dsimp only); repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem lm_snapshot_ts params size before (node : Node)
    (tr : Transition Private Nonce) :
    (snapshot params size before node tr).time = node.time ∧
      (snapshot params size before node tr).sent = node.sent := by
  unfold snapshot; (try dsimp only); repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem lm_stabilize_ts (pcall : PrivateCall Private) priv (node : Node)
    stable :
    (stabilize pcall priv node stable).time = node.time ∧
      (stabilize pcall priv node stable).sent = node.sent := by
  unfold stabilize; (try dsimp only); repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem lm_ts_nt (lp : PrivateCall Private) (crypto : Cryptosystem Nonce)
    (c1 : Codec.Bytes LogManagerAPI.Message) (st1 : State Private)
    (dest : NodeID) (c : LogManagerAPI.Context) (l' : EnumeratedNetwork.LocalTransition Nonce)
    (a : ExtraTransition Private) (node : Node)
    (hl : ∀ t, l' ≠ .timeout t) :
    (nextNodeLocal lp crypto c1 st1 { base := .local_ dest c l', abs := a }
      node).time = node.time ∧
    (nextNodeLocal lp crypto c1 st1 { base := .local_ dest c l', abs := a }
      node).sent = node.sent := by
  have hs := fun (x : Node) => lm_stabilize_ts lp st1.extra.priv x (c.stable)
  have hn := fun (x : Node) => lm_snapshot_ts (Private := Private) (Nonce := Nonce)
    st1.extra.params st1.extra.params.issuers node.ledger x
    { base := .local_ dest c l', abs := a }
  have h0 := lm_store_ts node (c.fetched)
  cases l' with
  | timeout t => exact absurd rfl (hl t)
  | interrupt =>
    simp only [nextNodeLocal]
    refine ⟨((hs _).1.trans (hn _).1).trans h0.1, ((hs _).2.trans (hn _).2).trans h0.2⟩
  | message cr src m p =>
    simp only [nextNodeLocal]
    have hk := lm_keepAnswer_ts (Nonce := Nonce) lp
      (store node (c.fetched))
      st1.nodes.length { base := .local_ dest c (.message cr src m p), abs := a }
      (EnumeratedNetwork.transitionEvent crypto (.local_ dest c (.message cr src m p)))
    refine ⟨((hs _).1.trans (hn _).1).trans ((lm_count_ts _ _ _ _ _ _).1.trans
        (hk.1.trans h0.1)),
      ((hs _).2.trans (hn _).2).trans ((lm_count_ts _ _ _ _ _ _).2.trans
        (hk.2.trans h0.2))⟩

end AbstractLogManager
